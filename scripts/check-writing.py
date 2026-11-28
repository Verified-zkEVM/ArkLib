#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Report optional editing suggestions for ArkLib prose.

The guide is `docs/wiki/writing.md`. This script reports patterns that a search can find:

- S1: sentence length (20 words in agent/skill instructions and checklists, 25 elsewhere)
- W6: phrasal verbs, and W7: Latin abbreviations
- S5: contractions
- Vocabulary: the words to avoid in `docs/wiki/writing-vocabulary.md`.

Read each suggestion in context. Leave clear, correct text alone. Extraction and word counts
are approximations. Known workflow paths and checklist items use the
procedural estimate. Other prose uses the descriptive estimate; numbering alone does not choose
the text type. Review each sentence's actual purpose. The checker exempts license text, quotations,
code, formulas, headings, and HTML comments. It does not establish dictionary approval or meaning.

The checker does not flag "now" and "new" alone, because both have ordinary meanings.

Usage:
  check-writing.py --base REF      the prose that changed since the merge base with REF
  check-writing.py FILE...         all prose in each file
  check-writing.py --stdin LABEL   all prose in standard input, for example a pull request body

In `--base` mode, the checker reads the tracked files in the working tree. It checks each
paragraph, list item, or table cell that contains an added line. It ignores untracked files.

Options: `--github` prints at most 10 GitHub annotations, spread across files, and lists
the findings in the job summary up to 512 KiB. Suggestions exit with 0. Usage, Git and
configuration errors exit with 2.
Non-UTF-8 source input and symlink sources produce advisory Input diagnostics.
"""

from __future__ import annotations

import argparse
import html
from dataclasses import dataclass
import os
from pathlib import Path
import re
import subprocess
import sys

from lean_lexer import comments

ROOT = Path(__file__).resolve().parent.parent
VOCABULARY = ROOT / "docs" / "wiki" / "writing-vocabulary.md"
EXCLUDED_PREFIXES = ("docs/kb/_generated/", "home_page/docs/", ".lake/")
EXCLUDED_FILES = {"ArkLib.lean"}

PROCEDURAL_LIMIT = 20
DESCRIPTIVE_LIMIT = 25
ANNOTATION_LIMIT = 10  # GitHub shows at most 10 warning annotations from one step.
SUMMARY_LIMIT = 512 * 1024  # GitHub rejects a step summary larger than 1 MiB.

ABBREVIATIONS = {"e.g.", "i.e.", "etc.", "cf.", "vs.", "al.", "fig.", "no.", "resp.", "viz.",
                 "thm.", "lem.", "sec.", "eq.", "approx.", "def.", "prop.", "cor."}
PHRASAL_PAIRS = {
    "set up": "set|sets", "carry out": "carry|carries|carried",
    "figure out": "figure|figures|figured", "point out": "point|points|pointed",
    "rule out": "rule|rules|ruled", "fill in": "fill|fills|filled",
    "fill out": "fill|fills|filled", "look up": "look|looks|looked", "end up": "end|ends|ended",
    "find out": "find|finds|found", "pick up": "pick|picks|picked",
    "check out": "check|checks|checked", "come up with": "come|comes|came",
}
PHRASAL = re.compile(
    "|".join(rf"\b(?:{forms})\s+" + r"\s+".join(
        re.escape(word) for word in pair.split()[1:]) + r"\b"
        for pair, forms in PHRASAL_PAIRS.items()), re.IGNORECASE)
LATIN = re.compile(r"(?<![\w.])(?:e\.g\.|i\.e\.|etc\.|cf\.|resp\.|viz\.)", re.IGNORECASE)
CONTRACTION = re.compile(
    r"\b\w+n['’]t\b|\b\w+['’](?:re|ll|ve|d)\b"
    r"|\b(?:it|that|there|here|what|let|who|where)['’]s\b", re.IGNORECASE)
HISTORY_SCOPE = re.compile(r"^(?:docs/wiki/|ArkLib/|ArkLibTest/)|\.lean$")


@dataclass
class Block:
    path: str
    line: int
    text: str
    procedural: bool
    last_line: int


@dataclass
class Finding:
    path: str
    line: int
    rule: str
    message: str
    excerpt: str


# ---------------------------------------------------------------------------------------------
# Vocabulary


def avoid_words(vocabulary: Path = VOCABULARY) -> tuple[list[str], list[str]]:
    """Return the general words to avoid and the history words (rule C3) from the vocabulary.

    The words are the quoted terms in the first column of the "Words to avoid" table. A row whose
    second column names rule C3 gives history words, which apply only to library text.
    """
    text = vocabulary.read_text(encoding="utf-8")
    table = vocabulary_section(text, "Words to avoid")
    general: list[str] = []
    history: list[str] = []
    for row in table.splitlines():
        cells = [cell.strip() for cell in row.strip().strip("|").split("|")]
        if len(cells) < 2 or not cells[0].startswith('"'):
            continue
        words = re.findall(r'"([^"]+)"', cells[0])
        (history if "rule C3" in cells[1] else general).extend(words)
    history = [word for word in history if word.lower() not in {"now", "new"}]
    if not general:
        raise ValueError(f"no words to avoid found in {vocabulary}")
    return general, history


def vocabulary_section(text: str, title: str) -> str:
    """Read a named Markdown section, including numbered or nested headings."""
    headings = list(re.finditer(r"^(#{1,6})\s+(.*?)\s*#*\s*$", text, re.MULTILINE))
    for index, heading in enumerate(headings):
        name = re.sub(r"^\d+(?:\.\d+)*[.)]?\s+", "", heading.group(2))
        if name.casefold() != title.casefold():
            continue
        end = next((other.start() for other in headings[index + 1:]
                    if len(other.group(1)) <= len(heading.group(1))), len(text))
        return text[heading.end():end]
    raise ValueError(f"missing vocabulary section: {title}")


def word_pattern(words: list[str]) -> re.Pattern[str] | None:
    if not words:
        return None
    def alternative(word: str) -> str:
        # A single word also matches its inflected forms: "utilize" matches "utilizes".
        suffix = r"(?:s|es|d|ed|ing)?" if re.fullmatch(r"[a-z]+", word) else ""
        pattern = re.escape(word).replace(r"\ ", r"\s+") + suffix
        if word.endswith("e") and not word.endswith("ee") and suffix:
            pattern = rf"(?:{pattern}|{re.escape(word[:-1])}ing)"
        return pattern

    alternatives = sorted((alternative(word) for word in words), key=len, reverse=True)
    return re.compile(r"(?<![\w.])(?:" + "|".join(alternatives) + r")(?![\w])", re.IGNORECASE)


# ---------------------------------------------------------------------------------------------
# Extraction of prose blocks

CODE_SPAN = re.compile(r"(?<!`)(`+)(?!`)(.*?)(?<!`)\1(?!`)", re.DOTALL)

LIST_ITEM = re.compile(r"^(\s*)(?:[-*+]|(\d+)[.)])\s+(.*)$")
# A backtick fence's info string cannot contain a backtick, so "```x```" is a code span.
FENCE_OPENING = re.compile(r"(`{3,})[^`]*$|(~{3,})")
TABLE_DELIMITER = re.compile(r"\|?\s*:?-+:?\s*(?:\|\s*:?-+:?\s*)*\|?")
UNESCAPED_PIPE = re.compile(r"(?<!\\)\|")


def table_cells(row: str) -> list[str]:
    """Split a table row into its cells, as GitHub-flavoured Markdown does.

    Only an unescaped `|` separates cells, also inside a code span, and `\\|` stands for a
    literal `|`. So the row ``| `a \\| b` | c |`` has the cells `` `a | b` `` and `c`.
    """
    row = row.strip()
    if row.startswith("|"):
        row = row[1:]
    cells: list[str] = []
    current: list[str] = []
    index = 0
    while index < len(row):
        if row.startswith("\\|", index):
            current.append("|")
            index += 2
            continue
        if row[index] == "|":
            cells.append("".join(current).strip())
            current = []
        else:
            current.append(row[index])
        index += 1
    if current and "".join(current).strip():
        cells.append("".join(current).strip())
    return cells


def unquote(line: str, limit: int | None = None) -> tuple[int, str]:
    """Remove at most `limit` block quote markers (all of them by default). Return how many
    were removed and the rest of the line. A further `>` stays as text, so a quoted example
    inside a fence that a block quote holds remains code."""
    depth = 0
    rest = line
    while limit is None or depth < limit:
        candidate = rest.lstrip(" ")
        if not candidate.startswith(">") or len(rest) - len(candidate) > 3:
            break
        rest = candidate[1:]
        if rest[:1] in (" ", "\t"):
            rest = rest[1:]
        depth += 1
    return depth, rest


def indentation(text: str) -> int:
    expanded = text.expandtabs(4)
    return len(expanded) - len(expanded.lstrip(" "))


def table_header(row: str, delimiter: str) -> bool:
    """Whether `row` followed by `delimiter` starts a table: the delimiter row must have one
    cell per header cell."""
    return (UNESCAPED_PIPE.search(row) is not None
            and TABLE_DELIMITER.fullmatch(delimiter) is not None
            and len(table_cells(row)) == len(table_cells(delimiter)))


def strip_html_comments(text: str, inside: bool, visible: str) -> tuple[str, bool]:
    """Remove HTML comments on one line, retaining code spans and character positions."""
    result = list(text)
    index = 0
    while index < len(text):
        if inside:
            end = text.find("-->", index)
            stop = len(text) if end < 0 else end + 3
            result[index:stop] = blank(text[index:stop])
            inside = end < 0
            index = stop
        elif visible.startswith("<!--", index):
            before = visible[:index]
            escaped = (len(before) - len(before.rstrip("\\"))) % 2
            if escaped:
                index += 1
            else:
                inside = True
        else:
            index += 1
    return "".join(result), inside


def markdown_blocks(path: str, text: str, first_line: int = 1) -> list[Block]:
    """Split Markdown into paragraphs, list items, and table cells, with their line numbers."""
    blocks: list[Block] = []
    current: list[str] = []
    start = 0
    last = 0
    procedural = False
    fence: tuple[str, int, int] | None = None
    table: str | None = None  # "delimiter", then "body"
    table_depth = 0
    indented_code = not path.endswith(".lean")
    legal_section: int | None = None
    comment = False
    list_context = False
    procedural_context = (Path(path).name == "AGENTS.md" or "/docs/skills/" in "/" + path)
    lines = text.split("\n")
    visible_lines = CODE_SPAN.sub(lambda m: blank(m.group(), True), text).split("\n")

    def flush() -> None:
        nonlocal current
        if current:
            blocks.append(Block(path, start, "\n".join(current), procedural, last))
        current = []

    index = 0
    if lines and lines[0].strip() == "---":
        for index in range(1, len(lines)):
            if lines[index].strip() == "---":
                if any(re.match(r"[A-Za-z_][\w-]*:", line) for line in lines[1:index]):
                    index += 1
                else:
                    index = 0  # Two thematic breaks do not imply YAML front matter.
                break
        else:
            index = 0
    for offset in range(index, len(lines)):
        number = first_line + offset
        raw = lines[offset]
        stripped = raw.strip()
        if fence is not None:
            character, width, fence_depth = fence
            depth, inner = unquote(raw, fence_depth)
            if depth == fence_depth:
                if re.fullmatch(re.escape(character) + "{" + str(width) + r",}\s*", inner.strip()):
                    fence = None
                continue
            fence = None  # The block quote that contains the fence has ended.
        depth, inner = unquote(raw)
        opening = FENCE_OPENING.match(inner.lstrip()) if not comment else None
        # Four spaces of indentation make an indented code block, except in a list item or a
        # Lean comment, whose fences follow the comment's indentation.
        if opening and (indentation(inner) <= 3 or list_context or not indented_code):
            flush()
            marker = opening.group(1) or opening.group(2)
            fence = (marker[0], len(marker), depth)
            table = None
            continue
        if (indented_code and raw.startswith(("    ", "\t"))
                and not current and not comment and not list_context):
            continue
        raw, comment = strip_html_comments(raw, comment, visible_lines[offset])
        stripped = unquote(raw)[1].strip()
        heading = re.fullmatch(r"(#{1,6})\s+(.+?)(?:\s+#+)?", stripped)
        if heading:
            flush()
            table = None
            level = len(heading.group(1))
            if legal_section is not None and level <= legal_section:
                legal_section = None
            if legal_section is None and heading.group(2).casefold() in {
                    "license", "licence", "licensing"}:
                legal_section = level
            continue
        if legal_section is not None:
            continue
        if table == "delimiter":
            table = "body"
            continue
        if table == "body":
            # A blank line, a change of block quote, or a list item ends the table.
            if stripped and depth == table_depth and not LIST_ITEM.match(inner):
                for cell in table_cells(stripped):
                    if cell:
                        blocks.append(Block(path, number, cell, False, number))
                continue
            table = None
        if not stripped or re.fullmatch(r"[-*_=]{3,}", stripped):
            flush()
            continue
        following_depth, following = (unquote(lines[offset + 1]) if offset + 1 < len(lines)
                                      else (depth, ""))
        if (following_depth == depth and not LIST_ITEM.match(inner)
                and table_header(stripped, following.strip())):
            # The header row holds labels, which may be fragments.
            flush()
            table = "delimiter"
            table_depth = depth
            continue
        item = LIST_ITEM.match(raw)
        if item:
            flush()
            list_context = True
            start = number
            procedural = procedural_context or bool(re.match(r"\[[ xX]\]\s", item.group(3)))
            current.append(item.group(3))
            last = number
            continue
        if raw and not raw[0].isspace():
            list_context = False
        if not current:
            start = number
            procedural = procedural_context
        current.append(stripped)
        last = number
    flush()
    return blocks


def lean_blocks(path: str, text: str) -> list[Block]:
    """Return the prose blocks of the doc comments, block comments, and line comments.

    `lean_lexer.comments` finds the comments, so strings, character literals, interpolated
    strings and `«…»` identifiers cannot hide or forge one. Consecutive line comments that
    each fill their own line form one block; a line comment after code is a block of its own.
    """
    blocks: list[Block] = []
    comment_lines: list[tuple[int, str]] = []

    def flush_line_comments() -> None:
        if comment_lines:
            first = comment_lines[0][0]
            body = "\n".join(content for _, content in comment_lines)
            blocks.extend(markdown_blocks(path, body, first))
            comment_lines.clear()

    for comment in comments(text):
        if comment.kind == "block":
            flush_line_comments()
            body_start = comment.start + (3 if text.startswith(("/--", "/-!"), comment.start)
                                          else 2)
            body_end = comment.end - 2 if comment.closed else comment.end
            body = text[body_start:max(body_start, body_end)]
            blocks.extend(markdown_blocks(path, body, comment.open_line))
            continue
        content = text[comment.start + 2:comment.end].strip()
        before = text[text.rfind("\n", 0, comment.start) + 1:comment.start]
        if before.strip():
            flush_line_comments()
            blocks.extend(markdown_blocks(path, content, comment.open_line))
            continue
        if comment_lines and comment_lines[-1][0] != comment.open_line - 1:
            flush_line_comments()
        comment_lines.append((comment.open_line, content))
    flush_line_comments()
    return blocks


def file_blocks(path: str, text: str) -> list[Block]:
    if Path(path).name.casefold() in {"license.md", "licence.md", "copying.md"}:
        return []
    return lean_blocks(path, text) if path.endswith(".lean") else markdown_blocks(path, text)


# ---------------------------------------------------------------------------------------------
# Masking and sentences


def blank(text: str, token: bool = False) -> str:
    """Hide content without changing its length or newline positions."""
    result = re.sub(r"[^\r\n]", " ", text)
    if token:
        positions = [i for i, char in enumerate(result) if char == " "]
        if positions:
            index = positions[min(1, len(positions) - 1)]
            result = result[:index] + "X" + result[index + 1:]
    return result


def mask(text: str, collapse_parentheses: bool,
         parentheticals: list[str] | None = None,
         parenthetical_offsets: list[int] | None = None) -> str:
    """Mask exempt elements with one word, preserving source offsets and newlines."""
    text = CODE_SPAN.sub(lambda m: blank(m.group(), True), text)
    for pattern, token in (
            (r"\$\$.*?\$\$|\$[^$]+\$", True),
            (r"&[A-Za-z]+;|&#\d+;", False)):
        text = re.sub(pattern, lambda m: blank(m.group(), token), text, flags=re.DOTALL)
    def link(match: re.Match[str]) -> str:
        start, end = match.span(1)
        return (blank(match.group()[:start - match.start()]) + match.group(1)
                + blank(match.group()[end - match.start():]))
    text = re.sub(r"!?\[([^\]]*)\]\((?:[^()]|\([^()]*\))*\)", link, text)
    text = re.sub(r"\[([^\]]+)\]\[[^\]]*\]", link, text)
    for pattern, token in (
            (r"\[[A-Z][A-Za-z+-]*\d{2}[a-z]?(?:,[^\]]*)?\]", True),
            (r"<https?://[^>]+>|https?://\S+", True),
            (r"</?[A-Za-z][^>]*>", False),
            (r'"[^"]*"|“[^”]*”', True),
            (r"\*\*|__|(?<!\w)[*_]|[*_](?!\w)", False)):
        text = re.sub(pattern, lambda m: blank(m.group(), token), text)
    if collapse_parentheses:
        while re.search(r"\([^()]*\)", text):
            def parenthesis(match: re.Match[str]) -> str:
                if parentheticals is not None:
                    parentheticals.append(match.group()[1:-1])
                if parenthetical_offsets is not None:
                    parenthetical_offsets.append(match.start() + 1)
                return blank(match.group(), True)
            text = re.sub(r"\([^()]*\)", parenthesis, text)
    return text


def sentence_spans(text: str) -> list[tuple[int, int]]:
    """Return sentence spans in the supplied text without losing source offsets."""
    spans: list[tuple[int, int]] = []
    start = 0
    boundaries = list(re.finditer(
        r"(?<=[.!?])\s+(?=[A-Z0-9(\[]|[a-z][\w-]*\.[\w-]+(?:\s|$))", text))
    for boundary in boundaries:
        part = text[start:boundary.start()]
        if part.split() and part.split()[-1].lower() in ABBREVIATIONS:
            continue
        spans.append((start, boundary.start()))
        start = boundary.end()
    spans.append((start, len(text)))
    return [(a + len(text[a:b]) - len(text[a:b].lstrip()),
             b - len(text[a:b]) + len(text[a:b].rstrip()))
            for a, b in spans if text[a:b].strip()]


def sentences(text: str) -> list[str]:
    return [text[a:b] for a, b in sentence_spans(text)]


def word_count(sentence: str) -> int:
    return sum(1 for token in sentence.split() if re.search(r"[^\W_]", token))


# ---------------------------------------------------------------------------------------------
# Rules


def check_block(block: Block, general: re.Pattern[str] | None,
                history: re.Pattern[str] | None) -> list[Finding]:
    found: list[Finding] = []

    def add(rule: str, message: str, offset: int, end: int) -> None:
        excerpt = re.sub(r"\s+", " ", block.text[offset:end]).strip()[:80]
        line = block.line + block.text.count("\n", 0, offset)
        found.append(Finding(block.path, line, rule, message, excerpt))

    parentheticals: list[str] = []
    parenthetical_offsets: list[int] = []
    counted = mask(block.text, True, parentheticals, parenthetical_offsets)
    plain = mask(block.text, False)
    suggested_length = PROCEDURAL_LIMIT if block.procedural else DESCRIPTIVE_LIMIT
    sentence_parts = [(counted, 0)] + list(zip(parentheticals, parenthetical_offsets))
    for text, offset in sentence_parts:
        for start, end in sentence_spans(text):
            words = word_count(text[start:end])
            if words > suggested_length:
                add("S1", f"This sentence has about {words} words. Consider a split if it "
                    "improves clarity.", offset + start, offset + end)
    for pattern, rule, message in (
            (LATIN, "W7", "Consider spelling out this Latin abbreviation."),
            (PHRASAL, "W6", "Consider a direct verb if it preserves this meaning."),
            (CONTRACTION, "S5", "Consider the full form of this contraction."),
            (general, "W1", "Review this wording using writing-vocabulary.md. Preserve its meaning.")):
        if pattern is None:
            continue
        for match in pattern.finditer(plain):
            if rule == "W1" and LATIN.fullmatch(match.group()):
                continue
            add(rule, message, match.start(), match.end())
    if history is not None and HISTORY_SCOPE.search(block.path):
        for match in history.finditer(plain):
            add("C3", "Review whether this history belongs in reference documentation.",
                match.start(), match.end())
    return found


def check_blocks(blocks: list[Block], vocabulary: Path = VOCABULARY) -> list[Finding]:
    general_words, history_words = avoid_words(vocabulary)
    general = word_pattern(general_words)
    history = word_pattern(history_words)
    return [item for block in blocks for item in check_block(block, general, history)]


# ---------------------------------------------------------------------------------------------
# Changed lines


def git(*args: str) -> str:
    return subprocess.run(["git", *args], check=True, capture_output=True, text=True,
                          cwd=ROOT, encoding="utf-8", errors="surrogateescape").stdout


def checked_path(path: str) -> bool:
    return (path.endswith((".md", ".lean")) and path not in EXCLUDED_FILES
            and not path.startswith(EXCLUDED_PREFIXES))


def added_lines(base: str) -> dict[str, set[int]]:
    """Map each changed tracked file to the line numbers that it adds since the merge base."""
    merge_base = git("merge-base", base, "HEAD").strip()
    # NUL-delimited names do not depend on quoting or patch-header prefixes.
    # Keep both sides of a rename so unchanged prose is not treated as an addition.
    options = ("--no-ext-diff", "--no-textconv", "--find-renames")
    names = iter(git("diff", *options, "--name-status", "-z", "--diff-filter=ACMRT",
                     merge_base, "--").split("\0"))
    result: dict[str, set[int]] = {}
    for status in names:
        if not status:
            continue
        source = next(names)
        path = next(names) if status[0] in "RC" else source
        if not checked_path(path):
            continue
        paths = (source, path) if status[0] in "RC" else (path,)
        diff = git("--literal-pathspecs", "diff", *options, "--text", "--unified=0",
                   "--inter-hunk-context=0", "--no-color",
                   merge_base, "--", *paths)
        lines = result.setdefault(path, set())
        for hunk in re.finditer(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@", diff, re.MULTILINE):
            first = int(hunk.group(1))
            count = int(hunk.group(2)) if hunk.group(2) is not None else 1
            lines.update(range(first, first + count))
    return result


def read_source(path: Path, label: str, diagnostics: list[Finding]) -> str | None:
    """Report unsupported source input as advisory data, retaining other file checks."""
    if path.is_symlink():
        diagnostics.append(Finding(label, 1, "Input",
                                   "This is a symlink. Check its target separately as a source file.", ""))
        return None
    try:
        return path.read_text(encoding="utf-8")
    except UnicodeDecodeError as error:
        line = error.object.count(b"\n", 0, error.start) + 1
        diagnostics.append(Finding(label, line, "Input", "This file is not UTF-8. Prose was not checked.", ""))
    return None


def changed_blocks(base: str, diagnostics: list[Finding] | None = None) -> list[Block]:
    blocks: list[Block] = []
    diagnostics = [] if diagnostics is None else diagnostics
    for path, lines in sorted(added_lines(base).items()):
        text = read_source(ROOT / path, path, diagnostics)
        if text is None:
            continue
        for block in file_blocks(path, text):
            if any(block.line <= number <= block.last_line for number in lines):
                blocks.append(block)
    return blocks


# ---------------------------------------------------------------------------------------------
# Output


def escape(message: str) -> str:
    return message.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")


def plain_line(item: Finding) -> str:
    return f"{item.path}:{item.line}: [{item.rule}] {item.message} {item.excerpt!r}"


def annotated(found: list[Finding], limit: int = ANNOTATION_LIMIT) -> list[Finding]:
    """Choose at most `limit` findings to annotate, taking one per file in turn.

    GitHub shows only the first few warning annotations of a step, so without this choice a
    large pull request would show warnings from the alphabetically first file only.
    """
    queues: dict[str, list[Finding]] = {}
    for item in found:
        queues.setdefault(item.path, []).append(item)
    chosen: list[Finding] = []
    while len(chosen) < limit and any(queues.values()):
        for queue in queues.values():
            if queue and len(chosen) < limit:
                chosen.append(queue.pop(0))
    return chosen


def job_summary(found: list[Finding], summary: str,
                limit: int = SUMMARY_LIMIT) -> tuple[str, int]:
    """The Markdown for the job summary and the number of findings that it lists. The listed
    findings take at most `limit` bytes."""
    lines: list[str] = []
    size = 0
    for item in found:
        line = html.escape(plain_line(item))
        size += len(line.encode("utf-8", "backslashreplace")) + 1
        if size > limit:
            break
        lines.append(line)
    text = "\n### Writing check\n\n" + html.escape(summary) + "\n"
    if lines:
        text += "\n<pre>" + "\n".join(lines) + "</pre>\n"
    if len(lines) < len(found):
        text += (f"\n{len(found) - len(lines)} more suggestion(s) are not listed. Run "
                 "`scripts/check-writing.py` locally on the same input to see them all.\n")
    return text, len(lines)


def report(found: list[Finding], github: bool, label_is_file: bool) -> None:
    rules = sorted({item.rule for item in found})
    summary = (f"{len(found)} writing suggestion(s) for {', '.join(rules)}. Review in context; "
               "leave clear, correct text alone." if found else "No writing suggestions.")
    if not github:
        for item in found:
            print(plain_line(item))
        print(summary)
        return
    shown = annotated(found)
    for item in shown:
        location = (f"file={escape(item.path).replace(':', '%3A').replace(',', '%2C')},"
                    f"line={item.line}," if label_is_file else "")
        print(f"::warning {location}title=Writing {item.rule}::"
              f"{escape(item.message + ' ' + repr(item.excerpt))}")
    summary_path = os.environ.get("GITHUB_STEP_SUMMARY")
    text, listed = job_summary(found, summary)
    if len(shown) < len(found):
        where = (f"The job summary lists {listed} of the {len(found)} suggestions."
                 if summary_path else "Run without --github to see them all.")
        print(f"{len(found) - len(shown)} suggestion(s) are not annotated. {where}")
    print(summary)
    if summary_path:
        with open(summary_path, "a", encoding="utf-8", errors="backslashreplace") as output:
            output.write(text)


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--base", help="check the prose that changed since the merge base")
    mode.add_argument("--stdin", metavar="LABEL", help="check Markdown from standard input")
    mode.add_argument("files", nargs="*", default=[], help="check all prose in these files")
    parser.add_argument("--github", action="store_true", help="print GitHub annotations")
    parser.add_argument("--vocabulary", type=Path, default=VOCABULARY,
                        help="the vocabulary page (default: docs/wiki/writing-vocabulary.md)")
    args = parser.parse_args(argv[1:])
    label_is_file = True
    diagnostics: list[Finding] = []
    try:
        if args.base:
            blocks = changed_blocks(args.base, diagnostics)
        elif args.stdin is not None:
            try:
                text = sys.stdin.read()
            except UnicodeDecodeError:
                diagnostics.append(Finding(args.stdin, 1, "Input", "Input is not UTF-8. Prose was not checked.", ""))
                text = ""
            if any(0xDC80 <= ord(char) <= 0xDCFF for char in text):
                diagnostics.append(Finding(args.stdin, 1, "Input", "Input is not UTF-8. Prose was not checked.", ""))
                text = ""
            blocks = markdown_blocks(args.stdin, text)
            label_is_file = False
        elif args.files:
            blocks = []
            for name in args.files:
                text = read_source(Path(name), name, diagnostics)
                if text is not None:
                    blocks.extend(file_blocks(name, text))
        else:
            parser.error("give --base, --stdin, or at least one file")
        found = diagnostics + check_blocks(blocks, args.vocabulary)
    except subprocess.CalledProcessError as error:
        parser.error(f"git failed: {error.stderr.strip()}")
    except (OSError, ValueError) as error:
        parser.error(str(error))
    report(found, args.github, label_is_file)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
