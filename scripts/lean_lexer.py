#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Find the comments in Lean source text.

`check-writing.py` uses this scanner to find the prose in Lean files. It is a copy of VCVio's
`scripts/lean_lexer.py`, where `check-comment-fences.py` also uses it.

Interpolated strings are code inside each unescaped `{ ... }`, and literal text outside it.
The scanner recognizes the core `s!`, `m!`, `f!`, `println!`, `dbg_trace`, and `throwError`
prefix forms, plus `trace[...]` and `Macro.trace[...]`. Nested strings, braces in terms,
escaped opening braces, and comment delimiters in literal chunks keep their lexical roles.
Lean's syntax is extensible: custom interpolation syntax and argument-bearing message
helpers such as `throwErrorAt ref "..."` are not recognized here.
"""

from __future__ import annotations

from dataclasses import dataclass
import re


@dataclass(frozen=True)
class Comment:
    """One Lean comment.

    `kind` is `"line"` for `--` and `"block"` for `/- ... -/`, including doc comments.
    `start` is the index of the opening delimiter and `end` is the index just past the
    comment: past the `-/` of a closed block comment, or at the newline that ends a line
    comment. Lines are 1-based and columns 0-based.
    """

    kind: str
    start: int
    end: int
    open_line: int
    open_column: int
    close_line: int
    closed: bool


def comments(source: str) -> list[Comment]:
    """Every comment in `source`, in order.

    Lean's block comments nest and ignore string syntax inside themselves, so only `/-` and
    `-/` are tracked once one is open; outside them, literal string chunks, raw strings,
    character literals and `«…»` identifiers are skipped so their contents cannot be read as
    delimiters. Recognized interpolated strings resume code scanning inside each unescaped
    brace pair, including nested strings. A block comment left unterminated at end of file is
    reported as closing there, with `closed` false, which is what Lean would report too.
    """
    result: list[Comment] = []
    index, size, line = 0, len(source), 1
    line_start = 0
    interpolations: list[int] = []
    in_literal = False
    last_token = ""
    while index < size:
        character = source[index]
        if character == "\n":
            line += 1
            index += 1
            line_start = index
            continue
        if in_literal:
            if character == "\\":
                if index + 1 < size and source[index + 1] == "\n":
                    line += 1
                    line_start = index + 2
                index += 2
                continue
            if character == '"':
                interpolations.pop()
                in_literal = False
                last_token = "<string>"
            elif character == "{":
                interpolations[-1] = 1
                in_literal = False
                last_token = "{"
            index += 1
            continue
        if source.startswith("--", index):
            newline = source.find("\n", index)
            end = size if newline < 0 else newline
            result.append(Comment("line", index, end, line, index - line_start, line, True))
            index = end
            continue
        if source.startswith("/-", index):
            open_line, open_column = line, index - line_start
            depth, cursor = 0, index
            while cursor < size:
                if source.startswith("/-", cursor):
                    depth += 1
                    cursor += 2
                elif source.startswith("-/", cursor):
                    depth -= 1
                    cursor += 2
                    if depth == 0:
                        break
                else:
                    if source[cursor] == "\n":
                        line += 1
                        line_start = cursor + 1
                    cursor += 1
            result.append(Comment("block", index, cursor, open_line, open_column, line,
                                  depth == 0))
            index = cursor
            continue
        if character == "r" and source.startswith('"', index + 1):
            index, line, line_start = skip_raw_string(source, index + 1, 0, line, line_start)
            last_token = "<string>"
            continue
        if character == "r" and source.startswith("#", index + 1):
            hashes = 0
            while source.startswith("#", index + 1 + hashes):
                hashes += 1
            if source.startswith('"', index + 1 + hashes):
                index, line, line_start = skip_raw_string(source, index + 1 + hashes, hashes,
                                                          line, line_start)
                last_token = "<string>"
                continue
        if character == '"':
            if is_interpolated_string(source, index, last_token):
                interpolations.append(0)
                in_literal = True
                index += 1
            else:
                index, line, line_start = skip_string(source, index, line, line_start)
            last_token = "<string>"
            continue
        if character == "'" and not is_identifier_tail(source, index - 1):
            skipped = skip_character_literal(source, index)
            if skipped is not None:
                # A character literal can hold a raw line break.
                for offset in range(index, skipped):
                    if source[offset] == "\n":
                        line += 1
                        line_start = offset + 1
                index = skipped
                last_token = "<character>"
                continue
        if character == "«":
            closing = source.find("»", index)
            end = size if closing < 0 else closing + 1
            for offset in range(index, end):
                if source[offset] == "\n":
                    line += 1
                    line_start = offset + 1
            index = end
            last_token = "<identifier>"
            continue
        if character.isalpha() or character == "_":
            end = index + 1
            while end < size and (is_identifier_tail(source, end) or source[end] == "."):
                end += 1
            last_token = source[index:end]
            index = end
            continue
        if interpolations:
            if character == "{":
                interpolations[-1] += 1
            elif character == "}":
                interpolations[-1] -= 1
                if interpolations[-1] == 0:
                    in_literal = True
        if not character.isspace():
            last_token = character
        index += 1
    return result


INTERPOLATED_PREFIXES = {"s!", "m!", "f!", "println!", "dbg_trace", "throwError"}


def is_interpolated_string(source: str, index: int, last_token: str) -> bool:
    """Recognize core prefix forms and the trace macros' bracketed name.

    This is lexical recognition, not Lean's extensible parser. Argument-bearing message
    helpers and user-defined interpolation syntax need explicit recognition before their
    brace contents can be checked.
    """
    if last_token in INTERPOLATED_PREFIXES:
        return True
    return re.search(r"(?:^|[^\w.])(?:trace|Macro\.trace)\[[^\]\n]*\]\s*$",
                     source[:index]) is not None


def is_identifier_tail(source: str, index: int) -> bool:
    """Whether `source[index]` can continue a Lean identifier, so a following `'` is a
    prime rather than the opening of a character literal."""
    if index < 0:
        return False
    return source[index].isalnum() or source[index] in "_'!?"


def skip_character_literal(source: str, index: int) -> int | None:
    """The index just past the character literal starting at `index`, or `None` if what is
    there is not one (a stray `'` is then ordinary text)."""
    cursor = index + 1
    if cursor >= len(source):
        return None
    if source[cursor] == "\\":
        cursor += 1
        while cursor < len(source) and source[cursor] != "'":
            cursor += 1
        return cursor + 1 if cursor < len(source) else None
    if source.startswith("'", cursor + 1):
        return cursor + 2
    return None


def skip_string(source: str, index: int, line: int, line_start: int) -> tuple[int, int, int]:
    """The index just past the string literal starting at `index`, with the line counter
    advanced. A backslash escapes the next character, including the newline of a gap
    escape — not counting that newline is how a naive scanner drifts off by a line."""
    cursor = index + 1
    while cursor < len(source):
        if source[cursor] == "\\":
            if cursor + 1 < len(source) and source[cursor + 1] == "\n":
                line += 1
                line_start = cursor + 2
            cursor += 2
            continue
        if source[cursor] == '"':
            return cursor + 1, line, line_start
        if source[cursor] == "\n":
            line += 1
            line_start = cursor + 1
        cursor += 1
    return cursor, line, line_start


def skip_raw_string(source: str, index: int, hashes: int, line: int,
                    line_start: int) -> tuple[int, int, int]:
    """The index just past the raw string literal whose opening quote is at `index`, with
    the line counter advanced.

    Raw strings honour no escapes, so only the closing quote and its hashes end them. Every
    newline inside one still has to be counted: a comment opened after an uncounted one
    would be reported on the wrong line, naming innocent code, for the rest of the file.
    """
    terminator = '"' + "#" * hashes
    closing = source.find(terminator, index + 1)
    end = len(source) if closing < 0 else closing + len(terminator)
    for offset in range(index, end):
        if source[offset] == "\n":
            line += 1
            line_start = offset + 1
    return end, line, line_start
