"""Copybook parser, exact layout engine, and COMP-3/display decimal model.

Strict subset:
- levels 01..49 with nested groups and elementary fields;
- PIC S9(n)V9(m), PIC 9(n), and PIC X(n) (plus compact repeat notation);
- USAGE DISPLAY and USAGE COMP-3 / COMPUTATIONAL-3 / PACKED-DECIMAL;
- OCCURS n [TIMES] on elementary items and groups;
- REDEFINES on elementary items and groups.

Unsupported clauses are rejected fail-closed. Claim ceiling:
COPYBOOK_LAYOUT_AND_PACKED_DECIMAL_EXACT_MODEL.
"""

from __future__ import annotations

import hashlib
import json
import re
from dataclasses import dataclass, field
from decimal import Decimal, InvalidOperation
from typing import Any

SCHEMA = "aevion.cobol_copybook_certificate.v1"
CLAIM_CEILING = "COPYBOOK_LAYOUT_AND_PACKED_DECIMAL_EXACT_MODEL"
AUTHORITY = "NONE"
PROMOTION = "HOLD"
MAX_OCCURS = 10_000
MAX_SOURCE_BYTES = 2_000_000
MAX_FIELDS = 20_000


class CopybookError(ValueError):
    """Fail-closed parse, layout, or decimal encoding error."""


@dataclass(frozen=True)
class PicSpec:
    category: str
    pic_text: str
    signed: bool
    integer_digits: int
    fraction_digits: int
    char_width: int

    def __post_init__(self) -> None:
        if self.category not in {"NUMERIC", "TEXT"}:
            raise CopybookError("unsupported PIC category")
        if self.category == "TEXT":
            if self.signed or self.integer_digits != 0 or self.fraction_digits != 0 or self.char_width <= 0:
                raise CopybookError("invalid text PIC model")
        else:
            if self.char_width != 0:
                raise CopybookError("numeric PIC model must not carry char width")
            if self.integer_digits < 0 or self.fraction_digits < 0:
                raise CopybookError("numeric PIC digits must be non-negative")
            if self.integer_digits + self.fraction_digits <= 0:
                raise CopybookError("numeric PIC needs at least one digit position")


@dataclass
class Node:
    level: int
    name: str
    line_no: int
    pic: PicSpec | None = None
    usage: str = "DISPLAY"
    sign_separate: bool = False
    sign_position: str | None = None
    occurs: int = 1
    redefines: str | None = None
    children: list["Node"] = field(default_factory=list)


@dataclass(frozen=True)
class LeafField:
    path: str
    name: str
    level: int
    pic_text: str
    category: str
    usage: str
    signed: bool
    sign_separate: bool
    sign_position: str | None
    integer_digits: int
    fraction_digits: int
    digits: int
    width_bytes: int
    offset_start: int
    offset_end: int
    ancestor_names: tuple[str, ...]
    redefines_targets: tuple[str, ...]
    occurrence_index: int | None

    def __post_init__(self) -> None:
        if not isinstance(self.path, str) or not self.path or self.path.strip() != self.path:
            raise CopybookError("leaf path must be canonical non-blank text")
        if not isinstance(self.width_bytes, int) or isinstance(self.width_bytes, bool) or self.width_bytes <= 0:
            raise CopybookError("leaf width must be positive")
        if self.offset_start < 0 or self.offset_end != self.offset_start + self.width_bytes:
            raise CopybookError("leaf offsets must match width")


@dataclass(frozen=True)
class GroupLayout:
    path: str
    name: str
    level: int
    offset_start: int
    offset_end: int
    occurs: int


@dataclass(frozen=True)
class OverlapEntry:
    left_path: str
    right_path: str
    overlap_start: int
    overlap_end: int
    declared_redefines: bool


@dataclass(frozen=True)
class CopybookLayout:
    record_name: str
    source_sha256: str
    fields: tuple[LeafField, ...]
    groups: tuple[GroupLayout, ...]
    overlaps: tuple[OverlapEntry, ...]
    total_bytes: int

    def to_dict(self) -> dict[str, Any]:
        return {
            "record_name": self.record_name,
            "total_bytes": self.total_bytes,
            "fields": [
                {
                    "path": item.path,
                    "name": item.name,
                    "level": item.level,
                    "pic": item.pic_text,
                    "category": item.category,
                    "usage": item.usage,
                    "signed": item.signed,
                    "sign_separate": item.sign_separate,
                    "sign_position": item.sign_position,
                    "integer_digits": item.integer_digits,
                    "fraction_digits": item.fraction_digits,
                    "digits": item.digits,
                    "width_bytes": item.width_bytes,
                    "offset_start": item.offset_start,
                    "offset_end": item.offset_end,
                    "occurrence_index": item.occurrence_index,
                    "redefines_targets": list(item.redefines_targets),
                }
                for item in self.fields
            ],
            "groups": [
                {
                    "path": group.path,
                    "name": group.name,
                    "level": group.level,
                    "offset_start": group.offset_start,
                    "offset_end": group.offset_end,
                    "occurs": group.occurs,
                }
                for group in self.groups
            ],
            "overlaps": [
                {
                    "left_path": entry.left_path,
                    "right_path": entry.right_path,
                    "overlap_start": entry.overlap_start,
                    "overlap_end": entry.overlap_end,
                    "declared_redefines": entry.declared_redefines,
                }
                for entry in self.overlaps
            ],
        }


def _strip_sequence_area(raw_line: str) -> str | None:
    line = raw_line.rstrip("\r\n")
    if len(line) >= 7 and line[:6].isdigit() and line[6] == " ":
        line = line[6:]
    if len(line) >= 7 and not line[:6].strip() and line[6] in "*;/":
        return None
    stripped = line.strip()
    if not stripped or stripped.startswith("*>"):
        return None
    if stripped.startswith("*"):
        return None
    return stripped


def _count_pic_part(part: str, label: str) -> int:
    if not part:
        raise CopybookError(f"PIC {label} part is empty")
    index = 0
    total = 0
    while index < len(part):
        if part[index] != "9":
            raise CopybookError(f"unsupported PIC symbol in {label} part: {part[index]!r}")
        index += 1
        if index < len(part) and part[index] == "(":
            end = part.find(")", index)
            if end < 0:
                raise CopybookError(f"unterminated PIC repeat count in {label} part")
            count_text = part[index + 1 : end]
            if not count_text.isdigit() or int(count_text) <= 0:
                raise CopybookError(f"PIC repeat count must be positive in {label} part")
            total += int(count_text)
            index = end + 1
        else:
            total += 1
    return total


def _count_x_part(part: str) -> int:
    if not part:
        raise CopybookError("PIC X part is empty")
    index = 0
    total = 0
    while index < len(part):
        if part[index] != "X":
            raise CopybookError("PIC X only accepts X symbols")
        index += 1
        if index < len(part) and part[index] == "(":
            end = part.find(")", index)
            if end < 0:
                raise CopybookError("unterminated PIC X repeat count")
            count_text = part[index + 1 : end]
            if not count_text.isdigit() or int(count_text) <= 0:
                raise CopybookError("PIC X repeat count must be positive")
            total += int(count_text)
            index = end + 1
        else:
            total += 1
    return total


def parse_pic(pic_text: str) -> PicSpec:
    if not isinstance(pic_text, str) or not pic_text:
        raise CopybookError("PIC text must be non-empty")
    pic = pic_text.upper()
    if not re.fullmatch(r"[A-Z0-9()]+", pic):
        raise CopybookError(f"unsupported PIC syntax: {pic_text}")
    if "X" in pic:
        if not re.fullmatch(r"X(?:\([0-9]+\)|X)*", pic):
            raise CopybookError(f"unsupported text PIC syntax: {pic_text}")
        width = _count_x_part(pic)
        return PicSpec("TEXT", pic, False, 0, 0, width)
    if not re.fullmatch(r"S?[9V()0-9]+", pic):
        raise CopybookError(f"unsupported numeric PIC syntax: {pic_text}")
    signed = pic.startswith("S")
    body = pic[1:] if signed else pic
    if not body or "S" in body:
        raise CopybookError(f"unsupported numeric PIC syntax: {pic_text}")
    parts = body.split("V")
    if len(parts) > 2:
        raise CopybookError("PIC may contain at most one implied decimal point V")
    integer_part = parts[0]
    fraction_part = parts[1] if len(parts) == 2 else ""
    if len(parts) == 2 and (not integer_part or not fraction_part):
        raise CopybookError("PIC V must have digits on both sides")
    integer_digits = _count_pic_part(integer_part, "integer") if integer_part else 0
    fraction_digits = _count_pic_part(fraction_part, "fraction") if fraction_part else 0
    if integer_digits + fraction_digits <= 0:
        raise CopybookError("numeric PIC needs digit positions")
    return PicSpec("NUMERIC", pic, signed, integer_digits, fraction_digits, 0)


def _remove_span(text: str, start: int, end: int) -> str:
    return text[:start] + " " + text[end:]


def _parse_node_clauses(stripped: str, line_no: int) -> Node:
    line_match = re.fullmatch(r"(\d{1,2})\s+([A-Za-z][A-Za-z0-9-]*|FILLER)\.?(?:\s+(.*))?", stripped)
    if line_match is None:
        raise CopybookError(f"line {line_no}: unsupported record description syntax")
    level = int(line_match.group(1))
    if not 1 <= level <= 49:
        raise CopybookError(f"line {line_no}: level must be in 1..49")
    name = line_match.group(2).upper()
    if not re.fullmatch(r"[A-Z][A-Z0-9-]*", name):
        raise CopybookError(f"line {line_no}: invalid COBOL name")
    rest = (line_match.group(3) or "").strip()
    if rest.endswith("."):
        rest = rest[:-1].rstrip()
    upper = rest.upper()
    unsupported = (
        "RENAMES",
        "COMP-1",
        "COMP-2",
        "COMPUTATIONAL-1",
        "COMPUTATIONAL-2",
        "BINARY",
        "INDEX",
        "POINTER",
        "PROCEDURE-POINTER",
        "FUNCTION-POINTER",
        "VALUE",
        "JUSTIFIED",
        "BLANK",
        "SYNC",
        "DEPENDING",
        "ASCENDING",
        "DESCENDING",
        "INDEXED",
    )
    for token in unsupported:
        if re.search(rf"\b{token}\b", upper):
            raise CopybookError(f"line {line_no}: unsupported clause rejected: {token}")

    occurs = 1
    occurs_match = re.search(r"\bOCCURS\s+(\d+)(?:\s+TIMES?)?\b", upper)
    working = upper
    if occurs_match is not None:
        occurs = int(occurs_match.group(1))
        if occurs <= 0 or occurs > MAX_OCCURS:
            raise CopybookError(f"line {line_no}: OCCURS count out of range")
        working = _remove_span(working, occurs_match.start(), occurs_match.end())
    if re.search(r"\bOCCURS\b", working):
        raise CopybookError(f"line {line_no}: malformed OCCURS clause")

    redefines: str | None = None
    redef_match = re.search(r"\bREDEFINES\s+([A-Z][A-Z0-9-]*)\b", working)
    if redef_match is not None:
        redefines = redef_match.group(1)
        working = _remove_span(working, redef_match.start(), redef_match.end())
    if re.search(r"\bREDEFINES\b", working):
        raise CopybookError(f"line {line_no}: malformed REDEFINES clause")
    if redefines == "FILLER":
        raise CopybookError(f"line {line_no}: FILLER cannot be a REDEFINES target")
    if redefines is not None and occurs > 1:
        raise CopybookError(f"line {line_no}: REDEFINES with OCCURS is unsupported")

    pic_spec: PicSpec | None = None
    pic_match = re.search(r"\b(?:PIC|PICTURE)\s+(?:IS\s+)?([A-Z0-9()]+)", working)
    if pic_match is not None:
        pic_spec = parse_pic(pic_match.group(1))
        working = _remove_span(working, pic_match.start(), pic_match.end())
    if re.search(r"\b(PIC|PICTURE)\b", working):
        raise CopybookError(f"line {line_no}: malformed PIC clause")

    usage = "DISPLAY"
    usage_match = re.search(
        r"\b(?:USAGE\s+(?:IS\s+)?)?(COMPUTATIONAL-3|COMP-3|PACKED-DECIMAL|DISPLAY)\b",
        working,
    )
    if usage_match is not None:
        usage = "COMP-3" if usage_match.group(1) in {"COMPUTATIONAL-3", "COMP-3", "PACKED-DECIMAL"} else "DISPLAY"
        working = _remove_span(working, usage_match.start(), usage_match.end())
    if re.search(r"\b(USAGE|COMPUTATIONAL|COMP)\b", working):
        raise CopybookError(f"line {line_no}: unsupported USAGE clause")

    sign_separate = False
    sign_position: str | None = None
    sign_match = re.search(
        r"\bSIGN\s+(?:IS\s+)?(LEADING|TRAILING)(?:\s+(SEPARATE))?(?:\s+CHARACTER)?\b",
        working,
    )
    if sign_match is not None:
        sign_position = sign_match.group(1)
        sign_separate = sign_match.group(2) == "SEPARATE"
        working = _remove_span(working, sign_match.start(), sign_match.end())
    if re.search(r"\bSIGN\b", working):
        raise CopybookError(f"line {line_no}: malformed SIGN clause")

    leftover = working.replace(".", " ").strip()
    if leftover:
        raise CopybookError(f"line {line_no}: unsupported clause text: {leftover}")

    if pic_spec is None:
        if usage != "DISPLAY" or sign_position is not None or sign_separate:
            raise CopybookError(f"line {line_no}: group item cannot carry PIC-only clauses")
        if name == "FILLER":
            raise CopybookError(f"line {line_no}: FILLER group is unsupported")
        return Node(level=level, name=name, line_no=line_no, occurs=occurs, redefines=redefines)

    if pic_spec.category == "TEXT":
        if usage != "DISPLAY" or sign_position is not None or sign_separate:
            raise CopybookError(f"line {line_no}: text PIC cannot use COMP-3 or SIGN clauses")
        if redefines is not None and occurs > 1:
            raise CopybookError(f"line {line_no}: REDEFINES with OCCURS is unsupported")
        return Node(
            level=level,
            name=name,
            line_no=line_no,
            pic=pic_spec,
            usage="DISPLAY",
            occurs=occurs,
            redefines=redefines,
        )

    if sign_position is not None and not pic_spec.signed:
        raise CopybookError(f"line {line_no}: SIGN clause requires S in PIC")
    if usage == "COMP-3" and sign_position is not None:
        raise CopybookError(f"line {line_no}: COMP-3 with SIGN clause is unsupported")
    if usage == "COMP-3" and pic_spec.category != "NUMERIC":
        raise CopybookError(f"line {line_no}: COMP-3 requires numeric PIC")
    return Node(
        level=level,
        name=name,
        line_no=line_no,
        pic=pic_spec,
        usage=usage,
        sign_separate=sign_separate,
        sign_position=sign_position,
        occurs=occurs,
        redefines=redefines,
    )


def _node_width(node: Node) -> int:
    if node.pic is None:
        raise CopybookError("internal: group node has no width")
    if node.pic.category == "TEXT":
        return node.pic.char_width
    digits = node.pic.integer_digits + node.pic.fraction_digits
    if node.usage == "COMP-3":
        return (digits + 2) // 2
    if node.pic.signed and node.sign_separate:
        return digits + 1
    return digits


def _node_size(node: Node) -> int:
    if node.pic is not None:
        return _node_width(node) * node.occurs
    return _children_size(node.children) * node.occurs


def _children_size(children: list[Node]) -> int:
    cursor = 0
    sibling_ranges: dict[str, tuple[int, int]] = {}
    for child in children:
        if child.redefines is not None:
            if child.redefines not in sibling_ranges:
                raise CopybookError(f"line {child.line_no}: REDEFINES target not an earlier sibling: {child.redefines}")
            start = sibling_ranges[child.redefines][0]
        else:
            start = cursor
        end = start + _node_size(child)
        sibling_ranges[child.name] = (start, end)
        cursor = max(cursor, end)
    return cursor


def _format_path(prefix: str, name: str, index: int | None) -> str:
    segment = f"{name}({index})" if index is not None else name
    return f"{prefix}.{segment}" if prefix else segment


def _overlap_is_declared(left: LeafField, right: LeafField) -> bool:
    left_targets = set(left.redefines_targets)
    right_targets = set(right.redefines_targets)
    if left_targets & right_targets:
        return True
    left_names = set(left.ancestor_names) | {left.name}
    right_names = set(right.ancestor_names) | {right.name}
    return bool(left_targets & right_names) or bool(right_targets & left_names)


def _layout_children(
    children: list[Node],
    start: int,
    prefix: str,
    inherited_targets: tuple[str, ...],
    leaves: list[LeafField],
    groups: list[GroupLayout],
) -> int:
    cursor = start
    sibling_ranges: dict[str, tuple[int, int]] = {}
    for child in children:
        targets = inherited_targets
        if child.redefines is not None:
            if child.redefines not in sibling_ranges:
                raise CopybookError(f"line {child.line_no}: REDEFINES target not an earlier sibling: {child.redefines}")
            child_start = sibling_ranges[child.redefines][0]
            targets = targets + (child.redefines,)
        else:
            child_start = cursor
        if child.pic is not None:
            width = _node_width(child)
            for occurrence in range(child.occurs):
                index = occurrence + 1 if child.occurs > 1 else None
                path = _format_path(prefix, child.name, index)
                digits = child.pic.integer_digits + child.pic.fraction_digits
                leaf = LeafField(
                    path=path,
                    name=child.name,
                    level=child.level,
                    pic_text=child.pic.pic_text,
                    category=child.pic.category,
                    usage=child.usage,
                    signed=child.pic.signed,
                    sign_separate=child.sign_separate,
                    sign_position=child.sign_position,
                    integer_digits=child.pic.integer_digits,
                    fraction_digits=child.pic.fraction_digits,
                    digits=digits,
                    width_bytes=width,
                    offset_start=child_start + occurrence * width,
                    offset_end=child_start + (occurrence + 1) * width,
                    ancestor_names=tuple(item for item in prefix.split(".") if item) if prefix else (),
                    redefines_targets=targets,
                    occurrence_index=index,
                )
                leaves.append(leaf)
                if len(leaves) > MAX_FIELDS:
                    raise CopybookError("expanded field count exceeds strict limit")
            child_end = child_start + width * child.occurs
        else:
            unit_size = _children_size(child.children)
            for occurrence in range(child.occurs):
                index = occurrence + 1 if child.occurs > 1 else None
                group_path = _format_path(prefix, child.name, index)
                group_start = child_start + occurrence * unit_size
                _layout_children(
                    child.children,
                    group_start,
                    group_path,
                    targets,
                    leaves,
                    groups,
                )
                groups.append(
                    GroupLayout(
                        path=group_path,
                        name=child.name,
                        level=child.level,
                        offset_start=group_start,
                        offset_end=group_start + unit_size,
                        occurs=child.occurs,
                    )
                )
            child_end = child_start + unit_size * child.occurs
        sibling_ranges[child.name] = (child_start, child_end)
        cursor = max(cursor, child_end)
    return cursor


def parse_copybook(source: str) -> CopybookLayout:
    if not isinstance(source, str):
        raise CopybookError("copybook source must be text")
    raw_bytes = source.encode("utf-8")
    if len(raw_bytes) > MAX_SOURCE_BYTES:
        raise CopybookError("copybook source exceeds 2 MB strict limit")
    nodes: list[Node] = []
    for line_no, raw_line in enumerate(source.splitlines(), start=1):
        stripped = _strip_sequence_area(raw_line)
        if stripped is None:
            continue
        nodes.append(_parse_node_clauses(stripped, line_no))
    if not nodes:
        raise CopybookError("copybook has no record description entries")
    root: Node | None = None
    stack: list[Node] = []
    names_seen: set[str] = set()
    for node in nodes:
        while stack and stack[-1].level >= node.level:
            stack.pop()
        if stack:
            parent = stack[-1]
            if parent.pic is not None:
                raise CopybookError(f"line {node.line_no}: elementary item cannot contain children")
            if node.level <= parent.level:
                raise CopybookError(f"line {node.line_no}: invalid nested level")
            parent.children.append(node)
        else:
            if node.level != 1:
                raise CopybookError(f"line {node.line_no}: non-01 item outside a record")
            if root is not None:
                raise CopybookError(f"line {node.line_no}: multiple 01 record headers are unsupported")
            if node.redefines is not None or node.occurs != 1:
                raise CopybookError(f"line {node.line_no}: 01 record cannot carry REDEFINES or OCCURS")
            root = node
        if node.name != "FILLER":
            if node.name in names_seen:
                raise CopybookError(f"line {node.line_no}: duplicate field/group name {node.name}")
            names_seen.add(node.name)
        stack.append(node)
    if root is None:
        raise CopybookError("copybook is missing a 01 record header")
    if root.pic is not None:
        raise CopybookError("01 record header must be a group, not an elementary PIC item")
    total_bytes = _children_size(root.children)
    if total_bytes <= 0:
        raise CopybookError("copybook layout has zero bytes")
    leaves: list[LeafField] = []
    groups: list[GroupLayout] = []
    _layout_children(root.children, 0, root.name, (), leaves, groups)
    if not leaves:
        raise CopybookError("copybook has no elementary fields")
    groups.insert(
        0,
        GroupLayout(
            path=root.name,
            name=root.name,
            level=root.level,
            offset_start=0,
            offset_end=total_bytes,
            occurs=1,
        ),
    )
    overlaps: list[OverlapEntry] = []
    for left_index in range(len(leaves)):
        left = leaves[left_index]
        for right_index in range(left_index + 1, len(leaves)):
            right = leaves[right_index]
            overlap_start = max(left.offset_start, right.offset_start)
            overlap_end = min(left.offset_end, right.offset_end)
            if overlap_start < overlap_end:
                declared = _overlap_is_declared(left, right)
                if not declared:
                    raise CopybookError(
                        f"undeclared overlapping fields: {left.path} and {right.path}"
                    )
                overlaps.append(
                    OverlapEntry(
                        left_path=left.path,
                        right_path=right.path,
                        overlap_start=overlap_start,
                        overlap_end=overlap_end,
                        declared_redefines=True,
                    )
                )
    return CopybookLayout(
        record_name=root.name,
        source_sha256=hashlib.sha256(raw_bytes).hexdigest(),
        fields=tuple(leaves),
        groups=tuple(groups),
        overlaps=tuple(overlaps),
        total_bytes=total_bytes,
    )


def _check_unscaled(field: LeafField, value: Any) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise CopybookError("unscaled value must be an integer")
    if field.category != "NUMERIC":
        raise CopybookError("numeric operation requires a numeric field")
    if not field.signed and value < 0:
        raise CopybookError("negative value cannot be encoded into unsigned field")
    if abs(value) >= 10**field.digits:
        raise CopybookError("unscaled value exceeds PIC digit capacity")
    return value


def _ascii_digits(unscaled: int, digits: int) -> str:
    return str(abs(unscaled)).zfill(digits)


def encode_unscaled(field: LeafField, value: int) -> bytes:
    if field.category == "TEXT":
        raise CopybookError("use encode_text for PIC X fields")
    number = _check_unscaled(field, value)
    digits = _ascii_digits(number, field.digits)
    if field.usage == "COMP-3":
        sign_nibble = 0xD if number < 0 else (0xC if field.signed else 0xF)
        digit_nibbles = [int(char) for char in digits]
        pad = field.width_bytes * 2 - (field.digits + 1)
        nibbles = [0] * pad + digit_nibbles + [sign_nibble]
        data = bytearray()
        for index in range(0, len(nibbles), 2):
            data.append((nibbles[index] << 4) | nibbles[index + 1])
        return bytes(data)
    if field.signed and field.sign_separate:
        sign_char = "-" if number < 0 else "+"
        if field.sign_position == "LEADING":
            return (sign_char + digits).encode("ascii")
        return (digits + sign_char).encode("ascii")
    if field.signed:
        overpunch_pos = "{ABCDEFGHI" if number >= 0 else "}JKLMNOPQR"
        last = overpunch_pos[int(digits[-1])]
        return (digits[:-1] + last).encode("ascii")
    return digits.encode("ascii")


def encode_text(field: LeafField, text: str) -> bytes:
    if field.category != "TEXT":
        raise CopybookError("encode_text requires a PIC X field")
    if not isinstance(text, str):
        raise CopybookError("text value must be a string")
    try:
        data = text.encode("ascii")
    except UnicodeEncodeError as exc:
        raise CopybookError("text value must be ASCII") from exc
    if len(data) != field.width_bytes:
        raise CopybookError("text value length must match PIC X width")
    return data


def decode_unscaled(field: LeafField, data: bytes) -> int:
    if field.category != "NUMERIC":
        raise CopybookError("numeric decode requires a numeric field")
    if not isinstance(data, bytes) or len(data) != field.width_bytes:
        raise CopybookError("encoded field length mismatch")
    if field.usage == "COMP-3":
        nibbles: list[int] = []
        for byte in data:
            nibbles.extend((byte >> 4, byte & 0x0F))
        pad = len(nibbles) - (field.digits + 1)
        if pad < 0:
            raise CopybookError("COMP-3 byte width is too small")
        if any(nibble != 0 for nibble in nibbles[:pad]):
            raise CopybookError("COMP-3 pad nibble must be zero")
        body = nibbles[pad:]
        sign_nibble = body[-1]
        digit_nibbles = body[:-1]
        if len(digit_nibbles) != field.digits or any(nibble > 9 for nibble in digit_nibbles):
            raise CopybookError("COMP-3 digit nibble must be 0-9")
        if sign_nibble == 0xD:
            if not field.signed:
                raise CopybookError("negative sign nibble in unsigned COMP-3 field")
            negative = True
        elif sign_nibble == 0xF:
            if field.signed:
                raise CopybookError("unsigned sign nibble F in signed COMP-3 field")
            negative = False
        elif sign_nibble == 0xC:
            if not field.signed:
                raise CopybookError("signed sign nibble C in unsigned COMP-3 field")
            negative = False
        else:
            raise CopybookError("invalid COMP-3 sign nibble")
        value = int("".join(str(nibble) for nibble in digit_nibbles))
        return -value if negative else value
    try:
        text = data.decode("ascii")
    except UnicodeDecodeError as exc:
        raise CopybookError("DISPLAY bytes must be ASCII") from exc
    if field.signed and field.sign_separate:
        if field.sign_position == "LEADING":
            sign_char, digits_text = text[0], text[1:]
        else:
            sign_char, digits_text = text[-1], text[:-1]
        if sign_char not in {"+", "-"}:
            raise CopybookError("invalid separate sign character")
        if len(digits_text) != field.digits or not digits_text.isdigit():
            raise CopybookError("DISPLAY digits are malformed")
        value = int(digits_text)
        return -value if sign_char == "-" else value
    if field.signed:
        last = text[-1]
        if last in "{ABCDEFGHI":
            negative = False
            digit = "{ABCDEFGHI".index(last)
        elif last in "}JKLMNOPQR":
            negative = True
            digit = "}JKLMNOPQR".index(last)
        else:
            raise CopybookError("invalid DISPLAY overpunch character")
        digits_text = text[:-1] + str(digit)
        if len(digits_text) != field.digits or not digits_text.isdigit():
            raise CopybookError("DISPLAY digits are malformed")
        value = int(digits_text)
        return -value if negative else value
    if len(text) != field.digits or not text.isdigit():
        raise CopybookError("DISPLAY digits are malformed")
    return int(text)


def encode_decimal(field: LeafField, value: Decimal | str | int) -> bytes:
    if field.category != "NUMERIC":
        raise CopybookError("decimal encoding requires a numeric field")
    if isinstance(value, bool):
        raise CopybookError("decimal value cannot be bool")
    try:
        decimal_value = value if isinstance(value, Decimal) else Decimal(value)
    except (InvalidOperation, ValueError, TypeError) as exc:
        raise CopybookError("invalid decimal value") from exc
    if not decimal_value.is_finite():
        raise CopybookError("decimal value must be finite")
    scaled = decimal_value * (10**field.fraction_digits)
    if scaled != scaled.to_integral_value():
        raise CopybookError("decimal value has more fractional precision than PIC scale")
    unscaled = int(scaled)
    return encode_unscaled(field, unscaled)


def decode_decimal(field: LeafField, data: bytes) -> Decimal:
    unscaled = decode_unscaled(field, data)
    return Decimal(unscaled).scaleb(-field.fraction_digits)


def decode_field(field: LeafField, data: bytes, offset_in_record: int = 0) -> dict[str, Any]:
    start = field.offset_start + offset_in_record
    end = field.offset_end + offset_in_record
    chunk = data[start:end]
    if len(chunk) != field.width_bytes:
        raise CopybookError("record is shorter than field bounds")
    if field.category == "TEXT":
        try:
            text = chunk.decode("ascii")
        except UnicodeDecodeError as exc:
            raise CopybookError("text field bytes must be ASCII") from exc
        return {"path": field.path, "kind": "text", "ascii": text, "hex": chunk.hex()}
    unscaled = decode_unscaled(field, chunk)
    decimal_value = Decimal(unscaled).scaleb(-field.fraction_digits)
    return {
        "path": field.path,
        "kind": "numeric",
        "unscaled": unscaled,
        "scale": field.fraction_digits,
        "decimal": format(decimal_value, "f"),
        "hex": chunk.hex(),
    }


def boundary_vectors(field: LeafField) -> list[dict[str, Any]]:
    vectors: list[dict[str, Any]] = []
    if field.category == "TEXT":
        text = ("A" * field.width_bytes) if field.width_bytes else ""
        encoded = encode_text(field, text)
        decoded_text = encoded.decode("ascii")
        vectors.append(
            {
                "kind": "text",
                "value": text,
                "hex": encoded.hex(),
                "width_bytes": len(encoded),
                "roundtrip_ok": decoded_text == text and len(encoded) == field.width_bytes,
            }
        )
        return vectors
    max_unscaled = 10**field.digits - 1
    min_nonzero = 1
    candidates = [0, min_nonzero, max_unscaled]
    if field.signed:
        candidates.extend([-min_nonzero, -max_unscaled])
    for unscaled in candidates:
        encoded = encode_unscaled(field, unscaled)
        if len(encoded) != field.width_bytes:
            raise CopybookError("boundary vector byte length mismatch")
        decoded = decode_unscaled(field, encoded)
        if decoded != unscaled:
            raise CopybookError("boundary vector round-trip mismatch")
        decimal_value = Decimal(unscaled).scaleb(-field.fraction_digits)
        if encode_decimal(field, decimal_value) != encoded:
            raise CopybookError("decimal boundary vector mismatch")
        if decode_decimal(field, encoded) != decimal_value:
            raise CopybookError("decimal boundary decode mismatch")
        vectors.append(
            {
                "kind": "numeric",
                "unscaled": unscaled,
                "decimal": format(decimal_value, "f"),
                "hex": encoded.hex(),
                "width_bytes": len(encoded),
                "sign_nibble": encoded[-1] & 0x0F if field.usage == "COMP-3" else None,
                "roundtrip_ok": True,
            }
        )
    return vectors


def _canonical_json(value: Any) -> str:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False)


def build_certificate(
    layout: CopybookLayout,
    *,
    records: list[dict[str, Any]] | None = None,
    lean_proof: dict[str, Any] | None = None,
) -> dict[str, Any]:
    field_rows = []
    for leaf in layout.fields:
        row = {
            "path": leaf.path,
            "name": leaf.name,
            "level": leaf.level,
            "pic": leaf.pic_text,
            "category": leaf.category,
            "usage": leaf.usage,
            "signed": leaf.signed,
            "sign_separate": leaf.sign_separate,
            "sign_position": leaf.sign_position,
            "integer_digits": leaf.integer_digits,
            "fraction_digits": leaf.fraction_digits,
            "digits": leaf.digits,
            "width_bytes": leaf.width_bytes,
            "offset_start": leaf.offset_start,
            "offset_end": leaf.offset_end,
            "occurrence_index": leaf.occurrence_index,
            "redefines_targets": list(leaf.redefines_targets),
            "encoding": (
                "DISPLAY_ASCII_TEXT"
                if leaf.category == "TEXT"
                else ("COMP3_PACKED_DECIMAL" if leaf.usage == "COMP-3" else "DISPLAY_DECIMAL")
            ),
            "boundary_vectors": boundary_vectors(leaf),
        }
        field_rows.append(row)
    body: dict[str, Any] = {
        "schema": SCHEMA,
        "authority": AUTHORITY,
        "promotion": PROMOTION,
        "claim_ceiling": CLAIM_CEILING,
        "record_name": layout.record_name,
        "source_sha256": layout.source_sha256,
        "total_bytes": layout.total_bytes,
        "field_count": len(layout.fields),
        **layout.to_dict(),
        "fields": field_rows,
        "comp3_semantics": {
            "model": "PACKED_DECIMAL_COMP3_STRICT",
            "positive_sign_nibbles": ["0xC", "0xF"],
            "negative_sign_nibble": "0xD",
            "invalid_nibbles_rejected": True,
            "unsigned_sign_nibble": "0xF",
            "signed_positive_nibble": "0xC",
            "scale_truncation_rejected": True,
            "width_formula": "(digits + 2) // 2",
        },
        "display_semantics": {
            "signed_default": "ASCII_OVERPUNCH_ZONED",
            "signed_separate": "SIGN_LEADING_OR_TRAILING_SEPARATE",
            "unsigned": "ASCII_DIGITS",
        },
        "invariants": {
            "fields_contiguous_or_declared_redefines": True,
            "widths_positive": all(field.width_bytes > 0 for field in layout.fields),
            "comp3_width_formula": all(
                field.width_bytes == (field.digits + 2) // 2
                for field in layout.fields
                if field.usage == "COMP-3" and field.category == "NUMERIC"
            ),
            "display_width_formula": all(
                field.width_bytes
                == (
                    field.integer_digits + field.fraction_digits + (1 if field.signed and field.sign_separate else 0)
                    if field.category == "NUMERIC"
                    else field.width_bytes
                )
                for field in layout.fields
                if field.usage == "DISPLAY"
            ),
            "overlaps_declared_redefines_only": all(item.declared_redefines for item in layout.overlaps),
            "all_boundary_roundtrips_ok": all(
                vector["roundtrip_ok"] for row in field_rows for vector in row["boundary_vectors"]
            ),
            "mapping_total_equals_layout_total": all(
                field.offset_end <= layout.total_bytes for field in layout.fields
            )
            and max(field.offset_end for field in layout.fields) == layout.total_bytes,
        },
    }
    if records is not None:
        body["records"] = records
    if lean_proof is not None:
        body["lean_proof"] = lean_proof
    body["certificate_sha256"] = hashlib.sha256(_canonical_json(body).encode("utf-8")).hexdigest()
    return body


_EXPECTED_INVARIANTS = {
    "fields_contiguous_or_declared_redefines",
    "widths_positive",
    "comp3_width_formula",
    "display_width_formula",
    "overlaps_declared_redefines_only",
    "all_boundary_roundtrips_ok",
    "mapping_total_equals_layout_total",
}
_FIELD_ROW_KEYS = (
    "path",
    "name",
    "level",
    "pic",
    "category",
    "usage",
    "signed",
    "sign_separate",
    "sign_position",
    "integer_digits",
    "fraction_digits",
    "digits",
    "width_bytes",
    "offset_start",
    "offset_end",
    "occurrence_index",
    "redefines_targets",
    "encoding",
    "boundary_vectors",
)


def _strict_int(value: Any) -> bool:
    return type(value) is int


def _canonical_label(value: Any) -> bool:
    return (
        isinstance(value, str)
        and bool(value)
        and value == value.strip()
        and len(value) <= 512
        and not any(ord(ch) < 32 or ord(ch) == 127 for ch in value)
    )


def _expected_width(spec: PicSpec, usage: str, sign_separate: bool) -> int:
    if spec.category == "TEXT":
        return spec.char_width
    digits = spec.integer_digits + spec.fraction_digits
    if usage == "COMP-3":
        return (digits + 2) // 2
    if spec.signed and sign_separate:
        return digits + 1
    return digits


def verify_certificate(cert: dict[str, Any]) -> list[str]:
    errors: list[str] = []
    if not isinstance(cert, dict):
        return ["certificate must be a mapping"]
    required = (
        "schema",
        "authority",
        "promotion",
        "claim_ceiling",
        "record_name",
        "source_sha256",
        "total_bytes",
        "field_count",
        "fields",
        "invariants",
        "certificate_sha256",
    )
    for key in required:
        if key not in cert:
            errors.append(f"missing field: {key}")
    if errors:
        return errors
    if cert["schema"] != SCHEMA:
        errors.append("unsupported schema")
    if cert["authority"] != AUTHORITY or cert["promotion"] != PROMOTION:
        errors.append("authority/promotion must remain NONE/HOLD")
    if cert["claim_ceiling"] != CLAIM_CEILING:
        errors.append("claim ceiling mismatch")
    if not _canonical_label(cert["record_name"]):
        errors.append("record_name must be canonical non-empty text")
    if not isinstance(cert["source_sha256"], str) or re.fullmatch(r"[0-9a-f]{64}", cert["source_sha256"]) is None:
        errors.append("source_sha256 must be lowercase SHA-256")
    if not _strict_int(cert["total_bytes"]) or cert["total_bytes"] <= 0:
        errors.append("total_bytes must be a positive integer")
    if not _strict_int(cert["field_count"]) or cert["field_count"] <= 0:
        errors.append("field_count must be a positive integer")
    fields = cert["fields"]
    if not isinstance(fields, list) or not fields:
        errors.append("fields must be a non-empty list")
    elif _strict_int(cert["field_count"]) and cert["field_count"] != len(fields):
        errors.append("field list or field_count mismatch")
    invariants = cert.get("invariants")
    if (
        not isinstance(invariants, dict)
        or set(invariants) != _EXPECTED_INVARIANTS
        or not all(value is True for value in invariants.values())
    ):
        errors.append("all invariants must be true")
    max_end = 0
    seen_paths: set[str] = set()
    if isinstance(fields, list) and fields:
        total = cert["total_bytes"] if _strict_int(cert["total_bytes"]) else None
        for index, row in enumerate(fields):
            prefix = f"field[{index}]"
            if not isinstance(row, dict):
                errors.append(prefix + " must be a mapping")
                continue
            missing = [key for key in _FIELD_ROW_KEYS if key not in row]
            if missing:
                errors.append(prefix + " missing keys: " + ",".join(missing))
                continue
            if not _canonical_label(row["path"]) or row["path"] in seen_paths:
                errors.append(prefix + " path must be unique canonical text")
            else:
                seen_paths.add(row["path"])
            if not _canonical_label(row["name"]):
                errors.append(prefix + " name must be canonical text")
            if not _strict_int(row["level"]) or not 1 <= row["level"] <= 49:
                errors.append(prefix + " level out of range")
            category = row["category"]
            usage = row["usage"]
            if category not in {"NUMERIC", "TEXT"}:
                errors.append(prefix + " invalid category")
            if usage not in {"DISPLAY", "COMP-3"}:
                errors.append(prefix + " invalid usage")
            if category == "TEXT" and usage != "DISPLAY":
                errors.append(prefix + " text fields require DISPLAY")
            if usage == "COMP-3" and category != "NUMERIC":
                errors.append(prefix + " COMP-3 requires numeric PIC")
            for bool_key in ("signed", "sign_separate"):
                if type(row[bool_key]) is not bool:
                    errors.append(prefix + " " + bool_key + " must be boolean")
            sign_position = row["sign_position"]
            if sign_position not in {None, "LEADING", "TRAILING"}:
                errors.append(prefix + " invalid sign_position")
            if row["sign_separate"] is True and row["signed"] is not True:
                errors.append(prefix + " separate sign requires signed field")
            if sign_position is not None and row["signed"] is not True:
                errors.append(prefix + " sign position requires signed field")
            if usage == "COMP-3" and sign_position is not None:
                errors.append(prefix + " COMP-3 cannot carry explicit SIGN clause")
            for int_key in (
                "integer_digits",
                "fraction_digits",
                "digits",
                "width_bytes",
                "offset_start",
                "offset_end",
            ):
                if not _strict_int(row[int_key]) or row[int_key] < 0:
                    errors.append(prefix + " " + int_key + " must be a non-negative integer")
            if not _strict_int(row["width_bytes"]) or row["width_bytes"] <= 0:
                errors.append(prefix + " width_bytes must be positive")
            if (
                _strict_int(row["integer_digits"])
                and _strict_int(row["fraction_digits"])
                and _strict_int(row["digits"])
                and row["integer_digits"] + row["fraction_digits"] != row["digits"]
            ):
                errors.append(prefix + " digit components mismatch")
            if (
                _strict_int(row["offset_start"])
                and _strict_int(row["offset_end"])
                and _strict_int(row["width_bytes"])
                and row["offset_end"] != row["offset_start"] + row["width_bytes"]
            ):
                errors.append(prefix + " offsets must match width")
            if total is not None and _strict_int(row["offset_end"]) and row["offset_end"] > total:
                errors.append(prefix + " exceeds total_bytes")
            if _strict_int(row["offset_end"]):
                max_end = max(max_end, row["offset_end"])
            if row["occurrence_index"] is not None and (
                not _strict_int(row["occurrence_index"]) or row["occurrence_index"] < 1
            ):
                errors.append(prefix + " occurrence_index invalid")
            targets = row["redefines_targets"]
            if not isinstance(targets, list) or any(not _canonical_label(item) for item in targets):
                errors.append(prefix + " redefines_targets malformed")
            expected_encoding = (
                "DISPLAY_ASCII_TEXT"
                if category == "TEXT"
                else ("COMP3_PACKED_DECIMAL" if usage == "COMP-3" else "DISPLAY_DECIMAL")
            )
            if row["encoding"] != expected_encoding:
                errors.append(prefix + " encoding mismatch")
            try:
                spec = parse_pic(row["pic"])
            except CopybookError:
                errors.append(prefix + " invalid PIC")
                spec = None
            if spec is not None:
                if (
                    spec.category != category
                    or spec.signed != row["signed"]
                    or spec.integer_digits != row["integer_digits"]
                    or spec.fraction_digits != row["fraction_digits"]
                    or spec.pic_text != row["pic"]
                    or spec.signed != row["signed"]
                    or _expected_width(spec, usage, row["sign_separate"]) != row["width_bytes"]
                ):
                    errors.append(prefix + " PIC model mismatch")
            vectors = row["boundary_vectors"]
            if not isinstance(vectors, list) or not vectors:
                errors.append(prefix + " boundary_vectors missing")
            else:
                for vector in vectors:
                    if not isinstance(vector, dict) or vector.get("roundtrip_ok") is not True:
                        errors.append(prefix + " boundary vector roundtrip invalid")
                        continue
                    if not _strict_int(vector.get("width_bytes")) or vector.get("width_bytes") != row["width_bytes"]:
                        errors.append(prefix + " boundary vector width mismatch")
                    hex_value = vector.get("hex")
                    if (
                        not isinstance(hex_value, str)
                        or re.fullmatch(r"(?:[0-9a-f]{2})*", hex_value) is None
                        or len(hex_value) != 2 * row["width_bytes"]
                    ):
                        errors.append(prefix + " boundary vector hex invalid")
    if _strict_int(cert["total_bytes"]) and fields and max_end != cert["total_bytes"]:
        errors.append("layout total bytes mismatch")
    if not isinstance(cert["certificate_sha256"], str) or re.fullmatch(r"[0-9a-f]{64}", cert["certificate_sha256"]) is None:
        errors.append("certificate_sha256 must be lowercase SHA-256")
    body = {key: value for key, value in cert.items() if key != "certificate_sha256"}
    try:
        digest = hashlib.sha256(_canonical_json(body).encode("utf-8")).hexdigest()
    except (TypeError, ValueError) as exc:
        errors.append(f"certificate body is not canonical JSON: {exc}")
    else:
        if digest != cert["certificate_sha256"]:
            errors.append("certificate_sha256 mismatch")
    return errors
