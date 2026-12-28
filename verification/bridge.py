"""Translate reviewed Web pure core functions into Lean 4 models.

Fails closed on unexpected imports, decoy function/type definitions, signature
edits, data/error layout edits, or body structure changes across
src/router.emel, src/page.emel, and src/limit.emel.
"""

from __future__ import annotations

import argparse
import difflib
import re
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ROUTER_SOURCE = ROOT / "src/router.emel"
PAGE_SOURCE = ROOT / "src/page.emel"
LIMIT_SOURCE = ROOT / "src/limit.emel"
DEST = ROOT / "verification/WebProof/Extracted.lean"

ROUTER_FUNCTIONS = (
    "normalize_segments",
    "normalize_loop",
    "match_pattern",
    "match_pattern_loop",
    "contains_method",
    "canonical_methods",
    "resolve",
    "resolve_loop",
)
PAGE_FUNCTIONS = ("page_bounds",)
LIMIT_FUNCTIONS = ("check_window",)
FUNCTIONS = ROUTER_FUNCTIONS + PAGE_FUNCTIONS + LIMIT_FUNCTIONS

ROUTER_TYPES: dict[str, tuple[str, tuple[object, ...]]] = {
    "UnsafePath": ("error", (("segment", "String"),)),
    "Segment": ("enum", ("Literal(String)", "Param(String)")),
    "MatchSpec": ("type", (("method", "Method"), ("pattern", "List[Segment]"))),
    "RouteOutcome": (
        "enum",
        (
            "Matched(Int, Map[String, String])",
            "MethodNotAllowed(List[Method])",
            "NotFound",
        ),
    ),
}
PAGE_TYPES: dict[str, tuple[str, tuple[object, ...]]] = {
    "InvalidPage": ("error", (("page", "Int"), ("limit", "Int"), ("total", "Int"))),
    "PageMeta": (
        "type",
        (
            ("page", "Int"),
            ("limit", "Int"),
            ("total", "Int"),
            ("total_pages", "Int"),
            ("from", "Int"),
            ("to", "Int"),
            ("has_prev", "Bool"),
            ("has_next", "Bool"),
        ),
    ),
}
LIMIT_TYPES: dict[str, tuple[str, tuple[object, ...]]] = {
    "InvalidLimit": ("error", (("window", "Int"), ("max_requests", "Int"))),
    "WindowState": ("type", (("window_start", "Int"), ("count", "Int"))),
    "Decision": (
        "type",
        (
            ("allowed", "Bool"),
            ("remaining", "Int"),
            ("retry_after", "Int"),
            ("next", "WindowState"),
        ),
    ),
}
BRIDGED_TYPES = tuple(ROUTER_TYPES) + tuple(PAGE_TYPES) + tuple(LIMIT_TYPES)

ALLOWED_IMPORT = re.compile(
    r"import\s+(?:Std(?:\.[A-Za-z0-9_]+)+|Data(?:\.[A-Za-z0-9_]+)*|Lib|Web)"
    r"(?:\.\{\s*[A-Za-z_][A-Za-z0-9_]*(?:\s*,\s*[A-Za-z_][A-Za-z0-9_]*)*\s*,?\s*\})?"
)

HEADERS = {
    "normalize_segments": "(raw: List[String]) -> List[String] fails UnsafePath",
    "normalize_loop": "(raw: List[String], acc: List[String]) -> List[String] fails UnsafePath",
    "match_pattern": "(pattern: List[Segment], path: List[String]) -> Option[Map[String, String]]",
    "match_pattern_loop": (
        "( pattern: List[Segment], path: List[String], params: Map[String, String], )"
        " -> Option[Map[String, String]]"
    ),
    "contains_method": "(methods: List[Method], target: Method) -> Bool",
    "canonical_methods": "(found: List[Method]) -> List[Method]",
    "resolve": "(specs: List[MatchSpec], method: Method, path: List[String]) -> RouteOutcome",
    "resolve_loop": (
        "( specs: List[MatchSpec], method: Method, path: List[String],"
        " index: Int, allowed: List[Method], ) -> RouteOutcome"
    ),
    "page_bounds": "(total: Int, page: Int, limit: Int) -> PageMeta fails InvalidPage",
    "check_window": (
        "(state: WindowState, now: Int, window_size: Int, max_requests: Int)"
        " -> Decision fails InvalidLimit"
    ),
}

METHOD_TO_LEAN = {
    "Get": ".get",
    "Head": ".head",
    "Post": ".post",
    "Put": ".put",
    "Patch": ".patch",
    "Delete": ".delete",
    "Options": ".options",
}


def _read_exact(path: Path) -> str:
    with open(path, "r", encoding="utf-8", newline="") as fp:
        return fp.read()


def _mask_comments_and_strings(source: str) -> str:
    """Replace `#` comments and `"..."` / `\"\"\"...\"\"\"` literals with spaces of identical length.

    Newlines (`\\n`, `\\r`) are preserved so line numbers and byte offsets remain identical.
    """
    out = list(source)
    n = len(source)
    i = 0
    while i < n:
        ch = source[i]
        if ch == "#":
            while i < n and source[i] not in ("\n", "\r"):
                out[i] = " "
                i += 1
        elif source.startswith('"""', i):
            for k in range(i, i + 3):
                out[k] = " "
            i += 3
            while i < n:
                if source[i] == "\\" and i + 1 < n:
                    out[i] = " "
                    if source[i + 1] not in ("\n", "\r"):
                        out[i + 1] = " "
                    i += 2
                elif source.startswith('"""', i):
                    for k in range(i, i + 3):
                        out[k] = " "
                    i += 3
                    break
                else:
                    if source[i] not in ("\n", "\r"):
                        out[i] = " "
                    i += 1
        elif ch == '"':
            out[i] = " "
            i += 1
            while i < n:
                if source[i] == "\\" and i + 1 < n:
                    out[i] = " "
                    if source[i + 1] not in ("\n", "\r"):
                        out[i + 1] = " "
                    i += 2
                elif source[i] == '"':
                    out[i] = " "
                    i += 1
                    break
                else:
                    if source[i] not in ("\n", "\r"):
                        out[i] = " "
                    i += 1
        else:
            i += 1
    return "".join(out)


def _split_top_level_commas(text: str) -> list[str]:
    parts: list[str] = []
    depth = 0
    start = 0
    for idx, ch in enumerate(text):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif ch == "," and depth == 0:
            item = text[start:idx].strip()
            if item:
                parts.append(item)
            start = idx + 1
    tail = text[start:].strip()
    if tail:
        parts.append(tail)
    return parts


def check_imports(source: str, label: str = "<source>") -> None:
    masked = _mask_comments_and_strings(source)
    blocked_names = set(FUNCTIONS) | set(BRIDGED_TYPES)
    for lineno, raw in enumerate(masked.splitlines(), 1):
        line = raw.strip()
        if not line:
            continue
        if re.search(r"\bimport\b", line):
            if not ALLOWED_IMPORT.fullmatch(raw.rstrip()):
                raise ValueError(f"{label}:{lineno}: unsupported import: {line}")
            sel = re.search(r"\.\{([^}]*)\}", raw)
            if sel:
                imported = {
                    item.strip() for item in sel.group(1).split(",") if item.strip()
                }
                shadowed = imported.intersection(blocked_names)
                if shadowed:
                    names = ", ".join(sorted(shadowed))
                    raise ValueError(
                        f"{label}:{lineno}: selective import shadows bridged symbol(s): {names}"
                    )


def check_types(
    source: str,
    expected: dict[str, tuple[str, tuple[object, ...]]],
    label: str = "<source>",
) -> None:
    masked = _mask_comments_and_strings(source)
    for name, (kind, spec) in expected.items():
        if len(re.findall(rf"\b(?:error|type|enum)\s+{re.escape(name)}\b", masked)) != 1:
            raise ValueError(f"{label}: {name}: expected exactly one type/error/enum definition")
        if kind in ("error", "type"):
            pattern = rf"^(?:pub\s+)?{kind}\s+{re.escape(name)}\s*\(([^)]*)\)"
            matches = list(re.finditer(pattern, masked, re.MULTILINE | re.DOTALL))
            if len(matches) != 1:
                raise ValueError(f"{label}: {name}: expected exactly one top-level {kind} definition")
            raw_fields = _split_top_level_commas(matches[0].group(1))
            parsed_fields: list[tuple[str, str]] = []
            for field in raw_fields:
                if ":" not in field:
                    raise ValueError(f"{label}: {name}: malformed field {field!r}")
                fname, ftype = field.split(":", 1)
                parsed_fields.append((" ".join(fname.split()), " ".join(ftype.split())))
            if tuple(parsed_fields) != spec:
                raise ValueError(
                    f"{label}: {name}: fields changed ({tuple(parsed_fields)!r} != {spec!r})"
                )
        elif kind == "enum":
            pattern = rf"^(?:pub\s+)?enum\s+{re.escape(name)}\s*\{{([^}}]*)\}}"
            matches = list(re.finditer(pattern, masked, re.MULTILINE | re.DOTALL))
            if len(matches) != 1:
                raise ValueError(f"{label}: {name}: expected exactly one top-level enum definition")
            variants = tuple(
                " ".join(line.split())
                for line in matches[0].group(1).splitlines()
                if line.strip()
            )
            if variants != spec:
                raise ValueError(
                    f"{label}: {name}: variants changed ({variants!r} != {spec!r})"
                )
        else:
            raise ValueError(f"{label}: {name}: unknown kind {kind!r}")


def parse_functions(
    source: str, names: tuple[str, ...]
) -> tuple[dict[str, str], dict[str, str]]:
    masked = _mask_comments_and_strings(source)
    headers: dict[str, str] = {}
    bodies: dict[str, str] = {}
    for name in names:
        if len(re.findall(rf"\bfn\s+{re.escape(name)}\b", masked)) != 1:
            raise ValueError(f"{name}: expected exactly one definition in source")
        pattern = rf"^(?:pub )?fn {re.escape(name)}\b([^{{]*?)\{{\n(.*?)^\}}$"
        matches = list(re.finditer(pattern, masked, re.MULTILINE | re.DOTALL))
        if len(matches) != 1:
            raise ValueError(f"{name}: expected exactly one top-level definition")
        m = matches[0]
        if not re.match(rf"(?:pub )?fn {re.escape(name)}\b", masked[m.start() : m.end()]):
            raise ValueError(f"{name}: definition is not grounded in unmasked code")
        if " ".join(masked[m.start(1) : m.end(1)].split()) != " ".join(
            source[m.start(1) : m.end(1)].split()
        ):
            raise ValueError(f"{name}: unexpected comment or string inside signature")
        headers[name] = " ".join(source[m.start(1) : m.end(1)].split())
        bodies[name] = " ".join(source[m.start(2) : m.end(2)].split())
    return headers, bodies


def _require_match(bodies: dict[str, str], name: str, pattern: str) -> tuple[str, ...]:
    match = re.fullmatch(pattern, bodies[name])
    if not match:
        raise ValueError(f"{name}: body structure changed; review the source and its Lean model")
    return match.groups()


def _parse_method_list(raw_list: str) -> str:
    items = [item.strip() for item in raw_list.split(",")]
    lean_items: list[str] = []
    for item in items:
        if item not in METHOD_TO_LEAN:
            raise ValueError(f"canonical_methods: unknown HTTP method {item!r}")
        lean_items.append(METHOD_TO_LEAN[item])
    return "[" + ", ".join(lean_items) + "]"


def extract(router_src: str, page_src: str, limit_src: str) -> str:
    check_imports(router_src, "src/router.emel")
    check_imports(page_src, "src/page.emel")
    check_imports(limit_src, "src/limit.emel")

    check_types(router_src, ROUTER_TYPES, "src/router.emel")
    check_types(page_src, PAGE_TYPES, "src/page.emel")
    check_types(limit_src, LIMIT_TYPES, "src/limit.emel")

    r_headers, r_bodies = parse_functions(router_src, ROUTER_FUNCTIONS)
    p_headers, p_bodies = parse_functions(page_src, PAGE_FUNCTIONS)
    l_headers, l_bodies = parse_functions(limit_src, LIMIT_FUNCTIONS)

    headers = {**r_headers, **p_headers, **l_headers}
    bodies = {**r_bodies, **p_bodies, **l_bodies}

    for name in FUNCTIONS:
        if headers[name] != HEADERS[name]:
            raise ValueError(f"{name}: signature changed; review the source and its Lean model")

    # Router pure functions
    _require_match(bodies, "normalize_segments", r"normalize_loop\(raw, \[\]\)")
    (drop_seg, bad1, bad2, bad_slash, bad_bslash) = _require_match(
        bodies,
        "normalize_loop",
        r'raw match \{ \[\] -> List\.reverse\(acc\) \[seg, \.\.rest\] -> \{ '
        r'if seg == "([^"]*)" \{ normalize_loop\(rest, acc\) \} else \{ '
        r'if seg == "([^"]*)" \|\| seg == "([^"]*)" \|\| '
        r'String\.contains\(seg, "([^"]*)"\) \|\| String\.contains\(seg, "([^"]*)"\) '
        r'\{ fail UnsafePath\(segment: seg\) \} '
        r"else \{ normalize_loop\(rest, \[seg, \.\.acc\]\) \} \} \} \}",
    )
    if (drop_seg, bad1, bad2, bad_slash, bad_bslash) != ("", ".", "..", "/", "\\\\"):
        raise ValueError(
            f"normalize_loop: unexpected segment literals "
            f"{(drop_seg, bad1, bad2, bad_slash, bad_bslash)!r}"
        )

    _require_match(bodies, "match_pattern", r"match_pattern_loop\(pattern, path, Map\.empty\(\)\)")
    _require_match(
        bodies,
        "match_pattern_loop",
        r"\(pattern, path\) match \{ \(\[\], \[\]\) -> Some\(params\) "
        r"\(\[Literal\(expected\), \.\.prest\], \[actual, \.\.srest\]\) -> \{ "
        r"if expected == actual \{ match_pattern_loop\(prest, srest, params\) \} else \{ None \} \} "
        r"\(\[Param\(name\), \.\.prest\], \[actual, \.\.srest\]\) -> \{ "
        r"match_pattern_loop\(prest, srest, Map\.insert\(params, name, actual\)\) \} _ -> None \}",
    )
    _require_match(
        bodies,
        "contains_method",
        r"methods match \{ \[\] -> False \[m, \.\.rest\] -> \{ "
        r"if m == target \{ True \} else \{ contains_method\(rest, target\) \} \} \}",
    )
    (method_order_raw,) = _require_match(
        bodies,
        "canonical_methods",
        r"List\.filter\(\[([A-Za-z, ]+)\], \|m\| contains_method\(found, m\)\)",
    )
    lean_method_order = _parse_method_list(method_order_raw)

    (resolve_start,) = _require_match(
        bodies, "resolve", r"resolve_loop\(specs, method, path, ([0-9]+), \[\]\)"
    )
    (step_none, step_other) = _require_match(
        bodies,
        "resolve_loop",
        r"specs match \{ \[\] -> \{ allowed match \{ \[\] -> NotFound "
        r"_ -> MethodNotAllowed\(canonical_methods\(allowed\)\) \} \} "
        r"\[spec, \.\.rest\] -> \{ match_pattern\(spec\.pattern, path\) match \{ "
        r"None -> resolve_loop\(rest, method, path, index \+ ([0-9]+), allowed\) "
        r"Some\(params\) -> \{ if spec\.method == method \{ Matched\(index, params\) \} "
        r"else \{ resolve_loop\(rest, method, path, index \+ ([0-9]+), \[spec\.method, \.\.allowed\]\) \} \} \} \} \}",
    )

    # Pagination pure function
    (
        pb_tot_lt,
        pb_page_lt,
        pb_lim_lt,
        pb_zero,
        pb_sub1,
        pb_add1,
        pb_off_sub,
    ) = _require_match(
        bodies,
        "page_bounds",
        r"if total < ([0-9]+) \|\| page < ([0-9]+) \|\| limit < ([0-9]+) \{ "
        r"fail InvalidPage\(page:, limit:, total:\) \} "
        r"total_pages = if total == ([0-9]+) \{ 0 \} else \{ \(total - ([0-9]+)\) / limit \+ ([0-9]+) \} "
        r"offset_pages = page - ([0-9]+) "
        r"if total == 0 \|\| offset_pages > total / limit \{ "
        r"PageMeta\( page:, limit:, total:, total_pages:, from: total, to: total, "
        r"has_prev: total > 0, has_next: False, \) \} else \{ "
        r"from = offset_pages \* limit remaining = total - from "
        r"width = if limit < remaining \{ limit \} else \{ remaining \} "
        r"to = from \+ width "
        r"PageMeta\( page:, limit:, total:, total_pages:, from:, to:, "
        r"has_prev: from > 0, has_next: to < total, \) \}",
    )

    # RateLimit pure function
    (
        rl_win_le,
        rl_max_le,
        rl_rem1,
        rl_cnt1,
        rl_rem2,
        rl_cnt2,
        rl_inc,
    ) = _require_match(
        bodies,
        "check_window",
        r"if window_size <= ([0-9]+) \|\| max_requests <= ([0-9]+) \{ "
        r"fail InvalidLimit\(window: window_size, max_requests:\) \} "
        r"if state\.window_start < 0 \|\| state\.count < 0 \|\| now < state\.window_start \{ "
        r"Decision\( allowed: True, remaining: max_requests - ([0-9]+), retry_after: 0, "
        r"next: WindowState\(window_start: now, count: ([0-9]+)\), \) \} else \{ "
        r"elapsed = now - state\.window_start "
        r"if elapsed >= window_size \{ "
        r"Decision\( allowed: True, remaining: max_requests - ([0-9]+), retry_after: 0, "
        r"next: WindowState\(window_start: now, count: ([0-9]+)\), \) \} else \{ "
        r"if state\.count < max_requests \{ "
        r"next_count = state\.count \+ ([0-9]+) "
        r"Decision\( allowed: True, remaining: max_requests - next_count, retry_after: 0, "
        r"next: WindowState\(window_start: state\.window_start, count: next_count\), \) \} else \{ "
        r"Decision\(allowed: False, remaining: 0, retry_after: window_size - elapsed, next: state\) \} \} \}",
    )

    router_sha = sha256(router_src.encode("utf-8")).hexdigest()
    page_sha = sha256(page_src.encode("utf-8")).hexdigest()
    limit_sha = sha256(limit_src.encode("utf-8")).hexdigest()

    return f"""-- Generated by verification/bridge.py from src/router.emel, src/page.emel, src/limit.emel.
-- Review any source change carefully before running verification/bridge.py --write.
-- Bound sources (SHA-256) router={router_sha} page={page_sha} limit={limit_sha}

namespace WebProof

/-- Maximum signed 32-bit integer (`2^31 - 1`). -/
abbrev maxInt : Int := 2147483647

/-- Minimum signed 32-bit integer (`-2^31`). -/
abbrev minInt : Int := -2147483648

/-- Two's-complement 32-bit signed integer wraparound. -/
def wrap (x : Int) : Int := x.bmod (2 ^ 32)

/-- Signed 32-bit truncating integer division. -/
def wrapDiv (a b : Int) : Int := wrap (Int.tdiv a b)

-- ============================================================================
-- Path normalization (src/router.emel)
-- ============================================================================

structure UnsafePath where
  segment : String
  deriving Repr, DecidableEq

def normalizeLoop : List String → List String → Except UnsafePath (List String)
  | [], acc => .ok acc.reverse
  | seg :: rest, acc =>
    if seg == "{drop_seg}" then
      normalizeLoop rest acc
    else if seg == "{bad1}" || seg == "{bad2}" || seg.contains '{bad_slash}' || seg.contains '{bad_bslash}' then
      .error ⟨seg⟩
    else
      normalizeLoop rest (seg :: acc)

def normalizeSegments (raw : List String) : Except UnsafePath (List String) :=
  normalizeLoop raw []

-- ============================================================================
-- Route matching & resolution (src/router.emel)
-- ============================================================================

inductive Method where
  | get
  | head
  | post
  | put
  | patch
  | delete
  | options
  deriving Repr, DecidableEq

inductive Segment where
  | literal (value : String)
  | param (name : String)
  deriving Repr, DecidableEq

structure MatchSpec where
  method : Method
  pattern : List Segment
  deriving Repr, DecidableEq

abbrev Params := List (String × String)

def insertParam (params : Params) (name value : String) : Params :=
  (name, value) :: params.filter (fun p => p.1 != name)

def lookupParam : Params → String → Option String
  | [], _ => none
  | (k, v) :: rest, name => if k == name then some v else lookupParam rest name

inductive RouteOutcome where
  | matched (index : Int) (params : Params)
  | methodNotAllowed (allowed : List Method)
  | notFound
  deriving Repr, DecidableEq

def matchPatternLoop : List Segment → List String → Params → Option Params
  | [], [], params => some params
  | .literal expected :: prest, actual :: srest, params =>
    if expected == actual then matchPatternLoop prest srest params else none
  | .param name :: prest, actual :: srest, params =>
    matchPatternLoop prest srest (insertParam params name actual)
  | _, _, _ => none

def matchPattern (pattern : List Segment) (path : List String) : Option Params :=
  matchPatternLoop pattern path []

def containsMethod : List Method → Method → Bool
  | [], _ => false
  | m :: rest, target => if m == target then true else containsMethod rest target

def canonicalOrder : List Method := {lean_method_order}

def canonicalMethods (found : List Method) : List Method :=
  canonicalOrder.filter (fun m => containsMethod found m)

-- Assumption: `specs.length ≤ maxInt` (signed 32-bit `Int` upper bound), so
-- `index` never wraps in Emela's 32-bit `Int` arithmetic; `resolveLoop`
-- therefore models `index` with unbounded `Int` without `wrap`.
def resolveLoop :
    List MatchSpec → Method → List String → Int → List Method → RouteOutcome
  | [], _, _, _, [] => .notFound
  | [], _, _, _, allowed => .methodNotAllowed (canonicalMethods allowed)
  | spec :: rest, method, path, index, allowed =>
    match matchPattern spec.pattern path with
    | none => resolveLoop rest method path (index + {step_none}) allowed
    | some params =>
      if spec.method == method then
        .matched index params
      else
        resolveLoop rest method path (index + {step_other}) (spec.method :: allowed)

def resolve (specs : List MatchSpec) (method : Method) (path : List String) : RouteOutcome :=
  resolveLoop specs method path {resolve_start} []

-- ============================================================================
-- Overflow-safe pagination (src/page.emel)
-- ============================================================================

structure InvalidPage where
  page : Int
  limit : Int
  total : Int
  deriving Repr, DecidableEq

structure PageMeta where
  page : Int
  limit : Int
  total : Int
  totalPages : Int
  fromIdx : Int
  toIdx : Int
  hasPrev : Bool
  hasNext : Bool
  deriving Repr, DecidableEq

def pageBounds (total page limit : Int) : Except InvalidPage PageMeta :=
  if total < {pb_tot_lt} || page < {pb_page_lt} || limit < {pb_lim_lt} then
    .error ⟨page, limit, total⟩
  else
    let totalPages :=
      if total == {pb_zero} then 0 else wrap (wrapDiv (wrap (total - {pb_sub1})) limit + {pb_add1})
    let offsetPages := wrap (page - {pb_off_sub})
    if total == 0 || offsetPages > wrapDiv total limit then
      .ok ⟨page, limit, total, totalPages, total, total, decide (total > 0), false⟩
    else
      let fromIdx := wrap (offsetPages * limit)
      let remaining := wrap (total - fromIdx)
      let width := if limit < remaining then limit else remaining
      let toIdx := wrap (fromIdx + width)
      .ok ⟨page, limit, total, totalPages, fromIdx, toIdx, decide (fromIdx > 0), decide (toIdx < total)⟩

-- ============================================================================
-- Overflow-safe fixed-window rate limiter (src/limit.emel)
-- ============================================================================

structure InvalidLimit where
  window : Int
  maxRequests : Int
  deriving Repr, DecidableEq

structure WindowState where
  windowStart : Int
  count : Int
  deriving Repr, DecidableEq

structure Decision where
  allowed : Bool
  remaining : Int
  retryAfter : Int
  next : WindowState
  deriving Repr, DecidableEq

def checkWindow (state : WindowState) (now windowSize maxRequests : Int) :
    Except InvalidLimit Decision :=
  if windowSize <= {rl_win_le} || maxRequests <= {rl_max_le} then
    .error ⟨windowSize, maxRequests⟩
  else if state.windowStart < 0 || state.count < 0 || now < state.windowStart then
    .ok ⟨true, wrap (maxRequests - {rl_rem1}), 0, ⟨now, {rl_cnt1}⟩⟩
  else
    let elapsed := wrap (now - state.windowStart)
    if elapsed >= windowSize then
      .ok ⟨true, wrap (maxRequests - {rl_rem2}), 0, ⟨now, {rl_cnt2}⟩⟩
    else if state.count < maxRequests then
      let nextCount := wrap (state.count + {rl_inc})
      .ok ⟨true, wrap (maxRequests - nextCount), 0, ⟨state.windowStart, nextCount⟩⟩
    else
      .ok ⟨false, 0, wrap (windowSize - elapsed), state⟩

end WebProof
"""


def compare(dest: Path, expected: str, write: bool) -> None:
    if write:
        dest.parent.mkdir(parents=True, exist_ok=True)
        with open(dest, "w", encoding="utf-8", newline="\n") as fp:
            fp.write(expected)
    else:
        old = _read_exact(dest) if dest.is_file() else ""
        if not dest.is_file() or expected != old:
            print(
                "".join(
                    difflib.unified_diff(
                        old.splitlines(True), expected.splitlines(True), "recorded", "current"
                    )
                ),
                end="",
            )
            raise SystemExit(
                f"{dest.name} changed. Review the models before running verification/bridge.py --write."
            )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh Extracted.lean after review")
    args = parser.parse_args()
    router_src = _read_exact(ROUTER_SOURCE)
    page_src = _read_exact(PAGE_SOURCE)
    limit_src = _read_exact(LIMIT_SOURCE)
    expected = extract(router_src, page_src, limit_src)
    compare(DEST, expected, args.write)


if __name__ == "__main__":
    main()
