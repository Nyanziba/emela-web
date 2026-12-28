import WebProof
import Lean.Data.Json

open WebProof Lean

def sequences {α : Type} (symbols : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => symbols.flatMap fun s => (sequences symbols n).map (s :: ·)

def formatBool : Bool → String
  | true => "true"
  | false => "false"

def formatMethod : Method → String
  | .get => "GET"
  | .head => "HEAD"
  | .post => "POST"
  | .put => "PUT"
  | .patch => "PATCH"
  | .delete => "DELETE"
  | .options => "OPTIONS"

def insertSortedPair (p : String × String) : List (String × String) → List (String × String)
  | [] => [p]
  | q :: rest => if p.1 ≤ q.1 then p :: q :: rest else q :: insertSortedPair p rest

def sortPairs : List (String × String) → List (String × String)
  | [] => []
  | p :: rest => insertSortedPair p (sortPairs rest)

def formatParams (ps : Params) : String :=
  let pairs := (sortPairs ps).map fun (k, v) => [k, v]
  (toJson pairs).compress

def formatOutcome : RouteOutcome → String
  | .matched idx ps => s!"Matched {idx} {formatParams ps}"
  | .methodNotAllowed ms =>
    s!"MethodNotAllowed {String.intercalate "," (ms.map formatMethod)}"
  | .notFound => "NotFound"

def emitNormalize (raw : List String) : IO Unit := do
  let key := s!"normalize_segments {(toJson raw).compress}"
  let value := match normalizeSegments raw with
    | .ok out => (toJson out).compress
    | .error err => s!"UnsafePath {err.segment}"
  IO.println s!"{key}\t{value}"

def emitResolve (table : String) (specs : List MatchSpec) (m : Method) (path : List String) :
    IO Unit := do
  let key := s!"resolve {table} {formatMethod m} {(toJson path).compress}"
  let value := formatOutcome (resolve specs m path)
  IO.println s!"{key}\t{value}"

def emitPage (total page limit : Int) : IO Unit := do
  let key := s!"page_bounds {total} {page} {limit}"
  let value := match pageBounds total page limit with
    | .ok pm =>
      s!"Ok {pm.totalPages} {pm.fromIdx} {pm.toIdx} {formatBool pm.hasPrev} {formatBool pm.hasNext}"
    | .error err => s!"InvalidPage {err.page} {err.limit} {err.total}"
  IO.println s!"{key}\t{value}"

def emitLimit (ws cnt now win maxReq : Int) : IO Unit := do
  let key := s!"check_window {ws} {cnt} {now} {win} {maxReq}"
  let value := match checkWindow ⟨ws, cnt⟩ now win maxReq with
    | .ok d =>
      s!"Ok {formatBool d.allowed} {d.remaining} {d.retryAfter} {d.next.windowStart} {d.next.count}"
    | .error err => s!"InvalidLimit {err.window} {err.maxRequests}"
  IO.println s!"{key}\t{value}"

def allMethods : List Method :=
  [.get, .head, .post, .put, .patch, .delete, .options]

def basicSpecs : List MatchSpec :=
  [ ⟨.post, [.literal "tasks"]⟩
  , ⟨.get, [.literal "tasks"]⟩
  , ⟨.post, [.literal "tasks"]⟩
  , ⟨.delete, [.literal "tasks", .param "id"]⟩
  , ⟨.get, [.literal "tasks", .param "id"]⟩
  , ⟨.get, [.literal "tasks", .literal "special"]⟩
  , ⟨.put, [.literal "tasks", .param "id", .literal "items", .param "item"]⟩
  , ⟨.patch, [.literal "tasks", .param "id", .literal "items", .param "item"]⟩
  , ⟨.options, [.literal "tasks", .param "id", .literal "items", .param "item"]⟩
  , ⟨.head, [.literal "health"]⟩
  , ⟨.get, [.literal "dup", .param "x", .param "x"]⟩
  , ⟨.get, [.literal "rev", .param "z", .param "a"]⟩
  , ⟨.get, [.literal "dup3", .param "x", .param "y", .param "x"]⟩
  , ⟨.get, [.literal "日本語", .param "lang"]⟩
  ]

def all7Specs : List MatchSpec :=
  [ ⟨.options, [.literal "res", .param "k"]⟩
  , ⟨.delete, [.literal "res", .param "k"]⟩
  , ⟨.patch, [.literal "res", .param "k"]⟩
  , ⟨.put, [.literal "res", .param "k"]⟩
  , ⟨.post, [.literal "res", .param "k"]⟩
  , ⟨.head, [.literal "res", .param "k"]⟩
  , ⟨.get, [.literal "res", .param "k"]⟩
  , ⟨.delete, [.literal "res", .param "k"]⟩
  , ⟨.post, [.literal "res", .param "k"]⟩
  ]

def noPatchSpecs : List MatchSpec :=
  [ ⟨.options, [.literal "res", .param "k"]⟩
  , ⟨.delete, [.literal "res", .param "k"]⟩
  , ⟨.put, [.literal "res", .param "k"]⟩
  , ⟨.post, [.literal "res", .param "k"]⟩
  , ⟨.head, [.literal "res", .param "k"]⟩
  , ⟨.get, [.literal "res", .param "k"]⟩
  , ⟨.get, [.literal "res", .param "k"]⟩
  ]

def noGetOptSpecs : List MatchSpec :=
  [ ⟨.delete, [.literal "res", .param "k"]⟩
  , ⟨.patch, [.literal "res", .param "k"]⟩
  , ⟨.put, [.literal "res", .param "k"]⟩
  , ⟨.post, [.literal "res", .param "k"]⟩
  , ⟨.head, [.literal "res", .param "k"]⟩
  , ⟨.put, [.literal "res", .param "k"]⟩
  ]

def subsetSpecs : List MatchSpec :=
  [ ⟨.delete, [.literal "only_del_get"]⟩
  , ⟨.get, [.literal "only_del_get"]⟩
  , ⟨.delete, [.literal "only_del_get"]⟩
  , ⟨.options, [.literal "only_opt_head"]⟩
  , ⟨.head, [.literal "only_opt_head"]⟩
  , ⟨.patch, [.literal "only_patch"]⟩
  , ⟨.post, []⟩
  , ⟨.get, []⟩
  ]

def mountedSpecs : List MatchSpec :=
  basicSpecs.map fun s =>
    { s with pattern := [.literal "api", .literal "v1"] ++ s.pattern }

def normalizeCases : IO Unit := do
  for n in List.range 4 do
    for raw in sequences ["", ".", "..", "a"] n do
      emitNormalize raw
  let extra : List (List String) :=
    [ ["", "api", "", "v1", "tasks", ""]
    , ["...", "..a", "a..", ".hidden", "a.b"]
    , ["api", ".", "tasks"]
    , ["api", "..", "tasks"]
    , ["a", "b", "c", "d", "e"]
    , ["", "a", "", "b", "", "c", ""]
    , ["x", ".", "y", ".."]
    , [".a", "b.", "c.d", "..x"]
    , ["0", "1", "2"]
    , ["foo", "", "", "bar"]
    , ["", "", "", ""]
    , ["a", "a", "a", "a"]
    , ["a", "a", "a", "."]
    , ["a", "a", "a", ".."]
    , ["users", "42", "profile"]
    , [" "]
    , ["...."]
    , ["../secret"]
    , ["..\\secret"]
    , ["a/b"]
    , ["a\\b"]
    , ["日本語", "café"]
    , ["ok", ".", ".."]
    , ["ok", "..", "."]
    , ["a/b", ".."]
    , ["a\\b", "."]
    ]
  for raw in extra do
    emitNormalize raw

def resolveCases : IO Unit := do
  let runTable (name : String) (specs : List MatchSpec) (paths : List (List String)) : IO Unit := do
    for path in paths do
      for m in allMethods do
        emitResolve name specs m path
  runTable "empty" [] [[], ["tasks"]]
  runTable "basic" basicSpecs
    [ [], ["tasks"], ["tasks", "42"], ["tasks", "special"],
      ["tasks", "7", "items", "abc"], ["health"], ["dup", "first", "second"], ["unknown"],
      ["healthx"], ["HEALTH"], [" tasks"], ["tasks "], ["tasks", "7", "wrong", "abc"],
      ["日本語", "café"], ["rev", "first", "second"], ["dup3", "1", "2", "3"] ]
  runTable "all7" all7Specs [["res", "1"], ["res"]]
  runTable "no_patch" noPatchSpecs [["res", "1"]]
  runTable "no_get_opt" noGetOptSpecs [["res", "1"]]
  runTable "subsets" subsetSpecs
    [ [], ["only_del_get"], ["only_opt_head"], ["only_patch"], ["other"] ]
  runTable "mounted" mountedSpecs
    [ ["api", "v1", "tasks"], ["api", "v1", "tasks", "42"], ["api", "v1", "tasks", "special"],
      ["api", "v1", "tasks", "7", "items", "abc"], ["api", "v1", "health"],
      ["api", "v1", "dup", "p1", "p2"], ["tasks"] ]

def pageCases : IO Unit := do
  let totals : List Int := [minInt, -1, 0, 1, 5, 10, 25, maxInt - 1, maxInt]
  let pages : List Int := [-1, 0, 1, 2, 3, maxInt]
  let limits : List Int := [-1, 0, 1, 5, 10, maxInt]
  for t in totals do
    for p in pages do
      for l in limits do
        emitPage t p l
  let extra : List (Int × Int × Int) :=
    [ (maxInt, 1073741824, 2)
    , (maxInt, 1073741825, 2)
    , (maxInt, maxInt, 2)
    , (10, minInt, 1)
    , (10, 1, minInt)
    ]
  for (t, p, l) in extra do
    emitPage t p l

def limitCases : IO Unit := do
  let states : List (Int × Int) :=
    [ (minInt, 0), (-1, 0), (0, -1), (0, 0), (0, 1), (0, 2), (100, 1), (100, 2), (maxInt - 7, 2) ]
  let nows : List Int := [-1, 0, 99, 109, 110, maxInt]
  let configs : List (Int × Int) := [(0, 2), (10, 0), (10, 1), (10, 2), (60, maxInt)]
  for (ws, cnt) in states do
    for now in nows do
      for (win, maxReq) in configs do
        emitLimit ws cnt now win maxReq
  let extra : List (Int × Int × Int × Int × Int) :=
    [ (0, 0, maxInt, maxInt, 1)
    , (1, 0, maxInt, maxInt, 1)
    , (1, 1, maxInt, maxInt, 1)
    , (0, maxInt - 1, 0, 10, maxInt)
    , (0, maxInt, 0, 10, maxInt)
    , (maxInt, 0, maxInt, 1, 1)
    , (maxInt, 1, maxInt, 1, 1)
    , (maxInt, 1, maxInt - 1, 1, 1)
    , (0, 0, 0, minInt, 2)
    , (0, 0, 0, 10, minInt)
    ]
  for (ws, cnt, now, win, maxReq) in extra do
    emitLimit ws cnt now win maxReq

def main : IO Unit := do
  normalizeCases
  resolveCases
  pageCases
  limitCases
