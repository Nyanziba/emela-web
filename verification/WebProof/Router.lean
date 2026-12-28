import WebProof.Extracted

namespace WebProof

private theorem lookupParam_insert_self (params : Params) (name value : String) :
    lookupParam (insertParam params name value) name = some value := by
  simp [insertParam, lookupParam]

private theorem lookupParam_filter_ne (params : Params) (k name : String) (hne : name ≠ k) :
    lookupParam (params.filter (fun p => p.1 != k)) name = lookupParam params name := by
  induction params with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    unfold List.filter
    by_cases hk : k' = k
    · subst hk
      have hne' : (k' == name) = false := beq_false_of_ne (Ne.symm hne)
      simp [lookupParam, hne', ih]
    · have hbf : (k' != k) = true := by simp [bne, beq_false_of_ne hk]
      simp only [hbf]
      unfold lookupParam
      by_cases hkn : k' = name
      · subst hkn; simp
      · have hbf2 : (k' == name) = false := beq_false_of_ne hkn
        simp [hbf2, ih]

private theorem lookupParam_insert_ne (params : Params) (k name value : String)
    (hne : name ≠ k) :
    lookupParam (insertParam params k value) name = lookupParam params name := by
  have hbf : (k == name) = false := beq_false_of_ne (Ne.symm hne)
  calc lookupParam (insertParam params k value) name
      = lookupParam (params.filter (fun p => p.1 != k)) name := by
          simp [insertParam, lookupParam, hbf]
    _ = lookupParam params name := lookupParam_filter_ne params k name hne

private theorem matchPatternLoop_length (pat : List Segment) (path : List String)
    (acc out : Params) (h : matchPatternLoop pat path acc = some out) :
    pat.length = path.length := by
  induction pat generalizing path acc with
  | nil =>
    cases path with
    | nil => rfl
    | cons _ _ => simp [matchPatternLoop] at h
  | cons seg prest ih =>
    cases path with
    | nil => simp [matchPatternLoop] at h
    | cons actual srest =>
      cases seg with
      | literal expected =>
        unfold matchPatternLoop at h
        split at h
        · simp [ih srest acc h]
        · cases h
      | param name =>
        unfold matchPatternLoop at h
        simp [ih srest (insertParam acc name actual) h]

/-- Pattern matching succeeds only when pattern and path have identical segment counts. -/
theorem match_pattern_length (pat : List Segment) (path : List String) (params : Params)
    (h : matchPattern pat path = some params) :
    pat.length = path.length :=
  matchPatternLoop_length pat path [] params h

private theorem matchPatternLoop_literal_sound (pat : List Segment) (path : List String)
    (acc out : Params) (h : matchPatternLoop pat path acc = some out) :
    ∀ (i : Nat) (h1 : i < pat.length) (h2 : i < path.length) (expected : String),
      pat[i] = .literal expected → path[i] = expected := by
  induction pat generalizing path acc with
  | nil =>
    intro i h1; simp at h1
  | cons seg prest ih =>
    cases path with
    | nil => simp [matchPatternLoop] at h
    | cons actual srest =>
      intro i h1 h2 expected hlit
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hlit ⊢
        subst hlit
        unfold matchPatternLoop at h
        split at h
        · rename_i heq
          exact (beq_iff_eq.mp heq).symm
        · cases h
      | succ k =>
        simp only [List.getElem_cons_succ] at hlit ⊢
        cases seg with
        | literal exp0 =>
          unfold matchPatternLoop at h
          split at h
          · exact ih srest acc h k (by simp at h1; omega) (by simp at h2; omega) expected hlit
          · cases h
        | param nm0 =>
          unfold matchPatternLoop at h
          exact ih srest (insertParam acc nm0 actual) h k (by simp at h1; omega) (by simp at h2; omega) expected hlit

/-- Every literal segment in a matched pattern equals the corresponding path segment. -/
theorem match_pattern_literal_sound (pat : List Segment) (path : List String) (params : Params)
    (h : matchPattern pat path = some params) :
    ∀ (i : Nat) (h1 : i < pat.length) (h2 : i < path.length) (expected : String),
      pat[i] = .literal expected → path[i] = expected :=
  matchPatternLoop_literal_sound pat path [] params h

private theorem matchPatternLoop_isSome_of_spec (pat : List Segment) (path : List String)
    (acc : Params)
    (hlen : pat.length = path.length)
    (hlit : ∀ (i : Nat) (h1 : i < pat.length) (h2 : i < path.length) (expected : String),
      pat[i] = .literal expected → path[i] = expected) :
    (matchPatternLoop pat path acc).isSome = true := by
  induction pat generalizing path acc with
  | nil =>
    cases path with
    | nil => simp [matchPatternLoop]
    | cons _ _ => simp at hlen
  | cons seg prest ih =>
    cases path with
    | nil => simp at hlen
    | cons actual srest =>
      have hlen' : prest.length = srest.length := by simp at hlen; omega
      have hlit' : ∀ (i : Nat) (h1 : i < prest.length) (h2 : i < srest.length) (expected : String),
          prest[i] = .literal expected → srest[i] = expected := by
        intro i h1 h2 expected hli
        have h := hlit (i + 1) (by simp; omega) (by simp; omega) expected
        simpa using h hli
      cases seg with
      | literal expected =>
        have heq : actual = expected := by
          have h := hlit 0 (by simp) (by simp) expected
          simpa using h rfl
        subst heq
        simp [matchPatternLoop, ih srest acc hlen' hlit']
      | param name =>
        simp [matchPatternLoop, ih srest (insertParam acc name actual) hlen' hlit']

/-- Exact soundness and completeness characterization of `matchPattern`. -/
theorem match_pattern_isSome_iff (pat : List Segment) (path : List String) :
    (matchPattern pat path).isSome = true ↔
      pat.length = path.length ∧
      ∀ (i : Nat) (h1 : i < pat.length) (h2 : i < path.length) (expected : String),
        pat[i] = .literal expected → path[i] = expected := by
  constructor
  · intro h
    cases hm : matchPattern pat path with
    | none => rw [hm] at h; cases h
    | some params =>
      exact ⟨match_pattern_length pat path params hm, match_pattern_literal_sound pat path params hm⟩
  · rintro ⟨hlen, hlit⟩
    exact matchPatternLoop_isSome_of_spec pat path [] hlen hlit

private theorem matchPatternLoop_preserves_unshadowed (pat : List Segment) (path : List String)
    (acc out : Params) (name : String)
    (h : matchPatternLoop pat path acc = some out)
    (hno : ∀ j (hj : j < pat.length), pat[j] ≠ .param name) :
    lookupParam out name = lookupParam acc name := by
  induction pat generalizing path acc with
  | nil =>
    cases path with
    | nil =>
      simp [matchPatternLoop] at h
      subst h; rfl
    | cons _ _ => simp [matchPatternLoop] at h
  | cons seg prest ih =>
    cases path with
    | nil => simp [matchPatternLoop] at h
    | cons actual srest =>
      have hrest : ∀ j (hj : j < prest.length), prest[j] ≠ .param name := by
        intro j hj
        exact hno (j + 1) (by simp; omega)
      cases seg with
      | literal exp0 =>
        unfold matchPatternLoop at h
        split at h
        · exact ih srest acc h hrest
        · cases h
      | param nm0 =>
        have hne : name ≠ nm0 := by
          intro heq
          subst heq
          exact hno 0 (by simp) rfl
        unfold matchPatternLoop at h
        rw [ih srest (insertParam acc nm0 actual) h hrest]
        exact lookupParam_insert_ne acc nm0 name actual hne

private theorem matchPatternLoop_param_captured (pat : List Segment) (path : List String)
    (acc out : Params) (h : matchPatternLoop pat path acc = some out) :
    ∀ (i : Nat) (h1 : i < pat.length) (h2 : i < path.length) (name : String),
      pat[i] = .param name →
      (∀ j (hj : j < pat.length), i < j → pat[j] ≠ .param name) →
      lookupParam out name = some path[i] := by
  induction pat generalizing path acc with
  | nil =>
    intro i h1; simp at h1
  | cons seg prest ih =>
    cases path with
    | nil => simp [matchPatternLoop] at h
    | cons actual srest =>
      intro i h1 h2 name hpar hlast
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hpar ⊢
        subst hpar
        unfold matchPatternLoop at h
        have hno : ∀ j (hj : j < prest.length), prest[j] ≠ .param name := by
          intro j hj
          exact hlast (j + 1) (by simp; omega) (by omega)
        rw [matchPatternLoop_preserves_unshadowed prest srest (insertParam acc name actual) out name h hno]
        exact lookupParam_insert_self acc name actual
      | succ k =>
        simp only [List.getElem_cons_succ] at hpar ⊢
        have hlast' : ∀ j (hj : j < prest.length), k < j → prest[j] ≠ .param name := by
          intro j hj hkj
          exact hlast (j + 1) (by simp; omega) (by omega)
        cases seg with
        | literal exp0 =>
          unfold matchPatternLoop at h
          split at h
          · exact ih srest acc h k (by simp at h1; omega) (by simp at h2; omega) name hpar hlast'
          · cases h
        | param nm0 =>
          unfold matchPatternLoop at h
          exact ih srest (insertParam acc nm0 actual) h k (by simp at h1; omega) (by simp at h2; omega) name hpar hlast'

/-- A parameter segment captures the corresponding path segment (last occurrence wins). -/
theorem match_pattern_param_captured (pat : List Segment) (path : List String) (params : Params)
    (h : matchPattern pat path = some params) :
    ∀ (i : Nat) (h1 : i < pat.length) (h2 : i < path.length) (name : String),
      pat[i] = .param name →
      (∀ j (hj : j < pat.length), i < j → pat[j] ≠ .param name) →
      lookupParam params name = some path[i] :=
  matchPatternLoop_param_captured pat path [] params h

private theorem matchPatternLoop_param_keys (pat : List Segment) (path : List String)
    (acc out : Params) (h : matchPatternLoop pat path acc = some out) :
    ∀ name v, lookupParam out name = some v →
      Segment.param name ∈ pat ∨ ∃ v0, lookupParam acc name = some v0 := by
  induction pat generalizing path acc with
  | nil =>
    cases path with
    | nil =>
      simp [matchPatternLoop] at h
      subst h
      intro name v hv
      exact Or.inr ⟨v, hv⟩
    | cons _ _ => simp [matchPatternLoop] at h
  | cons seg prest ih =>
    cases path with
    | nil => simp [matchPatternLoop] at h
    | cons actual srest =>
      cases seg with
      | literal exp0 =>
        unfold matchPatternLoop at h
        split at h
        · intro name v hv
          rcases ih srest acc h name v hv with hmem | hacc
          · exact Or.inl (List.mem_cons_of_mem _ hmem)
          · exact Or.inr hacc
        · cases h
      | param nm0 =>
        unfold matchPatternLoop at h
        intro name v hv
        rcases ih srest (insertParam acc nm0 actual) h name v hv with hmem | ⟨v0, hv0⟩
        · exact Or.inl (List.mem_cons_of_mem _ hmem)
        · by_cases hnm : name = nm0
          · subst hnm
            exact Or.inl (List.mem_cons_self ..)
          · rw [lookupParam_insert_ne acc nm0 name actual hnm] at hv0
            exact Or.inr ⟨v0, hv0⟩

/-- Every key present in the captured parameter map comes from a `.param` segment in `pat`. -/
theorem match_pattern_param_keys (pat : List Segment) (path : List String) (params : Params)
    (h : matchPattern pat path = some params) :
    ∀ name v, lookupParam params name = some v → Segment.param name ∈ pat := by
  intro name v hv
  rcases matchPatternLoop_param_keys pat path [] params h name v hv with hmem | ⟨v0, hv0⟩
  · exact hmem
  · simp [lookupParam] at hv0

private theorem matchPatternLoop_mount_prefix (pfx : List String) (pat : List Segment)
    (path : List String) (acc : Params) :
    matchPatternLoop (pfx.map Segment.literal ++ pat) (pfx ++ path) acc =
      matchPatternLoop pat path acc := by
  induction pfx with
  | nil => rfl
  | cons seg rest ih =>
    simp [matchPatternLoop, ih]

/-- Mounting routes under a literal prefix preserves pattern matching identically. -/
theorem match_pattern_mount_prefix (pfx : List String) (pat : List Segment) (path : List String) :
    matchPattern (pfx.map Segment.literal ++ pat) (pfx ++ path) = matchPattern pat path :=
  matchPatternLoop_mount_prefix pfx pat path []

private theorem containsMethod_iff (ms : List Method) (target : Method) :
    containsMethod ms target = true ↔ target ∈ ms := by
  induction ms with
  | nil => simp [containsMethod]
  | cons m rest ih =>
    unfold containsMethod
    by_cases h : m = target
    · subst h; simp
    · have hbf : (m == target) = false := beq_false_of_ne h
      simp [hbf, ih, Ne.symm h]

private theorem canonicalOrder_mem (m : Method) : m ∈ canonicalOrder := by
  cases m <;> decide

private theorem canonicalOrder_nodup : canonicalOrder.Nodup := by
  decide

private theorem mem_canonicalMethods (found : List Method) (m : Method) :
    m ∈ canonicalMethods found ↔ m ∈ found := by
  unfold canonicalMethods
  rw [List.mem_filter]
  simp [canonicalOrder_mem, containsMethod_iff]

private theorem canonicalMethods_nodup (found : List Method) :
    (canonicalMethods found).Nodup :=
  canonicalOrder_nodup.filter _

private theorem canonicalMethods_nonempty (found : List Method) (hne : found ≠ []) :
    canonicalMethods found ≠ [] := by
  cases found with
  | nil => exact False.elim (hne rfl)
  | cons m rest =>
    intro hemp
    have hmem : m ∈ canonicalMethods (m :: rest) :=
      (mem_canonicalMethods (m :: rest) m).mpr (List.mem_cons_self ..)
    rw [hemp] at hmem
    cases hmem

private theorem canonicalMethods_idem_filter (found : List Method) :
    canonicalMethods found = canonicalOrder.filter (fun x => decide (x ∈ canonicalMethods found)) := by
  unfold canonicalMethods
  apply List.filter_congr
  intro x hx
  simp only [List.mem_filter, hx, true_and]
  cases hc : containsMethod found x <;> simp

private theorem resolveLoop_matched_spec (specs : List MatchSpec) (m : Method) (path : List String)
    (base : Nat) (allowed : List Method) (idx : Int) (params : Params)
    (h : resolveLoop specs m path (base : Int) allowed = .matched idx params) :
    ∃ (k : Nat) (hk : k < specs.length),
      idx = ((base + k : Nat) : Int) ∧
      specs[k].method = m ∧
      matchPattern specs[k].pattern path = some params ∧
      ∀ (j : Nat), j < k → ∀ (hj' : j < specs.length),
        specs[j].method = m → matchPattern specs[j].pattern path = none := by
  induction specs generalizing base allowed with
  | nil =>
    cases allowed <;> simp [resolveLoop] at h
  | cons spec rest ih =>
    unfold resolveLoop at h
    cases hm : matchPattern spec.pattern path with
    | none =>
      rw [hm] at h
      have hsucc : ((base : Int) + 1 : Int) = ((base + 1 : Nat) : Int) := by omega
      rw [hsucc] at h
      obtain ⟨k, hk, hidx, hmeth, hpat, hprev⟩ := ih (base + 1) allowed h
      refine ⟨k + 1, by simp; omega, by omega, hmeth, hpat, ?_⟩
      intro j hj hj' hjm
      cases j with
      | zero => simpa using hm
      | succ j' => exact hprev j' (by omega) (by simp at hj'; omega) hjm
    | some p =>
      rw [hm] at h
      by_cases hmeq : spec.method = m
      · have hbt : (spec.method == m) = true := beq_iff_eq.mpr hmeq
        simp only [hbt, ↓reduceIte] at h
        injection h with hidx hp
        subst hp
        refine ⟨0, by simp, by omega, hmeq, hm, ?_⟩
        intro j hj; omega
      · have hbf : (spec.method == m) = false := beq_false_of_ne hmeq
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
        have hsucc : ((base : Int) + 1 : Int) = ((base + 1 : Nat) : Int) := by omega
        rw [hsucc] at h
        obtain ⟨k, hk, hidx, hmeth, hpat, hprev⟩ := ih (base + 1) (spec.method :: allowed) h
        refine ⟨k + 1, by simp; omega, by omega, hmeth, hpat, ?_⟩
        intro j hj hj' hjm
        cases j with
        | zero => exact False.elim (hmeq hjm)
        | succ j' => exact hprev j' (by omega) (by simp at hj'; omega) hjm

/-- A `Matched` outcome points to an in-bounds spec with matching method and captured params.
    Note: `resolve` models Emela's 32-bit `index` without `wrap` under the assumption
    `specs.length ≤ maxInt`. -/
theorem resolve_matched_spec (specs : List MatchSpec) (m : Method) (path : List String)
    (idx : Int) (params : Params)
    (h : resolve specs m path = .matched idx params) :
    ∃ (hbound : idx.toNat < specs.length),
      (idx.toNat : Int) = idx ∧
      specs[idx.toNat].method = m ∧
      matchPattern specs[idx.toNat].pattern path = some params := by
  obtain ⟨k, hk, hidx, hmeth, hpat, _⟩ := resolveLoop_matched_spec specs m path 0 [] idx params h
  have htonat : idx.toNat = k := by omega
  have hbound : idx.toNat < specs.length := by omega
  refine ⟨hbound, by omega, ?_, ?_⟩
  · simpa [htonat] using hmeth
  · simpa [htonat] using hpat

/-- First-match precedence: no earlier spec with the same method matches the path. -/
theorem resolve_first_match (specs : List MatchSpec) (m : Method) (path : List String)
    (idx : Int) (params : Params)
    (h : resolve specs m path = .matched idx params) :
    ∀ (j : Nat), j < idx.toNat → ∀ (hj' : j < specs.length),
      specs[j].method = m → matchPattern specs[j].pattern path = none := by
  obtain ⟨k, _, hidx, _, _, hprev⟩ := resolveLoop_matched_spec specs m path 0 [] idx params h
  intro j hj hj' hjm
  exact hprev j (by omega) hj' hjm

private theorem resolveLoop_notFound_iff (specs : List MatchSpec) (m : Method) (path : List String)
    (index : Int) (allowed : List Method) :
    resolveLoop specs m path index allowed = .notFound ↔
      allowed = [] ∧ ∀ s ∈ specs, matchPattern s.pattern path = none := by
  induction specs generalizing index allowed with
  | nil =>
    cases allowed with
    | nil => simp [resolveLoop]
    | cons a as => simp [resolveLoop]
  | cons spec rest ih =>
    unfold resolveLoop
    cases hm : matchPattern spec.pattern path with
    | none =>
      rw [ih]
      constructor
      · rintro ⟨ha, hr⟩
        refine ⟨ha, ?_⟩
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact hm
        · exact hr s hs'
      · rintro ⟨ha, hall⟩
        exact ⟨ha, fun s hs => hall s (List.mem_cons_of_mem _ hs)⟩
    | some p =>
      by_cases hmeq : spec.method = m
      · have hbt : (spec.method == m) = true := beq_iff_eq.mpr hmeq
        simp only [hbt, ↓reduceIte, reduceCtorEq, false_iff]
        rintro ⟨_, hall⟩
        have hcontra := hall spec (List.mem_cons_self ..)
        rw [hm] at hcontra
        cases hcontra
      · have hbf : (spec.method == m) = false := beq_false_of_ne hmeq
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        simp only [List.cons_ne_nil, false_and, false_iff]
        rintro ⟨_, hall⟩
        have hcontra := hall spec (List.mem_cons_self ..)
        rw [hm] at hcontra
        cases hcontra

/-- `resolve` returns `NotFound` iff no route pattern matches the path. -/
theorem resolve_not_found_iff (specs : List MatchSpec) (m : Method) (path : List String) :
    resolve specs m path = .notFound ↔ ∀ s ∈ specs, matchPattern s.pattern path = none := by
  unfold resolve
  simpa using resolveLoop_notFound_iff specs m path 0 []

private theorem resolveLoop_methodNotAllowed_spec (specs : List MatchSpec) (m : Method)
    (path : List String) (index : Int) (allowed : List Method) :
    (∀ s ∈ specs, s.method = m → matchPattern s.pattern path = none) →
    (allowed ≠ [] ∨ ∃ s ∈ specs, s.method ≠ m ∧ (matchPattern s.pattern path).isSome) →
    ∃ out,
      resolveLoop specs m path index allowed = .methodNotAllowed out ∧
      out ≠ [] ∧
      out.Nodup ∧
      (∀ x, x ∈ out ↔
        x ∈ allowed ∨ ∃ s ∈ specs, s.method = x ∧ s.method ≠ m ∧ (matchPattern s.pattern path).isSome) ∧
      out = canonicalOrder.filter (fun x => decide (x ∈ out)) := by
  induction specs generalizing index allowed with
  | nil =>
    intro _ hex
    have hne : allowed ≠ [] := by
      rcases hex with hne | ⟨s, hs, _⟩
      · exact hne
      · cases hs
    cases hall : allowed with
    | nil => exact False.elim (hne hall)
    | cons a as =>
      refine ⟨canonicalMethods (a :: as), by simp [resolveLoop],
        canonicalMethods_nonempty _ (by simp),
        canonicalMethods_nodup _, ?_,
        canonicalMethods_idem_filter _⟩
      intro x
      simp [mem_canonicalMethods]
  | cons spec rest ih =>
    intro hno hex
    have hno' : ∀ s ∈ rest, s.method = m → matchPattern s.pattern path = none :=
      fun s hs => hno s (List.mem_cons_of_mem _ hs)
    unfold resolveLoop
    cases hm : matchPattern spec.pattern path with
    | none =>
      have hex' : allowed ≠ [] ∨ ∃ s ∈ rest, s.method ≠ m ∧ (matchPattern s.pattern path).isSome := by
        rcases hex with hne | ⟨s, hs, hsm, hpat⟩
        · exact Or.inl hne
        · rcases List.mem_cons.mp hs with rfl | hs'
          · rw [hm] at hpat; cases hpat
          · exact Or.inr ⟨s, hs', hsm, hpat⟩
      obtain ⟨out, hres, hne, hnd, hmem, hord⟩ := ih (index + 1) allowed hno' hex'
      refine ⟨out, hres, hne, hnd, ?_, hord⟩
      intro x
      rw [hmem x]
      constructor
      · rintro (hx | ⟨s, hs, h1, h2, h3⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, h1, h2, h3⟩
      · rintro (hx | ⟨s, hs, h1, h2, h3⟩)
        · exact Or.inl hx
        · rcases List.mem_cons.mp hs with rfl | hs'
          · rw [hm] at h3; cases h3
          · exact Or.inr ⟨s, hs', h1, h2, h3⟩
    | some p =>
      have hne_m : spec.method ≠ m := by
        intro heq
        have hcontra := hno spec (List.mem_cons_self ..) heq
        rw [hm] at hcontra
        cases hcontra
      have hbf : (spec.method == m) = false := beq_false_of_ne hne_m
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨out, hres, hne, hnd, hmem, hord⟩ :=
        ih (index + 1) (spec.method :: allowed) hno' (Or.inl (by simp))
      refine ⟨out, hres, hne, hnd, ?_, hord⟩
      intro x
      rw [hmem x]
      constructor
      · rintro (hx | ⟨s, hs, h1, h2, h3⟩)
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact Or.inr ⟨spec, List.mem_cons_self .., rfl, hne_m, by simp [hm]⟩
          · exact Or.inl hx'
        · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, h1, h2, h3⟩
      · rintro (hx | ⟨s, hs, h1, h2, h3⟩)
        · exact Or.inl (List.mem_cons_of_mem _ hx)
        · rcases List.mem_cons.mp hs with rfl | hs'
          · subst h1; exact Or.inl (List.mem_cons_self ..)
          · exact Or.inr ⟨s, hs', h1, h2, h3⟩

private theorem resolveLoop_methodNotAllowed_implies (specs : List MatchSpec) (m : Method)
    (path : List String) (index : Int) (allowed out : List Method)
    (h : resolveLoop specs m path index allowed = .methodNotAllowed out) :
    (∀ s ∈ specs, s.method = m → matchPattern s.pattern path = none) ∧
    (allowed ≠ [] ∨ ∃ s ∈ specs, s.method ≠ m ∧ (matchPattern s.pattern path).isSome) := by
  induction specs generalizing index allowed with
  | nil =>
    cases allowed with
    | nil => simp [resolveLoop] at h
    | cons a as =>
      exact ⟨fun _ hs => False.elim (by cases hs), Or.inl (by simp)⟩
  | cons spec rest ih =>
    unfold resolveLoop at h
    cases hm : matchPattern spec.pattern path with
    | none =>
      rw [hm] at h
      obtain ⟨hno, hex⟩ := ih (index + 1) allowed h
      refine ⟨?_, ?_⟩
      · intro s hs hsm
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact hm
        · exact hno s hs' hsm
      · rcases hex with hne | ⟨s, hs, h1, h2⟩
        · exact Or.inl hne
        · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, h1, h2⟩
    | some p =>
      rw [hm] at h
      by_cases hmeq : spec.method = m
      · have hbt : (spec.method == m) = true := beq_iff_eq.mpr hmeq
        simp [hbt] at h
      · have hbf : (spec.method == m) = false := beq_false_of_ne hmeq
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hno, _⟩ := ih (index + 1) (spec.method :: allowed) h
        refine ⟨?_, Or.inr ⟨spec, List.mem_cons_self .., hmeq, by simp [hm]⟩⟩
        intro s hs hsm
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact False.elim (hmeq hsm)
        · exact hno s hs' hsm

/-- `resolve` returns `MethodNotAllowed` iff no spec matches both method and path,
    yet at least one spec matches the path with another method. -/
theorem resolve_method_not_allowed_iff (specs : List MatchSpec) (m : Method) (path : List String) :
    (∃ allowed, resolve specs m path = .methodNotAllowed allowed) ↔
      (∀ s ∈ specs, s.method = m → matchPattern s.pattern path = none) ∧
      (∃ s ∈ specs, s.method ≠ m ∧ (matchPattern s.pattern path).isSome) := by
  unfold resolve
  constructor
  · rintro ⟨out, hout⟩
    obtain ⟨hno, hex⟩ := resolveLoop_methodNotAllowed_implies specs m path 0 [] out hout
    rcases hex with hne | hfound
    · exact False.elim (hne rfl)
    · exact ⟨hno, hfound⟩
  · rintro ⟨hno, hfound⟩
    obtain ⟨out, hout, _⟩ := resolveLoop_methodNotAllowed_spec specs m path 0 [] hno (Or.inr hfound)
    exact ⟨out, hout⟩

/-- `MethodNotAllowed` returns a non-empty, deduplicated, canonically ordered method list
    containing exactly the methods matching the path. -/
theorem resolve_method_not_allowed_canonical (specs : List MatchSpec) (m : Method)
    (path : List String) (allowed : List Method)
    (h : resolve specs m path = .methodNotAllowed allowed) :
    allowed ≠ [] ∧
    allowed.Nodup ∧
    (∀ x, x ∈ allowed ↔ ∃ s ∈ specs, s.method = x ∧ s.method ≠ m ∧ (matchPattern s.pattern path).isSome) ∧
    allowed = canonicalOrder.filter (fun x => decide (x ∈ allowed)) := by
  have ⟨hno, hfound⟩ := (resolve_method_not_allowed_iff specs m path).mp ⟨allowed, h⟩
  obtain ⟨out, hout, hne, hnd, hmem, hord⟩ :=
    resolveLoop_methodNotAllowed_spec specs m path 0 [] hno (Or.inr hfound)
  unfold resolve at h
  rw [h] at hout
  injection hout with heq
  subst heq
  refine ⟨hne, hnd, ?_, hord⟩
  intro x
  simpa using hmem x

private theorem resolveLoop_mount_prefix (pfx : List String) (specs : List MatchSpec)
    (m : Method) (path : List String) (index : Int) (allowed : List Method) :
    resolveLoop
      (specs.map fun s => { s with pattern := pfx.map Segment.literal ++ s.pattern })
      m (pfx ++ path) index allowed =
    resolveLoop specs m path index allowed := by
  induction specs generalizing index allowed with
  | nil => cases allowed <;> rfl
  | cons spec rest ih =>
    simp only [List.map_cons, resolveLoop, match_pattern_mount_prefix]
    cases matchPattern spec.pattern path with
    | none => exact ih (index + 1) allowed
    | some params =>
      by_cases hmeq : spec.method = m
      · have hbt : (spec.method == m) = true := beq_iff_eq.mpr hmeq
        simp [hbt]
      · have hbf : (spec.method == m) = false := beq_false_of_ne hmeq
        simp [hbf, ih (index + 1) (spec.method :: allowed)]

/-- `resolve` returns `Matched` iff some spec matches both `m` and `path`.
    Assumes `specs.length ≤ maxInt` so `resolve`'s route index matches Emela's 32-bit `Int`. -/
theorem resolve_matched_iff (specs : List MatchSpec) (m : Method) (path : List String) :
    (∃ idx params, resolve specs m path = .matched idx params) ↔
      ∃ s ∈ specs, s.method = m ∧ (matchPattern s.pattern path).isSome = true := by
  constructor
  · rintro ⟨idx, params, h⟩
    obtain ⟨hbound, _, hmeth, hpat⟩ := resolve_matched_spec specs m path idx params h
    exact ⟨specs[idx.toNat], List.getElem_mem hbound, hmeth, by simp [hpat]⟩
  · rintro ⟨s, hs, hmeth, hpat⟩
    cases hres : resolve specs m path with
    | matched idx params => exact ⟨idx, params, rfl⟩
    | methodNotAllowed allowed =>
      have ⟨hno, _⟩ := (resolve_method_not_allowed_iff specs m path).mp ⟨allowed, hres⟩
      have hnone := hno s hs hmeth
      rw [hnone] at hpat
      cases hpat
    | notFound =>
      have hno := (resolve_not_found_iff specs m path).mp hres
      have hnone := hno s hs
      rw [hnone] at hpat
      cases hpat

/-- Mounting all route specs under a literal prefix preserves full `resolve` outcomes. -/
theorem resolve_mount_prefix (pfx : List String) (specs : List MatchSpec)
    (m : Method) (path : List String) :
    resolve
      (specs.map fun s => { s with pattern := pfx.map Segment.literal ++ s.pattern })
      m (pfx ++ path) =
    resolve specs m path :=
  resolveLoop_mount_prefix pfx specs m path 0 []

end WebProof
