import WebProof.Extracted

namespace WebProof

/-- A path segment is unsafe if it is `.` or `..`, or contains `/` or `\`. -/
def isUnsafe (seg : String) : Prop :=
  seg = "." ∨ seg = ".." ∨ seg.contains '/' ∨ seg.contains '\\'

private theorem isUnsafe_iff_bool (seg : String) :
    isUnsafe seg ↔
      (seg == "." || seg == ".." || seg.contains '/' || seg.contains '\\') = true := by
  unfold isUnsafe
  simp [Bool.or_eq_true, beq_iff_eq, or_assoc]

private theorem not_isUnsafe_iff_bool (seg : String) :
    ¬ isUnsafe seg ↔
      (seg == "." || seg == ".." || seg.contains '/' || seg.contains '\\') = false := by
  rw [isUnsafe_iff_bool]
  cases seg == "." || seg == ".." || seg.contains '/' || seg.contains '\\' <;> simp

private theorem not_isUnsafe_empty : ¬ isUnsafe "" := by
  unfold isUnsafe
  simp

private theorem normalizeLoop_ok_iff (raw acc : List String) :
    (∃ out, normalizeLoop raw acc = .ok out) ↔ ∀ s ∈ raw, ¬ isUnsafe s := by
  induction raw generalizing acc with
  | nil =>
    simp [normalizeLoop]
  | cons seg rest ih =>
    unfold normalizeLoop
    by_cases he : seg = ""
    · simp only [he, beq_self_eq_true, ↓reduceIte]
      rw [ih]
      constructor
      · intro h s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact not_isUnsafe_empty
        · exact h s hs'
      · intro h s hs
        exact h s (List.mem_cons_of_mem _ hs)
    · have hbe : (seg == "") = false := beq_false_of_ne he
      simp only [hbe, Bool.false_eq_true, ↓reduceIte]
      by_cases hu : isUnsafe seg
      · have hbu := (isUnsafe_iff_bool seg).mp hu
        simp only [hbu, ↓reduceIte]
        constructor
        · rintro ⟨_, h⟩; cases h
        · intro h
          exact False.elim (h seg (List.mem_cons_self ..) hu)
      · have hbu := (not_isUnsafe_iff_bool seg).mp hu
        simp only [hbu, Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        constructor
        · intro h s hs
          rcases List.mem_cons.mp hs with rfl | hs'
          · exact hu
          · exact h s hs'
        · intro h s hs
          exact h s (List.mem_cons_of_mem _ hs)

private theorem normalizeLoop_eq_filter (raw acc : List String)
    (hsafe : ∀ s ∈ raw, ¬ isUnsafe s) :
    normalizeLoop raw acc = .ok (acc.reverse ++ raw.filter (fun s => s != "")) := by
  induction raw generalizing acc with
  | nil =>
    simp [normalizeLoop]
  | cons seg rest ih =>
    have hseg := hsafe seg (List.mem_cons_self ..)
    have hrest : ∀ s ∈ rest, ¬ isUnsafe s :=
      fun s hs => hsafe s (List.mem_cons_of_mem _ hs)
    unfold normalizeLoop
    by_cases he : seg = ""
    · simp [he, ih acc hrest]
    · have hbe : (seg == "") = false := beq_false_of_ne he
      have hne : (seg != "") = true := by simp [bne, hbe]
      have hbu := (not_isUnsafe_iff_bool seg).mp hseg
      simp only [hbe, hbu, Bool.false_eq_true, ↓reduceIte, List.filter_cons, hne]
      rw [ih (seg :: acc) hrest]
      simp [List.reverse_cons, List.append_assoc]

private theorem normalizeLoop_first_unsafe (pre : List String) (first : String)
    (post acc : List String)
    (hpre : ∀ s ∈ pre, ¬ isUnsafe s) (hbad : isUnsafe first) :
    normalizeLoop (pre ++ first :: post) acc = .error ⟨first⟩ := by
  induction pre generalizing acc with
  | nil =>
    simp only [List.nil_append]
    unfold normalizeLoop
    have hne : first ≠ "" := fun h => not_isUnsafe_empty (h ▸ hbad)
    have hbe : (first == "") = false := beq_false_of_ne hne
    have hbu := (isUnsafe_iff_bool first).mp hbad
    simp only [hbe, Bool.false_eq_true, ↓reduceIte, hbu]
  | cons seg rest ih =>
    simp only [List.cons_append]
    have hseg := hpre seg (List.mem_cons_self ..)
    have hrest : ∀ s ∈ rest, ¬ isUnsafe s :=
      fun s hs => hpre s (List.mem_cons_of_mem _ hs)
    unfold normalizeLoop
    by_cases he : seg = ""
    · simp only [he, beq_self_eq_true, ↓reduceIte]
      exact ih acc hrest
    · have hbe : (seg == "") = false := beq_false_of_ne he
      have hbu := (not_isUnsafe_iff_bool seg).mp hseg
      simp only [hbe, hbu, Bool.false_eq_true, ↓reduceIte]
      exact ih (seg :: acc) hrest

/-- Any path containing `.` fails normalization with `UnsafePath`. -/
theorem normalize_rejects_dot (raw : List String) (h : "." ∈ raw) :
    ∃ err, normalizeSegments raw = .error err := by
  unfold normalizeSegments
  cases hres : normalizeLoop raw [] with
  | error err => exact ⟨err, rfl⟩
  | ok out =>
    have hsafe := (normalizeLoop_ok_iff raw []).mp ⟨out, hres⟩
    exact False.elim (hsafe "." h (Or.inl rfl))

/-- Any path containing `..` fails normalization with `UnsafePath`. -/
theorem normalize_rejects_dotdot (raw : List String) (h : ".." ∈ raw) :
    ∃ err, normalizeSegments raw = .error err := by
  unfold normalizeSegments
  cases hres : normalizeLoop raw [] with
  | error err => exact ⟨err, rfl⟩
  | ok out =>
    have hsafe := (normalizeLoop_ok_iff raw []).mp ⟨out, hres⟩
    exact False.elim (hsafe ".." h (Or.inr (Or.inl rfl)))

/-- Exact characterization of unsafe-segment rejection: fails iff an unsafe segment
    (`. `, `..`, or containing `/` or `\`) occurs. -/
theorem normalize_rejects_traversal (raw : List String) :
    (∃ s ∈ raw, isUnsafe s) ↔ ∃ err, normalizeSegments raw = .error err := by
  unfold normalizeSegments
  constructor
  · rintro ⟨s, hs, hbad⟩
    cases hres : normalizeLoop raw [] with
    | error err => exact ⟨err, rfl⟩
    | ok out =>
      have hsafe := (normalizeLoop_ok_iff raw []).mp ⟨out, hres⟩
      exact False.elim (hsafe s hs hbad)
  · rintro ⟨err, herr⟩
    apply Classical.byContradiction
    intro hno
    have hsafe : ∀ s ∈ raw, ¬ isUnsafe s := fun s hs hbad => hno ⟨s, hs, hbad⟩
    have hok := normalizeLoop_eq_filter raw [] hsafe
    rw [herr] at hok
    cases hok

/-- Normalization reports the earliest unsafe segment in `raw` as the `UnsafePath` payload. -/
theorem normalize_first_unsafe (pre : List String) (first : String) (post : List String)
    (hpre : ∀ s ∈ pre, ¬ isUnsafe s) (hbad : isUnsafe first) :
    normalizeSegments (pre ++ first :: post) = .error ⟨first⟩ :=
  normalizeLoop_first_unsafe pre first post [] hpre hbad

/-- Safe paths normalize cleanly to the exact list of non-empty segments in original order. -/
theorem normalize_drops_empty (raw : List String)
    (hsafe : ∀ s ∈ raw, ¬ isUnsafe s) :
    normalizeSegments raw = .ok (raw.filter (fun s => s != "")) := by
  unfold normalizeSegments
  simpa using normalizeLoop_eq_filter raw [] hsafe

/-- Normalized output never contains `""` or any unsafe segment. -/
theorem normalize_clean (raw out : List String) (h : normalizeSegments raw = .ok out) :
    ∀ s ∈ out, s ≠ "" ∧ ¬ isUnsafe s := by
  have hsafe : ∀ s ∈ raw, ¬ isUnsafe s :=
    (normalizeLoop_ok_iff raw []).mp ⟨out, h⟩
  have heq := normalize_drops_empty raw hsafe
  rw [h] at heq
  injection heq with hout
  subst hout
  intro s hs
  rw [List.mem_filter] at hs
  obtain ⟨hmem, hne⟩ := hs
  have hne' : s ≠ "" := by
    intro he
    subst he
    simp at hne
  exact ⟨hne', hsafe s hmem⟩

/-- Path normalization is idempotent on all valid outputs. -/
theorem normalize_idempotent (raw out : List String) (h : normalizeSegments raw = .ok out) :
    normalizeSegments out = .ok out := by
  have hclean := normalize_clean raw out h
  have hsafe : ∀ s ∈ out, ¬ isUnsafe s := fun s hs => (hclean s hs).2
  rw [normalize_drops_empty out hsafe]
  congr 1
  apply List.filter_eq_self.mpr
  intro s hs
  have hne := (hclean s hs).1
  simp [bne, beq_false_of_ne hne]

/-- Normalization distributes over concatenation (prefix and order preservation). -/
theorem normalize_append (a b oa ob : List String)
    (ha : normalizeSegments a = .ok oa) (hb : normalizeSegments b = .ok ob) :
    normalizeSegments (a ++ b) = .ok (oa ++ ob) := by
  have hsa : ∀ s ∈ a, ¬ isUnsafe s := (normalizeLoop_ok_iff a []).mp ⟨oa, ha⟩
  have hsb : ∀ s ∈ b, ¬ isUnsafe s := (normalizeLoop_ok_iff b []).mp ⟨ob, hb⟩
  have hsab : ∀ s ∈ a ++ b, ¬ isUnsafe s := by
    intro s hs
    rcases List.mem_append.mp hs with h1 | h2
    · exact hsa s h1
    · exact hsb s h2
  have hea := normalize_drops_empty a hsa
  have heb := normalize_drops_empty b hsb
  rw [ha] at hea; injection hea with hfa
  rw [hb] at heb; injection heb with hfb
  rw [normalize_drops_empty (a ++ b) hsab, List.filter_append, hfa, hfb]

end WebProof
