import WebProof.Extracted

namespace WebProof

private theorem wrap_exact (x : Int) (lo : minInt ≤ x) (hi : x ≤ maxInt) :
    wrap x = x := by
  unfold wrap
  unfold minInt at lo
  unfold maxInt at hi
  apply Int.bmod_eq_of_le_mul_two <;> omega

private theorem wrapDiv_exact (a b : Int) (ha0 : 0 ≤ a) (ha : a ≤ maxInt) (hb : 1 ≤ b) :
    wrapDiv a b = a / b := by
  unfold wrapDiv
  have htdiv : Int.tdiv a b = a / b := Int.tdiv_eq_ediv_of_nonneg ha0
  rw [htdiv]
  have h0 : 0 ≤ a / b := Int.ediv_nonneg ha0 (by omega)
  have h1 : a / b ≤ a := by
    have hmul : (a / b) * b ≤ a := Int.ediv_mul_le a (by omega)
    have hle : a / b ≤ (a / b) * b := by
      have : (a / b) * 1 ≤ (a / b) * b := Int.mul_le_mul_of_nonneg_left hb h0
      omega
    omega
  apply wrap_exact <;> unfold minInt maxInt at * <;> omega

private theorem ediv_le_self_nonneg (a b : Int) (ha : 0 ≤ a) (hb : 1 ≤ b) :
    a / b ≤ a := by
  have h0 : 0 ≤ a / b := Int.ediv_nonneg ha (by omega)
  have hmul : (a / b) * b ≤ a := Int.ediv_mul_le a (by omega)
  have hle : (a / b) * 1 ≤ (a / b) * b := Int.mul_le_mul_of_nonneg_left hb h0
  omega

private theorem pageBounds_unfold_valid (total page limit : Int)
    (ht0 : 0 ≤ total) (ht : total ≤ maxInt)
    (hp1 : 1 ≤ page) (hp : page ≤ maxInt)
    (hl1 : 1 ≤ limit) :
    let totalPages := if total = 0 then 0 else (total - 1) / limit + 1
    let offsetPages := page - 1
    pageBounds total page limit =
      if total = 0 ∨ offsetPages > total / limit then
        .ok ⟨page, limit, total, totalPages, total, total, decide (total > 0), false⟩
      else
        let fromIdx := offsetPages * limit
        let remaining := total - fromIdx
        let width := if limit < remaining then limit else remaining
        let toIdx := fromIdx + width
        .ok ⟨page, limit, total, totalPages, fromIdx, toIdx,
          decide (fromIdx > 0), decide (toIdx < total)⟩ := by
  unfold pageBounds
  have hbad : (total < 0 || page < 1 || limit < 1) = false := by
    have h1 : ¬ (total < 0) := by omega
    have h2 : ¬ (page < 1) := by omega
    have h3 : ¬ (limit < 1) := by omega
    simp [h1, h2, h3]
  simp only [hbad, Bool.false_eq_true, ↓reduceIte]
  have hoff : wrap (page - 1) = page - 1 :=
    wrap_exact (page - 1) (by unfold minInt; omega) (by unfold maxInt at *; omega)
  have hdiv : wrapDiv total limit = total / limit :=
    wrapDiv_exact total limit ht0 ht hl1
  have htp :
      (if (total == 0) = true then 0 else wrap (wrapDiv (wrap (total - 1)) limit + 1)) =
        (if total = 0 then 0 else (total - 1) / limit + 1) := by
    by_cases hz : total = 0
    · simp [hz]
    · have hbz : (total == 0) = false := beq_false_of_ne hz
      simp only [hbz, Bool.false_eq_true, ↓reduceIte, hz]
      have hsub : wrap (total - 1) = total - 1 :=
        wrap_exact (total - 1) (by unfold minInt; omega) (by unfold maxInt at *; omega)
      rw [hsub]
      have hd1 : wrapDiv (total - 1) limit = (total - 1) / limit :=
        wrapDiv_exact (total - 1) limit (by omega) (by unfold maxInt at *; omega) hl1
      rw [hd1]
      have hq0 : 0 ≤ (total - 1) / limit := Int.ediv_nonneg (by omega) (by omega)
      have hqle : (total - 1) / limit ≤ total - 1 :=
        ediv_le_self_nonneg (total - 1) limit (by omega) hl1
      exact wrap_exact ((total - 1) / limit + 1)
        (by unfold minInt; omega) (by unfold maxInt at *; omega)
  rw [hoff, hdiv, htp]
  by_cases hpast : total = 0 ∨ page - 1 > total / limit
  · have hcond : ((total == 0) || decide (page - 1 > total / limit)) = true := by
      rcases hpast with hz | hgt
      · simp [hz]
      · simp [hgt]
    simp [hpast, hcond]
  · have hnz : total ≠ 0 := fun h => hpast (Or.inl h)
    have hle : page - 1 ≤ total / limit := by
      have : ¬ (page - 1 > total / limit) := fun h => hpast (Or.inr h)
      omega
    have hcond : ((total == 0) || decide (page - 1 > total / limit)) = false := by
      simp [beq_false_of_ne hnz, show ¬ (page - 1 > total / limit) by omega]
    simp only [hpast, ↓reduceIte, hcond, Bool.false_eq_true]
    have hfrom_lo : 0 ≤ (page - 1) * limit := Int.mul_nonneg (by omega) (by omega)
    have hfrom_hi : (page - 1) * limit ≤ total := by
      have h1 : (page - 1) * limit ≤ (total / limit) * limit :=
        Int.mul_le_mul_of_nonneg_right hle (by omega)
      have h2 : (total / limit) * limit ≤ total := Int.ediv_mul_le total (by omega)
      omega
    have hfrom_wrap : wrap ((page - 1) * limit) = (page - 1) * limit :=
      wrap_exact _ (by unfold minInt; omega) (by unfold maxInt at *; omega)
    have hrem_wrap : wrap (total - (page - 1) * limit) = total - (page - 1) * limit :=
      wrap_exact _ (by unfold minInt; omega) (by unfold maxInt at *; omega)
    have hwidth_le :
        (if limit < total - (page - 1) * limit then limit else total - (page - 1) * limit) ≤
          total - (page - 1) * limit := by
      split <;> omega
    have hwidth_lo :
        0 ≤ (if limit < total - (page - 1) * limit then limit else total - (page - 1) * limit) := by
      split <;> omega
    have hto_wrap :
        wrap ((page - 1) * limit +
          if limit < total - (page - 1) * limit then limit else total - (page - 1) * limit) =
        (page - 1) * limit +
          if limit < total - (page - 1) * limit then limit else total - (page - 1) * limit :=
      wrap_exact _ (by unfold minInt; omega) (by unfold maxInt at *; omega)
    simp only [hfrom_wrap, hrem_wrap, hto_wrap]

/-- Rejects any negative `total`, or `page < 1`, or `limit < 1` with `InvalidPage`. -/
theorem page_bounds_invalid (total page limit : Int)
    (h : total < 0 ∨ page < 1 ∨ limit < 1) :
    pageBounds total page limit = .error ⟨page, limit, total⟩ := by
  unfold pageBounds
  have hbad : (total < 0 || page < 1 || limit < 1) = true := by
    rcases h with h1 | h2 | h3
    · simp [h1]
    · simp [h2]
    · simp [h3]
  simp [hbad]

/-- Always succeeds for all valid 32-bit inputs. -/
theorem page_bounds_valid_ok (total page limit : Int)
    (ht0 : 0 ≤ total) (ht : total ≤ maxInt)
    (hp1 : 1 ≤ page) (hp : page ≤ maxInt)
    (hl1 : 1 ≤ limit) :
    ∃ pm, pageBounds total page limit = .ok pm := by
  rw [pageBounds_unfold_valid total page limit ht0 ht hp1 hp hl1]
  split <;> exact ⟨_, rfl⟩

/-- Slice bounds always satisfy `0 ≤ from ≤ to ≤ total` and `to - from ≤ limit`. -/
theorem page_bounds_range (total page limit : Int) (pm : PageMeta)
    (ht0 : 0 ≤ total) (ht : total ≤ maxInt)
    (hp1 : 1 ≤ page) (hp : page ≤ maxInt)
    (hl1 : 1 ≤ limit)
    (h : pageBounds total page limit = .ok pm) :
    0 ≤ pm.fromIdx ∧ pm.fromIdx ≤ pm.toIdx ∧ pm.toIdx ≤ total ∧
      pm.toIdx - pm.fromIdx ≤ limit := by
  rw [pageBounds_unfold_valid total page limit ht0 ht hp1 hp hl1] at h
  split at h
  · injection h with hm; subst hm
    simp; omega
  · rename_i hnot
    have hle : page - 1 ≤ total / limit := by omega
    have hfrom_lo : 0 ≤ (page - 1) * limit := Int.mul_nonneg (by omega) (by omega)
    have hfrom_hi : (page - 1) * limit ≤ total := by
      have h1 : (page - 1) * limit ≤ (total / limit) * limit :=
        Int.mul_le_mul_of_nonneg_right hle (by omega)
      have h2 : (total / limit) * limit ≤ total := Int.ediv_mul_le total (by omega)
      omega
    injection h with hm; subst hm
    simp only []
    split <;> omega

/-- When `total = 0`, `total_pages = 0`, slice is `[0, 0)`, and both navigation flags are false. -/
theorem page_bounds_total_pages_zero (page limit : Int) (pm : PageMeta)
    (hp1 : 1 ≤ page) (hp : page ≤ maxInt) (hl1 : 1 ≤ limit)
    (h : pageBounds 0 page limit = .ok pm) :
    pm.totalPages = 0 ∧ pm.fromIdx = 0 ∧ pm.toIdx = 0 ∧
      pm.hasPrev = false ∧ pm.hasNext = false := by
  rw [pageBounds_unfold_valid 0 page limit (by omega) (by unfold maxInt; omega) hp1 hp hl1] at h
  simp at h
  subst h
  simp

/-- Ceiling division law for `total > 0`:
    `total_pages * limit ≥ total` and `(total_pages - 1) * limit < total`. -/
theorem page_bounds_total_pages_ceil (total page limit : Int) (pm : PageMeta)
    (ht0 : 0 < total) (ht : total ≤ maxInt)
    (hp1 : 1 ≤ page) (hp : page ≤ maxInt) (hl1 : 1 ≤ limit)
    (h : pageBounds total page limit = .ok pm) :
    pm.totalPages * limit ≥ total ∧ (pm.totalPages - 1) * limit < total ∧
      1 ≤ pm.totalPages ∧ pm.totalPages ≤ total := by
  rw [pageBounds_unfold_valid total page limit (by omega) ht hp1 hp hl1] at h
  have htp_eq : pm.totalPages = (total - 1) / limit + 1 := by
    split at h <;> (injection h with hm; subst hm; simp [show total ≠ 0 by omega])
  rw [htp_eq]
  have hq0 : 0 ≤ (total - 1) / limit := Int.ediv_nonneg (by omega) (by omega)
  have hqle : (total - 1) / limit ≤ total - 1 :=
    ediv_le_self_nonneg (total - 1) limit (by omega) hl1
  have hdivmod : limit * ((total - 1) / limit) + (total - 1) % limit = total - 1 :=
    Int.mul_ediv_add_emod (total - 1) limit
  have hmod_lo : 0 ≤ (total - 1) % limit := Int.emod_nonneg (total - 1) (by omega)
  have hmod_hi : (total - 1) % limit < limit := Int.emod_lt_of_pos (total - 1) (by omega)
  have hcomm : ((total - 1) / limit) * limit = limit * ((total - 1) / limit) := Int.mul_comm _ _
  have hmul_add : ((total - 1) / limit + 1) * limit = ((total - 1) / limit) * limit + limit := by
    rw [Int.add_mul, Int.one_mul]
  have hsub_add : ((total - 1) / limit + 1 - 1) = (total - 1) / limit := by omega
  rw [hsub_add]
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Pages within range return exact slice `[from, min total (from + limit))` with
    `from = (page - 1) * limit`. -/
theorem page_bounds_in_range (total page limit : Int) (pm : PageMeta)
    (ht0 : 0 ≤ total) (ht : total ≤ maxInt)
    (hp1 : 1 ≤ page) (hp : page ≤ maxInt)
    (hl1 : 1 ≤ limit)
    (hin : (page - 1) * limit < total)
    (h : pageBounds total page limit = .ok pm) :
    pm.fromIdx = (page - 1) * limit ∧ pm.toIdx = min total (pm.fromIdx + limit) := by
  rw [pageBounds_unfold_valid total page limit ht0 ht hp1 hp hl1] at h
  have hmul_nonneg : 0 ≤ (page - 1) * limit := Int.mul_nonneg (by omega) (by omega)
  have hnz : total ≠ 0 := by omega
  have hle : page - 1 ≤ total / limit := by
    apply Classical.byContradiction
    intro hgt
    have hge : total / limit + 1 ≤ page - 1 := by omega
    have hmul : (total / limit + 1) * limit ≤ (page - 1) * limit :=
      Int.mul_le_mul_of_nonneg_right hge (by omega)
    have hdivmod : limit * (total / limit) + total % limit = total :=
      Int.mul_ediv_add_emod total limit
    have hmod_hi : total % limit < limit := Int.emod_lt_of_pos total (by omega)
    have hcomm : (total / limit) * limit = limit * (total / limit) := Int.mul_comm _ _
    have hadd : (total / limit + 1) * limit = (total / limit) * limit + limit := by
      rw [Int.add_mul, Int.one_mul]
    omega
  have hnot : ¬ (total = 0 ∨ page - 1 > total / limit) := by omega
  simp only [hnot, ↓reduceIte] at h
  injection h with hm; subst hm
  dsimp only
  constructor
  · rfl
  · split <;> omega

/-- Pages at or beyond the end return the empty tail slice `[total, total)` with `has_next = false`. -/
theorem page_bounds_past_end (total page limit : Int) (pm : PageMeta)
    (ht0 : 0 ≤ total) (ht : total ≤ maxInt)
    (hp1 : 1 ≤ page) (hp : page ≤ maxInt) (hl1 : 1 ≤ limit)
    (hpast : (page - 1) * limit ≥ total)
    (h : pageBounds total page limit = .ok pm) :
    pm.fromIdx = total ∧ pm.toIdx = total ∧ pm.hasNext = false := by
  rw [pageBounds_unfold_valid total page limit ht0 ht hp1 hp hl1] at h
  split at h
  · injection h with hm; subst hm; simp
  · rename_i hnot
    have hle : page - 1 ≤ total / limit := by omega
    have hfrom_hi : (page - 1) * limit ≤ total := by
      have h1 : (page - 1) * limit ≤ (total / limit) * limit :=
        Int.mul_le_mul_of_nonneg_right hle (by omega)
      have h2 : (total / limit) * limit ≤ total := Int.ediv_mul_le total (by omega)
      omega
    have hfrom_eq : (page - 1) * limit = total := by omega
    injection h with hm; subst hm
    simp [hfrom_eq, show ¬ (limit < 0) by omega]

/-- Navigation flags match exact slice boundaries: `has_prev ↔ from > 0` and `has_next ↔ to < total`. -/
theorem page_bounds_nav_flags (total page limit : Int) (pm : PageMeta)
    (ht0 : 0 ≤ total) (ht : total ≤ maxInt)
    (hp1 : 1 ≤ page) (hp : page ≤ maxInt) (hl1 : 1 ≤ limit)
    (h : pageBounds total page limit = .ok pm) :
    pm.hasPrev = decide (pm.fromIdx > 0) ∧ pm.hasNext = decide (pm.toIdx < total) := by
  rw [pageBounds_unfold_valid total page limit ht0 ht hp1 hp hl1] at h
  split at h
  · injection h with hm; subst hm; simp
  · injection h with hm; subst hm; simp

/-- Every output and every intermediate calculation in `page_bounds` stays within signed 32-bit
    `[0, 2147483647]` for all valid 32-bit inputs. -/
theorem page_bounds_i32_no_overflow (total page limit : Int) (pm : PageMeta)
    (ht0 : 0 ≤ total) (ht : total ≤ maxInt)
    (hp1 : 1 ≤ page) (hp : page ≤ maxInt) (hl1 : 1 ≤ limit)
    (h : pageBounds total page limit = .ok pm) :
    0 ≤ pm.totalPages ∧ pm.totalPages ≤ maxInt ∧
    0 ≤ pm.fromIdx ∧ pm.fromIdx ≤ maxInt ∧
    0 ≤ pm.toIdx ∧ pm.toIdx ≤ maxInt ∧
    0 ≤ total - pm.fromIdx ∧ total - pm.fromIdx ≤ maxInt ∧
    0 ≤ page - 1 ∧ page - 1 ≤ maxInt ∧
    (total = 0 ∨ (0 ≤ total - 1 ∧ total - 1 ≤ maxInt ∧
      0 ≤ (total - 1) / limit + 1 ∧ (total - 1) / limit + 1 ≤ maxInt)) ∧
    (page - 1 > total / limit ∨ (0 ≤ (page - 1) * limit ∧ (page - 1) * limit ≤ maxInt)) := by
  have ⟨hf0, hft, htt, _⟩ := page_bounds_range total page limit pm ht0 ht hp1 hp hl1 h
  have htp_bounds : 0 ≤ pm.totalPages ∧ pm.totalPages ≤ maxInt := by
    by_cases hz : total = 0
    · subst hz
      have h0 := (page_bounds_total_pages_zero page limit pm hp1 hp hl1 h).1
      unfold maxInt; omega
    · have hceil := page_bounds_total_pages_ceil total page limit pm (by omega) ht hp1 hp hl1 h
      omega
  refine ⟨htp_bounds.1, htp_bounds.2, hf0, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
  · by_cases hz : total = 0
    · exact Or.inl hz
    · right
      have hq0 : 0 ≤ (total - 1) / limit := Int.ediv_nonneg (by omega) (by omega)
      have hqle : (total - 1) / limit ≤ total - 1 :=
        ediv_le_self_nonneg (total - 1) limit (by omega) hl1
      omega
  · by_cases hgt : page - 1 > total / limit
    · exact Or.inl hgt
    · right
      have hle : page - 1 ≤ total / limit := by omega
      have hlo : 0 ≤ (page - 1) * limit := Int.mul_nonneg (by omega) (by omega)
      have hhi : (page - 1) * limit ≤ total := by
        have h1 : (page - 1) * limit ≤ (total / limit) * limit :=
          Int.mul_le_mul_of_nonneg_right hle (by omega)
        have h2 : (total / limit) * limit ≤ total := Int.ediv_mul_le total (by omega)
        omega
      omega

/-- Counterexample: naive `page * limit` and `(total + limit - 1)` both overflow signed 32-bit `Int`,
    while `pageBounds` computes the exact overflow-free result. -/
theorem unsafe_offset_overflow :
    wrap (maxInt * 2) = -2 ∧
    wrap (maxInt + 2 - 1) = minInt ∧
    pageBounds maxInt maxInt 2 =
      .ok ⟨maxInt, 2, maxInt, 1073741824, maxInt, maxInt, true, false⟩ :=
  ⟨by decide, by decide, rfl⟩

end WebProof
