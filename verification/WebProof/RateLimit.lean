import WebProof.Extracted

namespace WebProof

private theorem rl_wrap_exact (x : Int) (lo : minInt ≤ x) (hi : x ≤ maxInt) :
    wrap x = x := by
  unfold wrap
  unfold minInt at lo
  unfold maxInt at hi
  apply Int.bmod_eq_of_le_mul_two <;> omega

/-- Rejects any `window_size ≤ 0` or `max_requests ≤ 0` with `InvalidLimit`. -/
theorem check_window_invalid (state : WindowState) (now windowSize maxRequests : Int)
    (h : windowSize ≤ 0 ∨ maxRequests ≤ 0) :
    checkWindow state now windowSize maxRequests = .error ⟨windowSize, maxRequests⟩ := by
  unfold checkWindow
  have hbad : (windowSize <= 0 || maxRequests <= 0) = true := by
    rcases h with h1 | h2
    · simp [h1]
    · simp [h2]
  simp [hbad]

/-- Negative stored state or clock rollback safely resets the window without subtraction overflow. -/
theorem check_window_reset_negative_or_rollback (state : WindowState)
    (now windowSize maxRequests : Int)
    (hw1 : 1 ≤ windowSize)
    (hm1 : 1 ≤ maxRequests) (hm : maxRequests ≤ maxInt)
    (hreset : state.windowStart < 0 ∨ state.count < 0 ∨ now < state.windowStart) :
    checkWindow state now windowSize maxRequests =
      .ok ⟨true, maxRequests - 1, 0, ⟨now, 1⟩⟩ := by
  unfold checkWindow
  have hbad : (windowSize <= 0 || maxRequests <= 0) = false := by
    simp [show ¬ (windowSize ≤ 0) by omega, show ¬ (maxRequests ≤ 0) by omega]
  have hcond : (state.windowStart < 0 || state.count < 0 || now < state.windowStart) = true := by
    rcases hreset with h1 | h2 | h3
    · simp [h1]
    · simp [h2]
    · simp [h3]
  have hrem : wrap (maxRequests - 1) = maxRequests - 1 :=
    rl_wrap_exact (maxRequests - 1) (by unfold minInt; omega) (by unfold maxInt at *; omega)
  simp [hbad, hcond, hrem]

/-- Elapsed time at or beyond `window_size` opens a fresh window at `now` with `count = 1`. -/
theorem check_window_reset_elapsed (state : WindowState) (now windowSize maxRequests : Int)
    (hws0 : 0 ≤ state.windowStart) (hc0 : 0 ≤ state.count)
    (hle : state.windowStart ≤ now) (hnow : now ≤ maxInt)
    (hw1 : 1 ≤ windowSize)
    (hm1 : 1 ≤ maxRequests) (hm : maxRequests ≤ maxInt)
    (helapsed : now - state.windowStart ≥ windowSize) :
    checkWindow state now windowSize maxRequests =
      .ok ⟨true, maxRequests - 1, 0, ⟨now, 1⟩⟩ := by
  unfold checkWindow
  have hbad : (windowSize <= 0 || maxRequests <= 0) = false := by
    simp [show ¬ (windowSize ≤ 0) by omega, show ¬ (maxRequests ≤ 0) by omega]
  have hnr : (state.windowStart < 0 || state.count < 0 || now < state.windowStart) = false := by
    simp [show ¬ (state.windowStart < 0) by omega,
          show ¬ (state.count < 0) by omega,
          show ¬ (now < state.windowStart) by omega]
  have hel : wrap (now - state.windowStart) = now - state.windowStart :=
    rl_wrap_exact _ (by unfold minInt; omega) (by unfold maxInt at *; omega)
  have hrem : wrap (maxRequests - 1) = maxRequests - 1 :=
    rl_wrap_exact (maxRequests - 1) (by unfold minInt; omega) (by unfold maxInt at *; omega)
  simp [hbad, hnr, hel, helapsed, hrem]

/-- Inside an active window with `count < max_requests`, allows the request and increments count. -/
theorem check_window_active_allow (state : WindowState) (now windowSize maxRequests : Int)
    (hws0 : 0 ≤ state.windowStart) (hc0 : 0 ≤ state.count)
    (hle : state.windowStart ≤ now) (hnow : now ≤ maxInt)
    (hw1 : 1 ≤ windowSize)
    (hm1 : 1 ≤ maxRequests) (hm : maxRequests ≤ maxInt)
    (hact : now - state.windowStart < windowSize)
    (hunder : state.count < maxRequests) :
    checkWindow state now windowSize maxRequests =
      .ok ⟨true, maxRequests - (state.count + 1), 0, ⟨state.windowStart, state.count + 1⟩⟩ := by
  unfold checkWindow
  have hbad : (windowSize <= 0 || maxRequests <= 0) = false := by
    simp [show ¬ (windowSize ≤ 0) by omega, show ¬ (maxRequests ≤ 0) by omega]
  have hnr : (state.windowStart < 0 || state.count < 0 || now < state.windowStart) = false := by
    simp [show ¬ (state.windowStart < 0) by omega,
          show ¬ (state.count < 0) by omega,
          show ¬ (now < state.windowStart) by omega]
  have hel : wrap (now - state.windowStart) = now - state.windowStart :=
    rl_wrap_exact _ (by unfold minInt; omega) (by unfold maxInt at *; omega)
  have hnc : wrap (state.count + 1) = state.count + 1 :=
    rl_wrap_exact _ (by unfold minInt; omega) (by unfold maxInt at *; omega)
  have hrem : wrap (maxRequests - (state.count + 1)) = maxRequests - (state.count + 1) :=
    rl_wrap_exact _ (by unfold minInt; omega) (by unfold maxInt at *; omega)
  simp [hbad, hnr, hel, show ¬ (windowSize ≤ now - state.windowStart) by omega,
    hunder, hnc, hrem]

/-- Inside an active window with `count ≥ max_requests`, denies and preserves state with
    `retry_after = window_size - elapsed`. -/
theorem check_window_active_deny (state : WindowState) (now windowSize maxRequests : Int)
    (hws0 : 0 ≤ state.windowStart) (hc0 : 0 ≤ state.count)
    (hle : state.windowStart ≤ now) (hnow : now ≤ maxInt)
    (hw1 : 1 ≤ windowSize) (hw : windowSize ≤ maxInt)
    (hm1 : 1 ≤ maxRequests)
    (hact : now - state.windowStart < windowSize)
    (hover : state.count ≥ maxRequests) :
    checkWindow state now windowSize maxRequests =
      .ok ⟨false, 0, windowSize - (now - state.windowStart), state⟩ := by
  unfold checkWindow
  have hbad : (windowSize <= 0 || maxRequests <= 0) = false := by
    simp [show ¬ (windowSize ≤ 0) by omega, show ¬ (maxRequests ≤ 0) by omega]
  have hnr : (state.windowStart < 0 || state.count < 0 || now < state.windowStart) = false := by
    simp [show ¬ (state.windowStart < 0) by omega,
          show ¬ (state.count < 0) by omega,
          show ¬ (now < state.windowStart) by omega]
  have hel : wrap (now - state.windowStart) = now - state.windowStart :=
    rl_wrap_exact _ (by unfold minInt; omega) (by unfold maxInt at *; omega)
  have hret : wrap (windowSize - (now - state.windowStart)) = windowSize - (now - state.windowStart) :=
    rl_wrap_exact _ (by unfold minInt; omega) (by unfold maxInt at *; omega)
  simp [hbad, hnr, hel, show ¬ (windowSize ≤ now - state.windowStart) by omega,
    show ¬ (state.count < maxRequests) by omega, hret]

/-- Decision invariant: allowed decisions have `0 ≤ remaining < max_requests` and `retry_after = 0`;
    denied decisions have `remaining = 0` and `1 ≤ retry_after ≤ window_size`. -/
theorem check_window_bounds (state : WindowState) (now windowSize maxRequests : Int)
    (d : Decision)
    (hnow : now ≤ maxInt)
    (hw1 : 1 ≤ windowSize) (hw : windowSize ≤ maxInt)
    (hm1 : 1 ≤ maxRequests) (hm : maxRequests ≤ maxInt)
    (h : checkWindow state now windowSize maxRequests = .ok d) :
    (d.allowed = true → 0 ≤ d.remaining ∧ d.remaining < maxRequests ∧ d.retryAfter = 0) ∧
    (d.allowed = false → d.remaining = 0 ∧ 1 ≤ d.retryAfter ∧ d.retryAfter ≤ windowSize) := by
  by_cases hreset : state.windowStart < 0 ∨ state.count < 0 ∨ now < state.windowStart
  · rw [check_window_reset_negative_or_rollback state now windowSize maxRequests hw1 hm1 hm hreset] at h
    injection h with hd; subst hd
    simp; omega
  · have hws0 : 0 ≤ state.windowStart := by omega
    have hc0 : 0 ≤ state.count := by omega
    have hle : state.windowStart ≤ now := by omega
    by_cases hel : now - state.windowStart ≥ windowSize
    · rw [check_window_reset_elapsed state now windowSize maxRequests hws0 hc0 hle hnow hw1 hm1 hm hel] at h
      injection h with hd; subst hd
      simp; omega
    · have hact : now - state.windowStart < windowSize := by omega
      by_cases hunder : state.count < maxRequests
      · rw [check_window_active_allow state now windowSize maxRequests hws0 hc0 hle hnow hw1 hm1 hm hact hunder] at h
        injection h with hd; subst hd
        simp; omega
      · have hover : state.count ≥ maxRequests := by omega
        rw [check_window_active_deny state now windowSize maxRequests hws0 hc0 hle hnow hw1 hw hm1 hact hover] at h
        injection h with hd; subst hd
        simp; omega

/-- Signed 32-bit overflow freedom: for all non-negative 32-bit state/time and positive 32-bit config,
    `checkWindow` succeeds and all fields and intermediate values (including `elapsed`) remain in
    `[0, 2147483647]`. -/
theorem check_window_i32_no_overflow (state : WindowState) (now windowSize maxRequests : Int)
    (hws0 : 0 ≤ state.windowStart) (hws : state.windowStart ≤ maxInt)
    (hc0 : 0 ≤ state.count) (hc : state.count ≤ maxInt)
    (hnow0 : 0 ≤ now) (hnow : now ≤ maxInt)
    (hw1 : 1 ≤ windowSize) (hw : windowSize ≤ maxInt)
    (hm1 : 1 ≤ maxRequests) (hm : maxRequests ≤ maxInt) :
    ∃ d, checkWindow state now windowSize maxRequests = .ok d ∧
      (state.windowStart ≤ now → 0 ≤ now - state.windowStart ∧ now - state.windowStart ≤ maxInt) ∧
      0 ≤ d.remaining ∧ d.remaining ≤ maxInt ∧
      0 ≤ d.retryAfter ∧ d.retryAfter ≤ maxInt ∧
      0 ≤ d.next.windowStart ∧ d.next.windowStart ≤ maxInt ∧
      0 ≤ d.next.count ∧ d.next.count ≤ maxInt := by
  have hel_bounds : state.windowStart ≤ now → 0 ≤ now - state.windowStart ∧ now - state.windowStart ≤ maxInt := by
    intro hle; unfold maxInt at *; omega
  by_cases hback : now < state.windowStart
  · refine ⟨⟨true, maxRequests - 1, 0, ⟨now, 1⟩⟩,
      check_window_reset_negative_or_rollback state now windowSize maxRequests hw1 hm1 hm (Or.inr (Or.inr hback)),
      hel_bounds, ?_⟩
    dsimp only; unfold maxInt at *; omega
  · have hle : state.windowStart ≤ now := by omega
    by_cases hel : now - state.windowStart ≥ windowSize
    · refine ⟨⟨true, maxRequests - 1, 0, ⟨now, 1⟩⟩,
        check_window_reset_elapsed state now windowSize maxRequests hws0 hc0 hle hnow hw1 hm1 hm hel,
        hel_bounds, ?_⟩
      dsimp only; unfold maxInt at *; omega
    · have hact : now - state.windowStart < windowSize := by omega
      by_cases hunder : state.count < maxRequests
      · refine ⟨⟨true, maxRequests - (state.count + 1), 0, ⟨state.windowStart, state.count + 1⟩⟩,
          check_window_active_allow state now windowSize maxRequests hws0 hc0 hle hnow hw1 hm1 hm hact hunder,
          hel_bounds, ?_⟩
        dsimp only; unfold maxInt at *; omega
      · have hover : state.count ≥ maxRequests := by omega
        refine ⟨⟨false, 0, windowSize - (now - state.windowStart), state⟩,
          check_window_active_deny state now windowSize maxRequests hws0 hc0 hle hnow hw1 hw hm1 hact hover,
          hel_bounds, ?_⟩
        dsimp only; unfold maxInt at *; omega

/-- Counterexample: naive `window_start + window_size <= now` overflows signed 32-bit `Int`
    and would falsely reset the window, while `checkWindow` denies with `retry_after = 53`. -/
theorem unsafe_window_end_overflow :
    wrap ((maxInt - 7) + 60) = -2147483596 ∧
    checkWindow ⟨maxInt - 7, 2⟩ maxInt 60 2 = .ok ⟨false, 0, 53, ⟨maxInt - 7, 2⟩⟩ :=
  ⟨by decide, rfl⟩

end WebProof
