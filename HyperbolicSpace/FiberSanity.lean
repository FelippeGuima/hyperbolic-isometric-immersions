import HyperbolicSpace.Strip

/-! The horizontal periods in Section 11 imply that every nonempty fiber
of the repeated map is unbounded. This check needs no regularity assumptions. -/

namespace HyperbolicSpace

variable {r : ℕ} {L T : ℝ} {F : Point r → Target r} {v : Target r}

/-- Move to the first strip, add arbitrarily many horizontal periods, then
undo the deck translation. The corresponding target translations cancel. -/
theorem unbounded_fibers_of_strip_periods (hr : 1 ≤ r) (hL : 0 < L) (hT : 0 < T)
    (hd : ∀ p, F (deck L p) = F p + v)
    (hp : ∀ (z : Fin r → ℤ) (p : Point r), p.1 ∈ Set.Ico 0 L →
      F (p.1, p.2 + fun i => (z i : ℝ) * T) = F p)
    (p : Point r) (R : ℝ) : ∃ q, F q = F p ∧ R < q.2 ⟨0,hr⟩ := by
  obtain ⟨k, hk⟩ := deck_to_strip hL p
  let c := (k : ℝ) * L
  let w := deck c p
  let i : Fin r := ⟨0,hr⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((R / Real.exp c - w.2 i) / T)
  let z : Fin r → ℤ := fun _ => n
  let u : Point r := (w.1, w.2 + fun j => (z j : ℝ) * T)
  refine ⟨deck (-c) u, ?_, ?_⟩
  · apply add_right_cancel (b := k • v)
    rw [← deck_zsmul hd k, ← deck_zsmul hd k]
    change F (deck c (deck (-c) u)) = F w
    rw [deck_add, add_neg_cancel, show deck 0 u = u by simp [deck]]
    exact hp z w hk
  · change R < Real.exp (- -c) * (w.2 i + ((n : ℤ) : ℝ) * T)
    rw [neg_neg, Int.cast_natCast, ← div_lt_iff₀' (Real.exp_pos c)]
    linarith only [(div_lt_iff₀ hT).mp hn]

/-- The preimage of even a singleton in the image fails to be compact. -/
theorem not_proper_of_strip_periods (hr : 1 ≤ r) (hL : 0 < L) (hT : 0 < T)
    (hd : ∀ p, F (deck L p) = F p + v)
    (hp : ∀ (z : Fin r → ℤ) (p : Point r), p.1 ∈ Set.Ico 0 L →
      F (p.1, p.2 + fun i => (z i : ℝ) * T) = F p) :
    ¬ IsProperMap F := by
  intro h
  have hc : IsCompact (F ⁻¹' {F 0}) := h.isCompact_preimage isCompact_singleton
  have ht : Continuous (fun p : Point r => p.2 ⟨0,hr⟩) :=
    (continuous_apply _).comp continuous_snd
  obtain ⟨R, hR⟩ := hc.bddAbove_image ht.continuousOn
  obtain ⟨q, hq, hgt⟩ := unbounded_fibers_of_strip_periods hr hL hT hd hp 0 R
  exact (not_lt_of_ge (hR ⟨q, hq, rfl⟩)) hgt

end HyperbolicSpace
