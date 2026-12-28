import HyperbolicSpace.Bounds
import HyperbolicSpace.Repeat

/-! End of Section 11, using a strip long enough to return the axes and
orientations to their original positions. -/

noncomputable section
open scoped ContDiff Topology
open Filter

namespace HyperbolicSpace

/-- A smooth isometric strip with translating collars and a common period in
the horizontal coordinates. Both matching conditions hold on neighbourhoods. -/
def HasStrip (r : ℕ) : Prop :=
  ∃ (L T : ℝ) (G : Point r → Target r) (v : Target r), 0 < L ∧ 0 < T ∧
    (∀ p, p.1 ∈ Set.Icc 0 L → ContDiffAt ℝ ∞ G p) ∧
    (∀ p, p.1 ∈ Set.Icc 0 L → ∀ i j,
      inner ℝ (velocity G p i) (velocity G p j) = if i = j then 1 else 0) ∧
    (∀ p : Point r, p.1 = 0 → ∀ᶠ q in 𝓝 p, G (deck L q) = G q + v) ∧
    ∀ (z : Fin r → ℤ) (p : Point r), p.1 ∈ Set.Ico 0 L →
      ∀ᶠ q in 𝓝 p, G (q.1, q.2 + fun i => (z i : ℝ) * T) = G q

variable {r : ℕ}

/-- The target translation corresponding to any integer number of strips. -/
theorem deck_zsmul {L : ℝ} {F : Point r → Target r} {v : Target r}
    (hd : ∀ p, F (deck L p) = F p + v) (k : ℤ) (p : Point r) :
    F (deck (k * L) p) = F p + k • v := by
  have step (n : ℤ) :
      F (deck ((↑(n + 1) : ℝ) * L) p) = F (deck (n * L) p) + v := by
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, add_comm _ L, ← deck_add, hd]
  induction k with
  | zero => simp [deck]
  | succ n ih => rw [step, ih, add_zsmul, one_zsmul, add_assoc]
  | pred n ih =>
    have h := step (-(n : ℤ) - 1)
    rw [sub_add_cancel, ih] at h
    rw [sub_zsmul, one_zsmul, ← add_assoc, h, add_neg_cancel_right]

/-- A horizontal period moves any given vector into the closed period box. -/
private theorem into_period_box {T : ℝ} (hT : 0 < T) (x : Fin r → ℝ) :
    ∃ z : Fin r → ℤ, ∀ i, x i + (z i : ℝ) * T ∈ Set.Icc 0 T := by
  refine ⟨fun i => -⌊x i / T⌋, fun i => ?_⟩
  rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg]
  exact ⟨Int.sub_floor_div_mul_nonneg (x i) hT, (Int.sub_floor_div_mul_lt (x i) hT).le⟩

/-- Repeat the strip and bring each point into the compact box [0,L] × [0,T]^r.
The horizontal period is applied after the radial rescaling. -/
theorem immersion_of_strip {r : ℕ} (h : HasStrip r) :
    ∃ F : Point r → Target r, ContDiff ℝ ∞ F ∧ Isometric F ∧ BoundedForm F := by
  obtain ⟨L, T, G, v, hL, hT, hs, hi, hm, hper⟩ := h
  obtain ⟨F, hF, hIso, he, hd⟩ := repeat_strip L hL G v hs hi hm
  refine ⟨F, hF, hIso, boundedForm_of_compact F hF
    (Set.Icc (0 : Point r) (L, fun _ => T)) isCompact_Icc ?_⟩
  intro p
  obtain ⟨k, hk⟩ := deck_to_strip hL p
  let c := (k : ℝ) * L
  obtain ⟨z, hz⟩ := into_period_box hT (deck c p).2
  let b : Fin r → ℝ := fun i => (z i : ℝ) * T
  refine ⟨c, b, -(k • v), ?_, ?_⟩
  · exact ⟨⟨hk.1, fun i => (hz i).1⟩, ⟨hk.2.le, fun i => (hz i).2⟩⟩
  · have hdcont : Tendsto (deck c) (𝓝 p) (𝓝 (deck c p)) :=
      (contDiff_deck _).continuous.continuousAt
    have hscont : Tendsto (shift c b) (𝓝 p) (𝓝 (shift c b p)) :=
      (hasFDerivAt_shift c b p).continuousAt
    filter_upwards [hdcont.eventually (he _ hk), hscont.eventually (he _ hk),
      hdcont.eventually (hper z _ hk)] with q hq hq' hpq
    change G (shift c b q) = G (deck c q) at hpq
    rw [hq', hpq, ← hq, deck_zsmul hd k, add_neg_cancel_right]

end HyperbolicSpace
