import HyperbolicSpace.Definitions

/-! The global extension in Section 11, after taking a full cycle so that
the domain permutation and the orthogonal part of the target motion cancel. -/

noncomputable section
open scoped ContDiff Topology
open Filter

namespace HyperbolicSpace

variable {r : ℕ}

/-- Hyperbolic translation in the radial direction with the corresponding
horizontal rescaling in horospherical coordinates. -/
def deck (L : ℝ) (p : Point r) : Point r :=
  (p.1 + L, Real.exp (-L) • p.2)

theorem deck_add (a b : ℝ) (p : Point r) :
    deck a (deck b p) = deck (a + b) p := by
  simp only [deck, smul_smul, ← Real.exp_add]
  congr 1
  · ring
  · rw [neg_add]

theorem contDiff_deck (a : ℝ) : ContDiff ℝ ∞ (deck (r := r) a) :=
  (contDiff_fst.add contDiff_const).prodMk (contDiff_snd.const_smul _)

/-- The horospherical frame is carried to the same frame at the translated point. -/
theorem fderiv_deck_basisVector (a : ℝ) (p : Point r) (i : Axis r) :
    fderiv ℝ (deck a) p (basisVector p i) = basisVector (deck a p) i := by
  have hd : HasFDerivAt (deck a) ((ContinuousLinearMap.fst ℝ ℝ (Fin r → ℝ)).prod
      (Real.exp (-a) • ContinuousLinearMap.snd ℝ ℝ (Fin r → ℝ))) p :=
    (hasFDerivAt_fst.add_const a).prodMk ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_smul (Real.exp (-a)))
  rw [hd.fderiv]
  cases i with
  | none => simp [basisVector]
  | some i =>
    apply Prod.ext
    · rfl
    funext j
    by_cases hij : i = j <;> simp [basisVector, deck, hij, Real.exp_add, mul_comm]

theorem deck_to_strip {L : ℝ} (hL : 0 < L) (p : Point r) :
    ∃ k : ℤ, (deck ((k : ℝ) * L) p).1 ∈ Set.Ico 0 L := by
  refine ⟨-⌊p.1 / L⌋, ?_⟩
  simp only [deck, Int.cast_neg, neg_mul, ← sub_eq_add_neg]
  exact ⟨Int.sub_floor_div_mul_nonneg p.1 hL, Int.sub_floor_div_mul_lt p.1 hL⟩

/-- Use the unique representative whose height is in [0,L). -/
private def extension (L : ℝ) (G : Point r → Target r) (v : Target r)
    (p : Point r) : Target r :=
  let k := ⌊p.1 / L⌋
  G (deck (-(k * L)) p) + k • v

private theorem extension_shift {L : ℝ} (hL : 0 < L) (G : Point r → Target r)
    (v : Target r) (k : ℤ) (p : Point r) :
    extension L G v (deck (k * L) p) = extension L G v p + k • v := by
  have hfloor : ⌊(deck (k * L) p).1 / L⌋ = ⌊p.1 / L⌋ + k := by
    change ⌊(p.1 + k * L) / L⌋ = _
    rw [add_div, mul_div_cancel_right₀ _ hL.ne', Int.floor_add_intCast]
  simp only [extension, hfloor, deck_add, Int.cast_add, add_zsmul, add_assoc]
  rw [show -((↑⌊p.1 / L⌋ + (k : ℝ)) * L) + k * L = -(↑⌊p.1 / L⌋ * L) by ring]

private theorem extension_strip {L : ℝ} (hL : 0 < L) (G : Point r → Target r)
    (v : Target r) (p : Point r) (hp : p.1 ∈ Set.Ico 0 L) : extension L G v p = G p := by
  have hfloor : ⌊p.1 / L⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg hp.1 hL.le, (div_lt_one hL).mpr hp.2⟩
  simp [extension, hfloor, deck]

/-- On the lower seam, a nearby point of negative height is evaluated by
moving it up one strip. The collar identity cancels this extra translation. -/
private theorem extension_agrees {L : ℝ} (hL : 0 < L) (G : Point r → Target r)
    (v : Target r) (hm : ∀ p : Point r, p.1 = 0 → ∀ᶠ q in 𝓝 p, G (deck L q) = G q + v)
    (p : Point r) (hp : p.1 ∈ Set.Ico 0 L) : extension L G v =ᶠ[𝓝 p] G := by
  rcases hp.1.eq_or_lt with he | ht
  · have hnear : ∀ᶠ q : Point r in 𝓝 p, q.1 ∈ Set.Ioo (-L) L :=
      continuous_fst.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (he ▸ neg_neg_of_pos hL) hp.2)
    filter_upwards [hnear, hm p he.symm] with q hq hmatch
    rcases le_or_gt 0 q.1 with h | h
    · exact extension_strip hL G v q ⟨h, hq.2⟩
    have htop : (deck L q).1 ∈ Set.Ico 0 L := by
      change q.1 + L ∈ Set.Ico 0 L
      exact ⟨by linarith [hq.1], by linarith⟩
    have hshift := extension_shift hL G v 1 q
    rw [Int.cast_one, one_mul, one_zsmul, extension_strip hL G v _ htop, hmatch] at hshift
    exact (add_right_cancel hshift).symm
  · have hnear : ∀ᶠ q : Point r in 𝓝 p, q.1 ∈ Set.Ioo 0 L :=
      continuous_fst.continuousAt.preimage_mem_nhds (Ioo_mem_nhds ht hp.2)
    filter_upwards [hnear] with q hq
    exact extension_strip hL G v q ⟨hq.1.le, hq.2⟩

/-- Every point has a neighbourhood on which one fixed translate suffices. -/
private theorem extension_chart {L : ℝ} (hL : 0 < L) (G : Point r → Target r)
    (v : Target r) (hm : ∀ p : Point r, p.1 = 0 → ∀ᶠ q in 𝓝 p, G (deck L q) = G q + v)
    (p : Point r) : ∃ k : ℤ, (deck (k * L) p).1 ∈ Set.Icc 0 L ∧
      extension L G v =ᶠ[𝓝 p] fun q => G (deck (k * L) q) - k • v := by
  obtain ⟨k, hk⟩ := deck_to_strip hL p
  refine ⟨k, ⟨hk.1, hk.2.le⟩, ?_⟩
  have he := extension_agrees hL G v hm _ hk
  have ht : Tendsto (deck (k * L)) (𝓝 p) (𝓝 (deck (k * L) p)) :=
    (contDiff_deck _).continuous.continuousAt
  filter_upwards [ht.eventually he] with q hq
  exact eq_sub_iff_add_eq.mpr ((extension_shift hL G v k q).symm.trans hq)

/-- Extend a smooth isometric strip by the deck transformation and a translation
in the target. Only local agreement of the two collars at height zero is needed. -/
theorem repeat_strip {r : ℕ} (L : ℝ) (hL : 0 < L) (G : Point r → Target r) (v : Target r)
    (hs : ∀ p, p.1 ∈ Set.Icc 0 L → ContDiffAt ℝ ∞ G p)
    (hi : ∀ p, p.1 ∈ Set.Icc 0 L → ∀ i j,
      inner ℝ (velocity G p i) (velocity G p j) = if i = j then 1 else 0)
    (hm : ∀ p : Point r, p.1 = 0 → ∀ᶠ q in 𝓝 p, G (deck L q) = G q + v) :
    ∃ F : Point r → Target r, ContDiff ℝ ∞ F ∧ Isometric F ∧
      (∀ p, p.1 ∈ Set.Ico 0 L → ∀ᶠ q in 𝓝 p, F q = G q) ∧ ∀ p, F (deck L p) = F p + v := by
  refine ⟨extension L G v, contDiff_iff_contDiffAt.mpr ?_, ?_, extension_agrees hL G v hm, ?_⟩
  · intro p
    obtain ⟨k, hk, he⟩ := extension_chart hL G v hm p
    have hc := (hs _ hk).comp p (contDiff_deck (k * L)).contDiffAt
    exact (hc.sub contDiffAt_const).congr_of_eventuallyEq he
  · intro p i j
    obtain ⟨k, hk, he⟩ := extension_chart hL G v hm p
    have hg := ((hs _ hk).differentiableAt (by simp)).hasFDerivAt
    have hd := ((contDiff_deck (r := r) (k * L)).differentiable (by simp) p).hasFDerivAt
    have hf := ((hg.comp p hd).sub_const (k • v)).congr_of_eventuallyEq he
    have hv (a : Axis r) :
        velocity (extension L G v) p a = velocity G (deck (k * L) p) a := by
      unfold velocity
      rw [hf.fderiv, ContinuousLinearMap.comp_apply, fderiv_deck_basisVector]
    rw [hv, hv]
    exact hi _ hk i j
  · intro p
    simpa using extension_shift hL G v 1 p

end HyperbolicSpace
