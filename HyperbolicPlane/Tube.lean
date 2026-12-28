import HyperbolicPlane.Cells

noncomputable section
open Set
open scoped NNReal
namespace HyperbolicPlane

/-- The mean-value step at the end of §4, with ordinary coordinate norms. -/
theorem projection_lower_bound (G : Plane → Plane) (hG : Differentiable ℝ G)
    (hsmall : ∀ p, ‖fderiv ℝ G p‖ ≤ 1/2) :
    AntilipschitzWith 2 (fun p => p + G p) := by
  have hl : LipschitzWith (1/2 : ℝ≥0) G :=
    lipschitzWith_of_nnnorm_fderiv_le hG (fun p => by exact_mod_cast hsmall p)
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  have h := hl.dist_le_mul x y
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, dist_eq_norm] at h ⊢
  have htriangle := norm_add_le ((x + G x) - (y + G y)) (G y - G x)
  rw [show x + G x - (y + G y) + (G y - G x) = x - y by abel,
      norm_sub_rev (G y) (G x)] at htriangle
  linarith

/-- A continuously projected map with the bound (4.4) is a topological embedding.
The projection is needed only on the image. -/
theorem embedding_of_tube_projection (F : Surface) (π : Ambient → Plane) (G : Plane → Plane)
    (hF : Continuous F) (hπ : ContinuousOn π (range F)) (hG : Differentiable ℝ G)
    (hsmall : ∀ p, ‖fderiv ℝ G p‖ ≤ 1/2) (hcomp : ∀ p, π (F p) = p + G p) :
    Topology.IsEmbedding F := by
  let lift : Plane → range F := fun p => ⟨F p, mem_range_self p⟩
  have hlift : Continuous lift := hF.subtype_mk _
  have h : Topology.IsEmbedding (fun p => p + G p) :=
    ((projection_lower_bound G hG hsmall).isUniformEmbedding
      (uniformContinuous_id.add ((lipschitzWith_of_nnnorm_fderiv_le hG
        (C := (1/2 : ℝ≥0)) fun p => by exact_mod_cast hsmall p).uniformContinuous))).isEmbedding
  have hπF : Topology.IsEmbedding ((range F).restrict π ∘ lift) := by
    convert h using 1
    funext p
    exact hcomp p
  exact Topology.IsEmbedding.subtypeVal.comp
    (Topology.IsEmbedding.of_comp hlift (continuousOn_iff_continuous_restrict.mp hπ) hπF)

/-- The derivative of the projected map has trivial kernel, hence so does that of F. -/
theorem immersion_of_tube_projection (F : Surface) (π : Ambient → Plane) (G : Plane → Plane)
    (hF : Differentiable ℝ F) (hπ : ∀ p, DifferentiableAt ℝ π (F p))
    (hG : Differentiable ℝ G) (hsmall : ∀ p, ‖fderiv ℝ G p‖ ≤ 1/2)
    (hcomp : π ∘ F = id + G) (p : Plane) : Function.Injective (fderiv ℝ F p) := by
  intro u v huv
  have hz : fderiv ℝ F p (u-v) = 0 := by rw [map_sub, huv, sub_self]
  have he := congrArg (fun f : Plane → Plane => fderiv ℝ f p (u-v)) hcomp
  simp only [fderiv_comp p (hπ p) (hF p), ContinuousLinearMap.comp_apply, hz, map_zero,
    fderiv_add (differentiableAt_id) (hG p), ContinuousLinearMap.add_apply, fderiv_id,
    ContinuousLinearMap.id_apply] at he
  have hnorm := (fderiv ℝ G p).le_opNorm (u-v)
  have hneg : fderiv ℝ G p (u-v) = -(u-v) := eq_neg_of_add_eq_zero_right he.symm
  rw [hneg, norm_neg] at hnorm
  have hb := mul_le_mul_of_nonneg_right (hsmall p) (norm_nonneg (u-v))
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (u-v)]))

/-- A bounded continuous perturbation preserves properness in a finite-dimensional target.
This is the compact-preimage argument used again on p. 14. -/
theorem proper_of_bounded_displacement {V : Type*} [NormedAddCommGroup V] [ProperSpace V]
    (F f : Plane → V) (hF : IsProperMap F)
    (hf : Continuous f) (C : ℝ) (hclose : ∀ p, ‖f p - F p‖ ≤ C) : IsProperMap f := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hf, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : V)
  refine (hF.isCompact_preimage (isCompact_closedBall (0 : V) (R+C))).of_isClosed_subset
    (hK.isClosed.preimage hf) ?_
  intro p hp
  have hy := hR hp
  change dist (f p) 0 ≤ R at hy
  change dist (F p) 0 ≤ R+C
  simp only [dist_zero_right] at hy ⊢
  have h := norm_add_le (f p) (F p - f p)
  rw [add_sub_cancel, norm_sub_rev] at h
  linarith [hclose p]

end HyperbolicPlane

namespace HyperbolicPlane.Profiles
open Set

/-- The unperturbed translating surface, written in coordinate arrays. -/
def translating (s : Seed) (c : ℝ) (p : Plane) : V 4 :=
  gamma s c p.1 + (c*p.2) • e₁

theorem proper_translating (s : Seed) {c : ℝ} (hc : 0 < c) : IsProperMap (translating s c) := by
  let inv (q : V 4) : Plane := (q 1 / s.b, (q 0 - gamma s c (q 1 / s.b) 0) / c)
  have hf : Continuous (translating s c) :=
    ((gamma_continuous s c).comp continuous_fst).add ((continuous_const.mul continuous_snd).smul continuous_const)
  have hi : Continuous inv := by
    dsimp [inv]
    apply Continuous.prodMk
    · fun_prop
    · exact ((continuous_apply _).sub ((continuous_apply _).comp
        ((gamma_continuous s c).comp ((continuous_apply _).div_const _)))).div_const _
  have hleft (p : Plane) : inv (translating s c p) = p := by
    obtain ⟨t,x⟩ := p
    change ((gamma s c t 1 + (c*x)*0)/s.b,
      (gamma s c t 0 + (c*x)*1 - gamma s c ((gamma s c t 1 + (c*x)*0)/s.b) 0)/c) = (t,x)
    rw [gamma_second]
    simp [s.b_range.1.ne', hc.ne']
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hf, fun K hK => (hK.image hi).of_isClosed_subset (hK.isClosed.preimage hf) ?_⟩
  exact fun p hp => ⟨translating s c p, hp, hleft p⟩

/-- Each oscillatory position term remains bounded on every end and at every frequency. -/
theorem position_factor_le {t : ℝ} {N : ℕ} (hN : 1 ≤ N) (cell : Cell)
    (ht : belongs cell t) (i : ℕ) :
    (inverseFrequency N cell)^i * Real.cosh t^(3*i-2) ≤ (4:ℝ)^i := by
  let d : ℝ := multiplier cell
  have hd : 0 < d := by dsimp [d]; exact_mod_cast multiplier_pos cell
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have ha : 1 ≤ Real.cosh t := Real.one_le_cosh _
  have hlow : Real.cosh t ^ 8 ≤ 4*(N*d) :=
    (cell_frequency_bounds cell t ht).1.trans (by nlinarith [mul_le_mul_of_nonneg_right hN' hd.le])
  have hz : inverseFrequency N cell * Real.cosh t^8 ≤ 4 := by
    simp only [inverseFrequency, Nat.cast_mul, ← div_eq_inv_mul]
    exact (div_le_iff₀ (mul_pos (by positivity) hd)).mpr hlow
  have hi : 0 ≤ inverseFrequency N cell := by unfold inverseFrequency; positivity
  calc
    _ ≤ (inverseFrequency N cell)^i * Real.cosh t^(8*i) := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ ha (by omega)) (pow_nonneg hi i)
    _ = (inverseFrequency N cell * Real.cosh t^8)^i := by rw [pow_mul, mul_pow]
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hi (by positivity)) hz i

/-- Properness in Proposition 4.1 uses the position estimates alone. -/
theorem proper_of_expansion {s : Seed} {twist c : ℝ} {E : Frame} {A : Approximation}
    {L N : ℕ} (hN : 1 ≤ N) (hc : 0 < c) (hX : Expansion s twist c E A L N)
    (hb : Bounds s c A L) : IsProperMap (A.F L N) := by
  obtain ⟨C, hC, hU⟩ := hb.profiles 0 0
  obtain ⟨B, hB, hS⟩ := hb.slowPosition
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  let f := e ∘ A.F L N
  have hf : Continuous f := e.continuous.comp hX.smooth.continuous
  have hclose (p : Plane) :
      ‖f p - translating s c p‖ ≤ B / N + ∑ i ∈ Finset.Icc 1 L, C*(4:ℝ)^i := by
    let cell := cellAt p.1
    have ht : belongs cell p.1 := cellAt_spec _
    let k : ℝ := (N : ℝ) * multiplier cell
    let osc := fun i : ℕ => (k⁻¹)^i • A.U L N cell i (p.1,k*p.2)
    have hz : k⁻¹ = inverseFrequency N cell := by simp [inverseFrequency, k]
    have hterm (i : ℕ) (hi : i ∈ Finset.Icc 1 L) : ‖osc i‖ ≤ C*(4:ℝ)^i := by
      have hbound := hU N hN cell i hi (p.1,k*p.2) ht
      change ‖A.U L N cell i (p.1,k*p.2)‖ ≤ C * Real.cosh p.1^(3*i-2) at hbound
      have hk : 0 ≤ k := by dsimp [k]; positivity
      calc
        ‖osc i‖ = (k⁻¹)^i * ‖A.U L N cell i (p.1,k*p.2)‖ := by
          simp only [osc, norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hk) i)]
        _ ≤ (k⁻¹)^i * (C*Real.cosh p.1^(3*i-2)) := by gcongr
        _ = C*((inverseFrequency N cell)^i * Real.cosh p.1^(3*i-2)) := by rw [hz]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (position_factor_le hN cell ht i) hC.le
    have he : f p - translating s c p =
        (A.slow L N p.1 - gamma s c p.1) + ∑ i ∈ Finset.Icc 1 L, osc i := by
      change e (A.F L N p) - _ = _
      rw [hX.position cell p ht]
      change _ + _ + _ - (gamma s c p.1 + _) = _
      dsimp only [osc,k]
      abel
    rw [he]
    exact (norm_add_le ..).trans (add_le_add (hS N hN _)
      ((norm_sum_le ..).trans (Finset.sum_le_sum hterm)))
  have hproper := proper_of_bounded_displacement _ _ (proper_translating s hc) hf _ hclose
  exact (e.symm.toHomeomorph.isProperMap.comp hproper : IsProperMap (e.symm ∘ f))

end HyperbolicPlane.Profiles

namespace HyperbolicPlane.Profiles
open scoped ContDiff

/-- The properness part of Proposition 4.1, for any frequency and the same family (3.6). -/
theorem perturbed_proper_of_expansion {s : Seed} {twist c ε : ℝ} {E : Frame}
    {A : Approximation} {L N : ℕ} (hN : 1 ≤ N) (hc : 0 < c) (hε : 0 ≤ ε)
    (hX : Expansion s twist c E A L N) (hb : Bounds s c A L)
    {H : Surface} (hH : ContDiff ℝ 1 H) (htol : Tolerated ε H) :
    IsProperMap (A.F L N + H) := by
  apply proper_of_bounded_displacement (A.F L N) _ (proper_of_expansion hN hc hX hb)
    (hX.smooth.continuous.add hH.continuous) ε
  intro p
  simp only [add_sub_cancel_left]
  have ha : 1 ≤ Real.cosh p.1 ^ 2 := one_le_pow₀ (Real.one_le_cosh _)
  have he : ε / Real.cosh p.1^2 ≤ ε := div_le_self hε ha
  linarith [htol p, norm_nonneg (partialD 0 H p), norm_nonneg (partialD 1 H p)]

end HyperbolicPlane.Profiles

namespace HyperbolicPlane

/-- The chain-rule estimate (4.4), prior to inserting the two powers of μ furnished by
the inverse tube. Only the two images at p are arguments of the projection. -/
theorem projection_change_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (π : X → Plane) (Z H : Plane → X) (p : Plane)
    (hZ : DifferentiableAt ℝ Z p) (hH : DifferentiableAt ℝ H p)
    (hπ₀ : DifferentiableAt ℝ π (Z p)) (hπ₁ : DifferentiableAt ℝ π (Z p + H p))
    {K₁ K₂ : ℝ} (h₁ : ‖fderiv ℝ π (Z p + H p)‖ ≤ K₁)
    (h₂ : ‖fderiv ℝ π (Z p + H p) - fderiv ℝ π (Z p)‖ ≤ K₂ * ‖H p‖) :
    ‖fderiv ℝ (π ∘ (Z+H) - π ∘ Z) p‖ ≤
      K₁ * ‖fderiv ℝ H p‖ + K₂ * ‖H p‖ * ‖fderiv ℝ Z p‖ := by
  let P := fderiv ℝ π (Z p)
  let Q := fderiv ℝ π (Z p + H p)
  have he : fderiv ℝ (π ∘ (Z+H) - π ∘ Z) p =
      Q.comp (fderiv ℝ H p) + (Q-P).comp (fderiv ℝ Z p) := by
    rw [fderiv_sub (hπ₁.comp p (hZ.add hH)) (hπ₀.comp p hZ),
      fderiv_comp p hπ₁ (hZ.add hH), fderiv_comp p hπ₀ hZ, fderiv_add hZ hH]
    apply ContinuousLinearMap.ext
    intro v
    change Q ((fderiv ℝ Z p) v + (fderiv ℝ H p) v) - P ((fderiv ℝ Z p) v) =
      Q ((fderiv ℝ H p) v) + (Q ((fderiv ℝ Z p) v) - P ((fderiv ℝ Z p) v))
    rw [map_add]
    abel
  rw [he]
  exact (norm_add_le ..).trans (add_le_add
    ((Q.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)))
    (((Q-P).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))))

end HyperbolicPlane
