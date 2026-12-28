import Manuscript.Planar.Conversion

/-! Transfer of the profile and slow-curve estimates in Proposition 3.1.
The finite-order constants are uniform in the frequency, strip and point. -/

noncomputable section
open scoped ContDiff
open IndependentApproximation (boundedBy Γ Y)
namespace HyperbolicPlane.Profiles.Planar

variable {s : Seed} {c Ω : ℝ} {E : Frame} {A : Approximation} {L : ℕ}

private theorem toSpace_bound {v : V 4} {B : ℝ} (h : ‖v‖ ≤ B) :
    boundedBy (toSpace v) B := by
  intro i
  change |v i| ≤ B
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm v i).trans h

/-- A common positive upper bound for profiles and means through order r. -/
private theorem common_constant (U : ℕ → ℕ → ℝ) (m : ℕ → ℝ)
    (hu : ∀ j h, 0 < U j h) (hm : ∀ j, 0 < m j) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ (∀ j h, j+h ≤ r → U j h ≤ C) ∧ (∀ j, j ≤ r → m j ≤ C) := by
  let I := Finset.range (r+1) ×ˢ Finset.range (r+1)
  let B := fun p : ℕ × ℕ => U p.1 p.2 + m p.1
  have hb (p : ℕ × ℕ) : 0 ≤ B p := (add_pos (hu ..) (hm _)).le
  have hi (j h : ℕ) (hj : j ≤ r) (hh : h ≤ r) : B (j,h) ≤ ∑ p ∈ I, B p :=
    Finset.single_le_sum (fun p _ => hb p)
      (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩)
  refine ⟨1 + ∑ p ∈ I, B p,add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun p _ => hb p),?_,?_⟩
  · intro j h hj
    exact (le_add_of_nonneg_right (hm j).le).trans
      ((hi j h (by omega) (by omega)).trans (le_add_of_nonneg_left zero_le_one))
  · intro j hj
    exact (le_add_of_nonneg_left (hu j 0).le).trans
      ((hi j 0 hj (Nat.zero_le r)).trans (le_add_of_nonneg_left zero_le_one))

/-- Each profile uses a smooth extension in the specified cell. Near the
point of evaluation the sign selecting this cell is constant. -/
theorem profileBounds_of_bounds (hA : ∀ N ≥ 1, Expansion s Ω c E A L N) (hB : Bounds s c A L) :
    IndependentApproximation.profileBounds L (convertExpansion A L) := by
  choose U hu hU using hB.profiles
  choose m hm hM using hB.means
  intro r
  obtain ⟨C,hC,hu',hm'⟩ := common_constant U m hu hm r
  refine ⟨C,hC,?_⟩
  intro N hN b t ht i hi
  have hb := signedCell_belongs ht
  constructor
  · intro j h hj θ
    have hd := (hA N hN).regularU _ i hi (t,θ) hb
    rw [mixed_congr (convert_U_germ A L N i ht θ), mixed_linear toSpace hd]
    apply toSpace_bound
    exact (hU j h N hN _ i hi (t,θ) hb).trans
      (mul_le_mul_of_nonneg_right (hu' j h hj) (pow_nonneg (Real.cosh_pos t).le _))
  · intro j hj
    have hd := (hA N hN).regularM _ i hi t hb
    rw [(convert_m_germ A L N i ht).iteratedDeriv_eq j, iteratedDeriv_linear toSpace hd]
    apply toSpace_bound
    exact (hM j N hN _ i hi t hb).trans
      (mul_le_mul_of_nonneg_right (hm' j hj) (pow_nonneg (Real.cosh_pos t).le _))

theorem gamma_eq (s : Seed) (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    toSpace (gamma s c t) = Γ c t := by
  unfold gamma
  rw [← toSpace.intervalIntegral_comp_comm
    ((seedY_smooth s hc hc1).continuous.intervalIntegrable ..)]
  rfl

/-- The slow displacement and its positive derivatives are estimates
on the global curve, so no selection of strips occurs here. -/
theorem slowBounds_of_bounds (hc : 0 < c) (hc1 : c < 1)
    (hA : ∀ N ≥ 1, Expansion s Ω c E A L N) (hB : Bounds s c A L) :
    IndependentApproximation.slowBounds c (convertExpansion A L) := by
  constructor
  · obtain ⟨C,hC,h⟩ := hB.slowPosition
    refine ⟨C,hC,?_⟩
    intro N hN t
    change boundedBy (toSpace (A.slow L N t) - Γ c t) _
    rw [← gamma_eq s hc hc1, ← map_sub, ← div_eq_mul_inv]
    exact toSpace_bound (h N hN t)
  · intro j
    obtain ⟨C,hC,h⟩ := hB.slowJet j
    refine ⟨C,hC,?_⟩
    intro N hN t
    have hs := (hA N hN).smoothSlow
    let u := fun x => deriv (A.slow L N) x - seedY s c x
    have hu : ContDiff ℝ ∞ u := (contDiff_infty_iff_deriv.mp hs).2.sub (seedY_smooth s hc hc1)
    have heq : (fun x => deriv (convertExpansion A L N).curve x - Y c x) = toSpace ∘ u := by
      funext x
      rw [convert_slow_derivative hs, Function.comp_apply, show u x = deriv (A.slow L N) x - seedY s c x from rfl, map_sub]
      rfl
    rw [heq, iteratedDeriv_linear toSpace hu.contDiffAt, IndependentApproximation.a,
      show (-6:ℤ) = -(6:ℕ) by decide, zpow_neg, zpow_natCast,
      ← div_eq_mul_inv, ← div_eq_mul_inv]
    exact toSpace_bound (h N hN t)

end HyperbolicPlane.Profiles.Planar
