import HyperbolicSpace.Definitions
import Manuscript.SeriesInput
import Manuscript.GraphInput

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The planar seed of §3, with the velocity, integral and target from
`SeriesInput`. Coordinates 0 and 1 denote the manuscript's first two axes. -/

noncomputable section
open scoped NNReal ContDiff RealInnerProductSpace
namespace IndependentApproximation

variable {c : ℝ}

/-- The global inverse first recovers t from the second coordinate and
then solves the affine equation for x. -/
private theorem assemble_baseData (hc : 0 < c)
    (hs : ContDiff ℝ ∞ (Γ c))
    (h₀ : LipschitzWith 1 (fun t => Γ c t 0))
    (r : ℝ → ℝ) (hr : Function.LeftInverse r (fun t => Γ c t 1))
    (hr' : Function.RightInverse r (fun t => Γ c t 1)) (hl : LipschitzWith 2 r) :
    IndependentGraph.BaseData (IndependentGraph.shortPlane (fun t => (Γ c t 0, Γ c t 1)) c) := by
  have hcoord (i : Fin 4) : ContDiff ℝ 1 (fun u : Plane => Γ c u.1 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      ((hs.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp contDiff_fst)
  refine ⟨((hcoord 0).add (contDiff_const.mul contDiff_snd)).prodMk (hcoord 1),
    fun y => (r y.2, c⁻¹ * (y.1 - Γ c (r y.2) 0)), ?_, ?_, ?_⟩
  · rintro ⟨t,x⟩
    change (r (Γ c t 1), c⁻¹ * (Γ c t 0 + c * x - Γ c (r (Γ c t 1)) 0)) = (t,x)
    rw [show r (Γ c t 1) = t from hr t, add_sub_cancel_left, inv_mul_cancel_left₀ hc.ne']
  · rintro ⟨u,v⟩
    change (Γ c (r v) 0 + c * (c⁻¹ * (u - Γ c (r v) 0)), Γ c (r v) 1) = (u,v)
    rw [show Γ c (r v) 1 = v from hr' v, mul_inv_cancel_left₀ hc.ne', add_sub_cancel]
  · have ht : LipschitzWith (2 * 1) (fun y : Plane => r y.2) := hl.comp LipschitzWith.prod_snd
    have hx := LipschitzWith.prod_fst.sub (h₀.comp ht)
    exact ⟨_, ht.prodMk ((c⁻¹ • ContinuousLinearMap.id ℝ ℝ).lipschitz.comp hx)⟩

@[simp] theorem Γ_zero (c : ℝ) : Γ c 0 = 0 := by simp [Γ]

@[simp] theorem Y_zero (c : ℝ) : Y c 0 = basis 1 := by simp [Y, q, ρ]

theorem a_ge_one (t : ℝ) : 1 ≤ a t := Real.one_le_cosh t

theorem a_pos (t : ℝ) : 0 < a t := Real.cosh_pos t

theorem contDiff_a : ContDiff ℝ ∞ a := Real.contDiff_cosh

theorem contDiff_ρ : ContDiff ℝ ∞ ρ := by
  have hs : ContDiff ℝ ∞ (fun t : ℝ => t / 2) := by fun_prop
  rw [show ρ = fun t => Real.sinh (t / 2) / Real.cosh (t / 2) from
    funext fun _ => Real.tanh_eq_sinh_div_cosh _]
  exact (Real.contDiff_sinh.comp hs).div (Real.contDiff_cosh.comp hs)
    (fun t => (Real.cosh_pos _).ne')

theorem ρ_sq_lt_one (t : ℝ) : ρ t ^ 2 < 1 := by
  rw [ρ, Real.tanh_eq_sinh_div_cosh, div_pow, div_lt_one (by positivity), Real.sinh_sq]
  linarith

theorem hasDerivAt_ρ (t : ℝ) : HasDerivAt ρ (1 / (1 + a t)) t := by
  have h := (hasDerivAt_id' t).div_const 2
  have h₂ : 1 + a t = 2 * Real.cosh (t / 2) ^ 2 := by
    unfold a
    nth_rw 1 [← mul_div_cancel₀ t (by norm_num : (2 : ℝ) ≠ 0)]
    rw [Real.cosh_two_mul, Real.sinh_sq]
    ring
  convert ((Real.hasDerivAt_sinh _).comp t h).div
    ((Real.hasDerivAt_cosh _).comp t h) (Real.cosh_pos _).ne' using 1
  · exact funext fun _ => Real.tanh_eq_sinh_div_cosh _
  · simp only [Function.comp_apply, h₂]
    field_simp
    linear_combination -(Real.cosh_sq_sub_sinh_sq (t / 2))

theorem seed_defect_pos (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    0 < a t ^ 2 - c ^ 2 := by
  nlinarith [a_ge_one t]

private theorem q_radicand_ge (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    1 ≤ 1 + (1 - c ^ 2 / a t ^ 2) * ρ t ^ 2 := by
  have h : c ^ 2 / a t ^ 2 < 1 :=
    (div_lt_one (pow_pos (a_pos t) 2)).mpr (sub_pos.mp (seed_defect_pos hc hc1 t))
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h.le) (sq_nonneg _))

private theorem q_radicand_pos (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    0 < 1 + (1 - c ^ 2 / a t ^ 2) * ρ t ^ 2 :=
  zero_lt_one.trans_le (q_radicand_ge hc hc1 t)

theorem contDiff_q (hc : 0 < c) (hc1 : c < 1) : ContDiff ℝ ∞ (q c) := by
  have h : ContDiff ℝ ∞ (fun t => 1 + (1 - c ^ 2 / a t ^ 2) * ρ t ^ 2) :=
    contDiff_const.add ((contDiff_const.sub (contDiff_const.div (contDiff_a.pow 2)
      (fun t => (pow_pos (a_pos t) 2).ne'))).mul (contDiff_ρ.pow 2))
  exact (h.sqrt fun t => (q_radicand_pos hc hc1 t).ne').inv
    (fun t => (Real.sqrt_pos.mpr (q_radicand_pos hc hc1 t)).ne')

theorem q_bounds (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    1 / Real.sqrt 2 ≤ q c t ∧ q c t ≤ 1 := by
  have hpos := Real.sqrt_pos.mpr (q_radicand_pos hc hc1 t)
  have h₂ : 1 + (1 - c ^ 2 / a t ^ 2) * ρ t ^ 2 ≤ 2 := by
    nlinarith [ρ_sq_lt_one t,
      mul_nonneg (div_nonneg (sq_nonneg c) (sq_nonneg (a t))) (sq_nonneg (ρ t))]
  unfold q
  rw [one_div]
  exact ⟨(inv_le_inv₀ (by positivity) hpos).mpr (Real.sqrt_le_sqrt h₂),
    inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt (q_radicand_ge hc hc1 t))⟩

theorem q_pos (hc : 0 < c) (hc1 : c < 1) (t : ℝ) : 0 < q c t :=
  lt_of_lt_of_le (by positivity) (q_bounds hc hc1 t).1

theorem q_sq_lower (hc : 0 < c) (hc1 : c < 1) (t : ℝ) : 1 / 2 ≤ q c t ^ 2 := by
  have h := pow_le_pow_left₀ (by positivity) (q_bounds hc hc1 t).1 2
  simpa [div_pow] using h

theorem contDiff_Y (hc : 0 < c) (hc1 : c < 1) : ContDiff ℝ ∞ (Y c) :=
  (contDiff_q hc hc1).smul ((contDiff_ρ.smul contDiff_const).add contDiff_const)

theorem hasDerivAt_Γ (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    HasDerivAt (Γ c) (Y c t) t := by
  have hy := (contDiff_Y hc hc1).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hy.intervalIntegrable 0 t)
    (hy.stronglyMeasurableAtFilter _ _) hy.continuousAt

theorem deriv_Γ (hc : 0 < c) (hc1 : c < 1) : deriv (Γ c) = Y c :=
  funext fun t => (hasDerivAt_Γ hc hc1 t).deriv

theorem contDiff_Γ (hc : 0 < c) (hc1 : c < 1) : ContDiff ℝ ∞ (Γ c) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun t => (hasDerivAt_Γ hc hc1 t).differentiableAt, ?_⟩
  rw [deriv_Γ hc hc1]
  exact contDiff_Y hc hc1

@[simp] theorem Y_fst (c t : ℝ) : Y c t 0 = q c t * ρ t := by
  simp [Y, basis, EuclideanSpace.single_apply]

@[simp] theorem Y_snd (c t : ℝ) : Y c t 1 = q c t := by
  simp [Y, basis, EuclideanSpace.single_apply]

theorem Y_planar (c t : ℝ) : inCurvePlane (Y c t) := by
  simp [inCurvePlane, Y, basis, EuclideanSpace.single_apply]

theorem hasDerivAt_Γ_coord (hc : 0 < c) (hc1 : c < 1) (t : ℝ) (i : Fin 4) :
    HasDerivAt (fun u => Γ c u i) (Y c t i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_Γ hc hc1 t)

theorem Γ_planar (hc : 0 < c) (hc1 : c < 1) (t : ℝ) : inCurvePlane (Γ c t) := by
  have h (i : Fin 4) (hi : ∀ u, Y c u i = 0) : Γ c t i = 0 := by
    let pr := EuclideanSpace.proj (𝕜 := ℝ) i
    change pr (∫ u in (0 : ℝ)..t, Y c u) = 0
    rw [← pr.intervalIntegral_comp_comm ((contDiff_Y hc hc1).continuous.intervalIntegrable ..)]
    change (∫ u in (0 : ℝ)..t, Y c u i) = 0
    simp [hi]
  exact ⟨h 2 (fun u => (Y_planar c u).1), h 3 (fun u => (Y_planar c u).2)⟩

theorem Γ_fst_lipschitz (hc : 0 < c) (hc1 : c < 1) :
    LipschitzWith 1 (fun t => Γ c t 0) := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun t => (hasDerivAt_Γ_coord hc hc1 t 0).differentiableAt)
  intro t
  rw [(hasDerivAt_Γ_coord hc hc1 t 0).deriv, Y_fst, ← NNReal.coe_le_coe,
    NNReal.coe_one, coe_nnnorm, Real.norm_eq_abs, abs_mul, abs_of_pos (q_pos hc hc1 t)]
  exact mul_le_one₀ (q_bounds hc hc1 t).2 (abs_nonneg _) (by nlinarith [ρ_sq_lt_one t, sq_abs (ρ t)])

theorem Γ_snd_lower (hc : 0 < c) (hc1 : c < 1) {x y : ℝ} (h : x ≤ y) :
    1 / 2 * (y - x) ≤ Γ c y 1 - Γ c x 1 := by
  refine mul_sub_le_image_sub_of_le_deriv (f := fun u => Γ c u 1)
    (fun t => (hasDerivAt_Γ_coord hc hc1 t 1).differentiableAt) (fun t => ?_) h
  rw [(hasDerivAt_Γ_coord hc hc1 t 1).deriv, Y_snd]
  nlinarith [q_pos hc hc1 t, q_sq_lower hc hc1 t]

/-- Global recovery of t. The lower derivative bound gives both the
two-sided range estimate and the Lipschitz estimate for the inverse. -/
theorem Γ_snd_inverse (hc : 0 < c) (hc1 : c < 1) :
    ∃ r : ℝ → ℝ, Function.LeftInverse r (fun t => Γ c t 1) ∧
      Function.RightInverse r (fun t => Γ c t 1) ∧ LipschitzWith 2 r := by
  let f := fun t => Γ c t 1
  have hf : Continuous f := continuous_iff_continuousAt.mpr
    fun t => (hasDerivAt_Γ_coord hc hc1 t 1).continuousAt
  have hmono : StrictMono f := by
    intro x y h
    change Γ c x 1 < Γ c y 1
    linarith [Γ_snd_lower hc hc1 h.le]
  have hsurj : Function.Surjective f := by
    intro y
    have ha : 0 ≤ 2 * |y| := by positivity
    have h₁ := Γ_snd_lower hc hc1 (neg_nonpos.mpr ha)
    have h₂ := Γ_snd_lower hc hc1 ha
    rw [Γ_zero] at h₁ h₂
    have hy : y ∈ Set.Icc (f (-(2 * |y|))) (f (2 * |y|)) := by
      change Γ c (-(2 * |y|)) 1 ≤ y ∧ y ≤ Γ c (2 * |y|) 1
      change _ ≤ 0 - _ at h₁
      change _ ≤ _ - 0 at h₂
      constructor <;> linarith [neg_le_abs y, le_abs_self y]
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (neg_le_self ha) hf.continuousOn hy
    exact ⟨x, hx⟩
  let r := Function.invFun f
  have hr : Function.RightInverse r f := Function.rightInverse_invFun hsurj
  refine ⟨r, Function.leftInverse_invFun hmono.injective, hr, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  have h (u v : ℝ) : r u - r v ≤ 2 * |u - v| := by
    rcases le_total (r u) (r v) with h | h
    · linarith [abs_nonneg (u-v)]
    · have H : 1 / 2 * (r u - r v) ≤ f (r u) - f (r v) := Γ_snd_lower hc hc1 h
      rw [hr u, hr v] at H
      linarith [le_abs_self (u-v)]
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat, abs_le]
  exact ⟨by linarith [h y x, abs_sub_comm y x], h x y⟩

theorem seed_baseData (hc : 0 < c) (hc1 : c < 1) :
    IndependentGraph.BaseData (IndependentGraph.shortPlane (fun t => (Γ c t 0, Γ c t 1)) c) := by
  obtain ⟨r, hr, hr', hl⟩ := Γ_snd_inverse hc hc1
  exact assemble_baseData hc (contDiff_Γ hc hc1) (Γ_fst_lipschitz hc hc1) r hr hr' hl

/-! ### The shear and the metric defect -/

theorem p_eq (c t : ℝ) : p c t = q c t * ρ t := by
  simp [p, basis, PiLp.inner_apply, EuclideanSpace.single_apply]

theorem contDiff_p (hc : 0 < c) (hc1 : c < 1) : ContDiff ℝ ∞ (p c) := by
  rw [show p c = fun t => q c t * ρ t from funext (p_eq c)]
  exact (contDiff_q hc hc1).mul contDiff_ρ

theorem Y_inner (c t : ℝ) : ⟪Y c t, Y c t⟫ = (q c t * ρ t) ^ 2 + q c t ^ 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_four, (Y_planar c t).1, (Y_planar c t).2, sq]

theorem seed_speed (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    ‖Y c t‖ ^ 2 = 1 + (c * p c t) ^ 2 / a t ^ 2 := by
  have h : q c t ^ 2 * (1 + (1 - c ^ 2 / a t ^ 2) * ρ t ^ 2) = 1 := by
    rw [q, inv_pow, Real.sq_sqrt (q_radicand_pos hc hc1 t).le,
      inv_mul_cancel₀ (q_radicand_pos hc hc1 t).ne']
  rw [← real_inner_self_eq_norm_sq, Y_inner, p_eq]
  linear_combination h

@[simp] theorem β_zero (c : ℝ) : β c 0 = 0 := by simp [β]

theorem hasDerivAt_β (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    HasDerivAt (β c) (c * p c t / a t ^ 2) t := by
  have h : Continuous (fun u => c * p c u / a u ^ 2) :=
    (continuous_const.mul (contDiff_p hc hc1).continuous).div (contDiff_a.continuous.pow 2)
      fun u => (pow_pos (a_pos u) 2).ne'
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem contDiff_β (hc : 0 < c) (hc1 : c < 1) : ContDiff ℝ ∞ (β c) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun t => (hasDerivAt_β hc hc1 t).differentiableAt, ?_⟩
  rw [show deriv (β c) = fun t => c * p c t / a t ^ 2 from
    funext fun t => (hasDerivAt_β hc hc1 t).deriv]
  exact (contDiff_const.mul (contDiff_p hc hc1)).div (contDiff_a.pow 2)
    fun u => (pow_pos (a_pos u) 2).ne'

/-- The coefficients in the target give exactly the sheared Fermi metric. -/
theorem seed_target (hc : 0 < c) (hc1 : c < 1) (u v : Plane) :
    target c 0 0 u * v.1 ^ 2 + 2 * target c 0 1 u * v.1 * v.2 +
        target c 1 1 u * v.2 ^ 2 =
      v.1 ^ 2 + a u.1 ^ 2 * (v.2 + deriv (β c) u.1 * v.1) ^ 2 := by
  have ha := (a_pos u.1).ne'
  simp [target, (hasDerivAt_β hc hc1 u.1).deriv]
  field_simp
  ring

theorem seedMap_project (c : ℝ) (u : Plane) : IndependentGraph.project (seedMap c u) =
    IndependentGraph.shortPlane (fun t => (Γ c t 0, Γ c t 1)) c u := by
  simp [IndependentGraph.project, IndependentGraph.shortPlane, seedMap,
    basis, EuclideanSpace.single_apply]

/-- The image in ℝ⁴ is exactly the first coordinate plane. -/
theorem seedMap_range (hc : 0 < c) (hc1 : c < 1) :
    Set.range (seedMap c) = {v | inCurvePlane v} := by
  have hp (u : Plane) : inCurvePlane (seedMap c u) := by
    simp [seedMap, inCurvePlane, basis, EuclideanSpace.single_apply,
      (Γ_planar hc hc1 u.1).1, (Γ_planar hc hc1 u.1).2]
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    exact hp u
  · intro hv
    change inCurvePlane v at hv
    obtain ⟨_, R, _, hR, _⟩ := seed_baseData hc hc1
    let u := R (IndependentGraph.project v)
    have he : IndependentGraph.project (seedMap c u) = IndependentGraph.project v := by
      rw [seedMap_project]
      exact hR _
    refine ⟨u, ?_⟩
    ext i
    fin_cases i
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
    · exact (hp u).1.trans hv.1.symm
    · exact (hp u).2.trans hv.2.symm

theorem contDiff_seedMap (hc : 0 < c) (hc1 : c < 1) : ContDiff ℝ ∞ (seedMap c) :=
  ((contDiff_Γ hc hc1).comp contDiff_fst).add
    ((contDiff_const.mul contDiff_snd).smul contDiff_const)

theorem seedMap_dt (hc : 0 < c) (hc1 : c < 1) (u : Plane) :
    partialCoord 0 (seedMap c) u = Y c u.1 :=
  ((hasDerivAt_Γ hc hc1 u.1).add_const ((c * u.2) • basis 0)).deriv

theorem seedMap_dx (c : ℝ) (u : Plane) :
    partialCoord 1 (seedMap c) u = c • basis 0 := by
  have h := (((hasDerivAt_id' u.2).const_mul c).smul_const (basis 0)).const_add (Γ c u.1)
  rw [mul_one] at h
  exact h.deriv

private theorem e₁_inner : ⟪basis 0, basis 0⟫ = 1 := by
  simp [basis, PiLp.inner_apply, EuclideanSpace.single_apply]

/-- The sign here agrees with `error` (induced metric minus target).
The surviving coefficient is strictly negative by `seed_defect_pos`. -/
theorem seed_error (hc : 0 < c) (hc1 : c < 1) (i j : Fin 2) (u : Plane) :
    error c (seedMap c) i j u = if i = 1 ∧ j = 1 then c ^ 2 - a u.1 ^ 2 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [error, target, seedMap_dt hc hc1, seedMap_dx, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm (basis 0) (Y c u.1), e₁_inner,
      real_inner_self_eq_norm_sq (Y c u.1), seed_speed hc hc1, p, sq]

/-- The quadratic form of (os-target) has precisely the same defect as
the unsheared affine plane, now evaluated in the new coordinates. -/
theorem seed_defect (hc : 0 < c) (hc1 : c < 1) (u v : Plane) :
    v.1 ^ 2 + a u.1 ^ 2 * (v.2 + deriv (β c) u.1 * v.1) ^ 2 -
      ‖v.1 • partialCoord 0 (seedMap c) u + v.2 • partialCoord 1 (seedMap c) u‖ ^ 2 =
      (a u.1 ^ 2 - c ^ 2) * v.2 ^ 2 := by
  rw [← seed_target hc hc1, ← real_inner_self_eq_norm_sq, inner_add_left,
    inner_add_right, inner_add_right]
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_comm
    (partialCoord 0 (seedMap c) u) (partialCoord 1 (seedMap c) u)]
  have h₀₀ := seed_error hc hc1 0 0 u
  have h₀₁ := seed_error hc hc1 0 1 u
  have h₁₁ := seed_error hc hc1 1 1 u
  simp [error] at h₀₀ h₀₁ h₁₁
  linear_combination -v.1 ^ 2 * h₀₀ - 2 * v.1 * v.2 * h₀₁ - v.2 ^ 2 * h₁₁

/-! ### The projected acceleration and the osculating frame -/

theorem planeDet_smul_right (v w : Space) (r : ℝ) :
    planeDet v (r • w) = r * planeDet v w := by
  simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
  ring

theorem deriv_Y_coord (hc : 0 < c) (hc1 : c < 1) (t : ℝ) (i : Fin 4) :
    deriv (Y c) t i = deriv (fun u => Y c u i) t :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
    (((contDiff_Y hc hc1).differentiable (by simp) t).hasDerivAt)).deriv.symm

theorem deriv_Y_planar (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    inCurvePlane (deriv (Y c) t) := by
  simp [inCurvePlane, deriv_Y_coord hc hc1,
    show (fun u => Y c u 2) = fun _ => 0 from funext fun u => (Y_planar c u).1,
    show (fun u => Y c u 3) = fun _ => 0 from funext fun u => (Y_planar c u).2]

theorem seed_det (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    planeDet (Y c t) (deriv (Y c) t) = -(q c t ^ 2 / (1 + a t)) := by
  have hq := ((contDiff_q hc hc1).differentiable (by simp) t).hasDerivAt
  have hp : HasDerivAt (fun u => Y c u 0)
      (deriv (q c) t * ρ t + q c t * (1 / (1 + a t))) t := by
    simp only [Y_fst]
    exact hq.mul (hasDerivAt_ρ t)
  rw [planeDet, deriv_Y_coord hc hc1 t 0, hp.deriv, deriv_Y_coord hc hc1 t 1]
  simp only [Y_fst, Y_snd]
  ring

/-- Formula (os-frame), including the uniform lower bound at both ends. -/
theorem seed_frame (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    |planeDet (Y c t) (a t • deriv (Y c) t)| = q c t ^ 2 * (a t / (1 + a t)) ∧
    1 / 4 ≤ |planeDet (Y c t) (a t • deriv (Y c) t)| := by
  have ha := a_pos t
  rw [planeDet_smul_right, seed_det hc hc1, abs_mul, abs_of_pos ha, abs_neg, abs_of_nonneg (by positivity)]
  have he : a t * (q c t ^ 2 / (1 + a t)) = q c t ^ 2 * (a t / (1 + a t)) := by ring
  rw [he]
  have h : 1 / 2 ≤ a t / (1 + a t) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [a_ge_one t]
  exact ⟨rfl, by nlinarith [q_sq_lower hc hc1 t]⟩

/-! ### Global results for the curve and plane -/

/-- In its second coordinate as parameter, the curve is the graph of a
strictly convex function. Both derivative formulas hold at every point. -/
theorem Γ_strictly_convex (hc : 0 < c) (hc1 : c < 1) :
    ∃ u : ℝ → ℝ, StrictConvexOn ℝ Set.univ u ∧ ∀ t : ℝ,
      Γ c t 0 = u (Γ c t 1) ∧ deriv u (Γ c t 1) = ρ t ∧
      deriv (deriv u) (Γ c t 1) = deriv ρ t / q c t ∧ 0 < deriv ρ t / q c t := by
  obtain ⟨r, hl, hr, hLip⟩ := Γ_snd_inverse hc hc1
  let u := fun x => Γ c (r x) 0
  have hq (x : ℝ) : HasDerivAt r (q c (r x))⁻¹ x := by
    have h := hasDerivAt_Γ_coord hc hc1 (r x) 1
    rw [Y_snd] at h
    exact HasDerivAt.of_local_left_inverse hLip.continuous.continuousAt h
      (q_pos hc hc1 (r x)).ne' (Filter.Eventually.of_forall hr)
  have hu (x : ℝ) : HasDerivAt u (ρ (r x)) x := by
    have h := (hasDerivAt_Γ_coord hc hc1 (r x) 0).comp x (hq x)
    rw [Y_fst, mul_comm (q c (r x)), mul_assoc, mul_inv_cancel₀ (q_pos hc hc1 _).ne',
      mul_one] at h
    exact h
  have hu₂ (x : ℝ) : deriv (deriv u) x = deriv ρ (r x) / q c (r x) := by
    rw [show deriv u = ρ ∘ r from funext fun y => (hu y).deriv, div_eq_mul_inv,
      (hasDerivAt_ρ (r x)).deriv]
    exact ((hasDerivAt_ρ (r x)).comp x (hq x)).deriv
  have hpos (t : ℝ) : 0 < deriv ρ t / q c t := by
    rw [(hasDerivAt_ρ t).deriv]
    exact div_pos (one_div_pos.mpr (add_pos zero_lt_one (a_pos t))) (q_pos hc hc1 t)
  refine ⟨u, strictConvexOn_univ_of_deriv2_pos
    (continuous_iff_continuousAt.mpr (fun x => (hu x).continuousAt)) ?_, ?_⟩
  · intro x
    change 0 < deriv (deriv u) x
    rw [hu₂]
    exact hpos _
  · intro t
    rw [(hu _).deriv, hu₂, show r (Γ c t 1) = t from hl t]
    exact ⟨by simp [u, show r (Γ c t 1) = t from hl t], rfl, rfl, hpos _⟩

theorem seed_forward_Lipschitz (hc : 0 < c) (hc1 : c < 1) :
    ∃ K : ℝ≥0, LipschitzWith K (IndependentGraph.shortPlane (fun t => (Γ c t 0, Γ c t 1)) c) := by
  have h : LipschitzWith 1 (fun t => Γ c t 1) := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun t => (hasDerivAt_Γ_coord hc hc1 t 1).differentiableAt)
    intro t
    rw [(hasDerivAt_Γ_coord hc hc1 t 1).deriv, Y_snd, ← NNReal.coe_le_coe,
      NNReal.coe_one, coe_nnnorm, Real.norm_eq_abs, abs_of_pos (q_pos hc hc1 t)]
    exact (q_bounds hc hc1 t).2
  have ht : LipschitzWith 1 (Prod.fst : Plane → ℝ) := LipschitzWith.prod_fst
  have hx : LipschitzWith 1 (Prod.snd : Plane → ℝ) := LipschitzWith.prod_snd
  have hu := ((Γ_fst_lipschitz hc hc1).comp ht).add ((c • ContinuousLinearMap.id ℝ ℝ).lipschitz.comp hx)
  exact ⟨_, hu.prodMk (h.comp ht)⟩

/-- In the Euclidean norm (the 2-sum on both pairs of coordinates),
the projected seed is a globally bi-Lipschitz bijection. -/
theorem seed_euclidean (hc : 0 < c) (hc1 : c < 1) :
    let B := fun u : WithLp 2 Plane => WithLp.toLp 2 (IndependentGraph.project (seedMap c u.ofLp))
    ∃ (R : WithLp 2 Plane → WithLp 2 Plane) (K K' : ℝ≥0),
      Function.LeftInverse R B ∧ Function.RightInverse R B ∧
      LipschitzWith K B ∧ LipschitzWith K' R := by
  simp only [seedMap_project]
  obtain ⟨_, R, hL, hR, K', hK'⟩ := seed_baseData hc hc1
  obtain ⟨K, hK⟩ := seed_forward_Lipschitz hc hc1
  have hto := WithLp.prod_lipschitzWith_toLp 2 ℝ ℝ
  have hof := WithLp.prod_lipschitzWith_ofLp 2 ℝ ℝ
  exact ⟨fun u => WithLp.toLp 2 (R u.ofLp), _, _,
    fun u => congrArg (WithLp.toLp 2) (hL u.ofLp),
    fun u => congrArg (WithLp.toLp 2) (hR u.ofLp),
    hto.comp (hK.comp hof), hto.comp (hK'.comp hof)⟩

theorem seed_speed_bounds (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    1 ≤ ‖Y c t‖ ∧ ‖Y c t‖ ≤ 2 := by
  have hq : q c t ^ 2 ≤ 1 := by nlinarith [q_pos hc hc1 t, (q_bounds hc hc1 t).2]
  have hp : (q c t * ρ t) ^ 2 ≤ 1 := by
    rw [mul_pow]
    exact mul_le_one₀ hq (sq_nonneg _) (ρ_sq_lt_one t).le
  constructor
  · nlinarith [norm_nonneg (Y c t), seed_speed hc hc1 t,
      div_nonneg (sq_nonneg (c * p c t)) (sq_nonneg (a t))]
  · nlinarith [real_inner_self_eq_norm_sq (Y c t), Y_inner c t]

theorem seed_curvature_frame (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    |planeDet (Y c t) (a t • deriv (Y c) t)| =
        a t * |planeDet (deriv (Γ c) t) (deriv (deriv (Γ c)) t)| ∧
    a t * |planeDet (deriv (Γ c) t) (deriv (deriv (Γ c)) t)| =
        a t * ‖deriv (Γ c) t‖ ^ 3 * |planeCurvature (Γ c) t| := by
  have ha := a_pos t
  have hy : 0 < ‖Y c t‖ := zero_lt_one.trans_le (seed_speed_bounds hc hc1 t).1
  rw [planeCurvature, deriv_Γ hc hc1]
  constructor
  · rw [planeDet_smul_right, abs_mul, abs_of_pos ha]
  · rw [abs_div, abs_of_pos (pow_pos hy 3)]
    field_simp

/-- The positive absolute curvature is comparable to a⁻¹ globally. -/
theorem seed_curvature_bounds (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    1 / 32 * (a t)⁻¹ ≤ |planeCurvature (Γ c) t| ∧
      |planeCurvature (Γ c) t| ≤ (a t)⁻¹ := by
  have ha := a_pos t
  obtain ⟨he, hlo⟩ := seed_frame hc hc1 t
  have hhi : |planeDet (Y c t) (a t • deriv (Y c) t)| ≤ 1 := by
    rw [he]
    refine mul_le_one₀ ?_ (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
    nlinarith [q_pos hc hc1 t, (q_bounds hc hc1 t).2]
  obtain ⟨hf, hf'⟩ := seed_curvature_frame hc hc1 t
  rw [hf, hf', deriv_Γ hc hc1] at hlo hhi
  obtain ⟨hy₁, hy₂⟩ := seed_speed_bounds hc hc1 t
  have hm := mul_nonneg ha.le (abs_nonneg (planeCurvature (Γ c) t))
  have hl := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one hy₁ 3) hm
  have hu := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hy₂ 3) hm
  constructor
  · rw [← div_eq_mul_inv, div_le_iff₀ ha]
    linarith
  · rw [← one_div, le_div_iff₀ ha]
    linarith

/-! ### The unsheared comparison plane -/

theorem straight_defect (c : ℝ) (u v : Plane) :
    v.1 ^ 2 + a u.1 ^ 2 * v.2 ^ 2 -
      ‖v.1 • partialCoord 0 (straightMap c) u + v.2 • partialCoord 1 (straightMap c) u‖ ^ 2 =
      (a u.1 ^ 2 - c ^ 2) * v.2 ^ 2 := by
  have ht : partialCoord 0 (straightMap c) u = basis 1 := by
    have h := ((hasDerivAt_id' u.1).smul_const (basis 1)).const_add ((c * u.2) • basis 0)
    rw [one_smul] at h
    exact h.deriv
  have hx : partialCoord 1 (straightMap c) u = c • basis 0 := by
    have h := (((hasDerivAt_id' u.2).const_mul c).smul_const (basis 0)).add_const (u.1 • basis 1)
    rw [mul_one] at h
    exact h.deriv
  rw [ht, hx, ← real_inner_self_eq_norm_sq]
  simp [PiLp.inner_apply, Fin.sum_univ_four, basis, EuclideanSpace.single_apply]
  ring

end IndependentApproximation
