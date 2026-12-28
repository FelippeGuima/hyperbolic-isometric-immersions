import HyperbolicSpace.Definitions
import HyperbolicSpace.Curves

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Section 9. The rectifying ruling and a common width for the entire family. -/

noncomputable section
open scoped ContDiff Real Matrix

namespace HyperbolicSpace.Ribbon

theorem tangent_dot_binormal (l t : ℝ) : tangent l t ⬝ᵥ binormal l t = 0 := by
  simp [binormal, dotProduct_smul]

theorem accel_dot_binormal (l t : ℝ) : accel l t ⬝ᵥ binormal l t = 0 := by
  simp [binormal, dotProduct_smul]

theorem unit_binormal (l t : ℝ) : binormal l t ⬝ᵥ binormal l t = 1 := by
  rw [binormal, smul_dotProduct, dotProduct_smul, cross_dot_cross, tangent_dot_accel,
    unit_speed, ← curvature_sq, zero_mul, sub_zero, one_mul, smul_eq_mul, smul_eq_mul]
  have hc := curvature_pos l t
  field_simp

section Smooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiating in the second variable preserves joint smoothness. -/
theorem smooth_angle_deriv {f : ℝ → ℝ → E}
    (hf : ContDiff ℝ ∞ (fun x : ℝ × ℝ => f x.1 x.2)) :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ => deriv (f x.1) x.2) := by
  have he : (fun x : ℝ × ℝ => deriv (f x.1) x.2) =
      fun x => fderiv ℝ (fun y : ℝ × ℝ => f y.1 y.2) x (0, 1) := by
    funext x
    exact ((hf.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt x.2
      ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))).deriv
  rw [he]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem smooth_slice {f : ℝ → ℝ → E}
    (hf : ContDiff ℝ ∞ (fun x : ℝ × ℝ => f x.1 x.2)) (l : ℝ) :
    ContDiff ℝ ∞ (f l) :=
  hf.comp (contDiff_const (c := l) |>.prodMk contDiff_id)

theorem smooth_dot {f g : E → V3}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => f x ⬝ᵥ g x) := by
  unfold dotProduct
  exact ContDiff.sum fun i _ => (contDiff_pi.mp hf i).mul (contDiff_pi.mp hg i)

theorem smooth_cross {f g : E → V3}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => f x ⨯₃ g x) := by
  have hp (i j : Fin 3) := (contDiff_pi.mp hf i).mul (contDiff_pi.mp hg j)
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (hp 1 2).sub (hp 2 1)
  · exact (hp 2 0).sub (hp 0 2)
  · exact (hp 0 1).sub (hp 1 0)

end Smooth

theorem contDiff_binormal : ContDiff ℝ ∞ (fun x : ℝ × ℝ => binormal x.1 x.2) :=
  (contDiff_curvature.inv fun x => (curvature_pos x.1 x.2).ne').smul
    (smooth_cross contDiff_tangent contDiff_accel)

theorem contDiff_pitch : ContDiff ℝ ∞ (fun x : ℝ × ℝ => pitch x.1 x.2) :=
  (smooth_dot (smooth_angle_deriv (f := binormal) contDiff_binormal) contDiff_accel).neg.div
    (smooth_dot contDiff_accel contDiff_accel)
    (fun x => (zero_lt_one.trans_le (one_le_accel_sq x.1 x.2)).ne')

theorem contDiff_ruling : ContDiff ℝ ∞ (fun x : ℝ × ℝ => ruling x.1 x.2) :=
  contDiff_binormal.add (contDiff_pitch.smul contDiff_tangent)

theorem hasDerivAt_pitch (l t : ℝ) : HasDerivAt (pitch l) (deriv (pitch l) t) t :=
  ((smooth_slice (f := pitch) contDiff_pitch l).differentiable (by simp) t).hasDerivAt

private theorem binormal_derivative (l t : ℝ) :
    HasDerivAt (binormal l) (deriv (binormal l) t) t :=
  ((smooth_slice (f := binormal) contDiff_binormal l).differentiable (by simp) t).hasDerivAt

theorem hasDerivAt_dot {x : ℝ} {f g : ℝ → V3} {u v : V3}
    (hf : HasDerivAt f u x) (hg : HasDerivAt g v x) :
    HasDerivAt (fun t => f t ⬝ᵥ g t) (u ⬝ᵥ g x + f x ⬝ᵥ v) x := by
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp hf i).mul (hasDerivAt_pi.mp hg i)

theorem deriv_binormal_dot_self (l t : ℝ) :
    deriv (binormal l) t ⬝ᵥ binormal l t = 0 := by
  have hd := hasDerivAt_dot (binormal_derivative l t) (binormal_derivative l t)
  simp only [unit_binormal, dotProduct_comm (binormal l t)] at hd
  have he := hd.unique (hasDerivAt_const t (1 : ℝ))
  linarith

theorem tangent_dot_deriv_binormal (l t : ℝ) :
    tangent l t ⬝ᵥ deriv (binormal l) t = 0 := by
  have hd := hasDerivAt_dot (hasDerivAt_tangent l t) (binormal_derivative l t)
  simp only [tangent_dot_binormal, accel_dot_binormal, zero_add] at hd
  exact hd.unique (hasDerivAt_const t (0 : ℝ))

/-- A vector orthogonal to T and T × A is its projection onto A. -/
private theorem project_accel (T A X : V3) (hT : T ⬝ᵥ T = 1)
    (hA : T ⬝ᵥ A = 0) (hX : T ⬝ᵥ X = 0) (hC : X ⬝ᵥ T ⨯₃ A = 0) :
    (A ⬝ᵥ A) • X = (X ⬝ᵥ A) • A := by
  have he := cross_cross_eq_smul_sub_smul X (T ⨯₃ A) (T ⨯₃ A)
  rw [cross_cross_eq_smul_sub_smul' X T A, hX, zero_smul, sub_zero, map_smul,
    LinearMap.smul_apply, cross_cross_eq_smul_sub_smul' T T A, hA, hT, zero_smul,
    one_smul, zero_sub, smul_neg, hC, zero_smul, zero_sub, cross_dot_cross, hT,
    hA, zero_mul, sub_zero, one_mul, neg_inj] at he
  exact he.symm

theorem deriv_binormal (l t : ℝ) :
    deriv (binormal l) t = (-pitch l t) • accel l t := by
  have hc := deriv_binormal_dot_self l t
  rw [binormal, dotProduct_smul, smul_eq_mul, mul_eq_zero] at hc
  have hx := hc.resolve_left (inv_ne_zero (curvature_pos l t).ne')
  have ha := (zero_lt_one.trans_le (one_le_accel_sq l t)).ne'
  apply (smul_right_inj ha).mp
  rw [project_accel _ _ _ (unit_speed l t) (tangent_dot_accel l t)
      (tangent_dot_deriv_binormal l t) hx, pitch, smul_smul, neg_div, neg_neg,
      mul_div_cancel₀ _ ha]

theorem hasDerivAt_binormal (l t : ℝ) :
    HasDerivAt (binormal l) ((-pitch l t) • accel l t) t :=
  deriv_binormal l t ▸ binormal_derivative l t

/-- The binormal and tangent contributions in the principal normal direction cancel. -/
theorem hasDerivAt_ruling (l t : ℝ) :
    HasDerivAt (ruling l) (deriv (pitch l) t • tangent l t) t := by
  have h := (hasDerivAt_binormal l t).add ((hasDerivAt_pitch l t).smul (hasDerivAt_tangent l t))
  rw [neg_smul, ← add_assoc, neg_add_cancel, zero_add] at h
  exact h

theorem deriv_ruling (l t : ℝ) :
    deriv (ruling l) t = deriv (pitch l) t • tangent l t := (hasDerivAt_ruling l t).deriv

section Symmetry

theorem binormal_periodic (l : ℝ) : Function.Periodic (binormal l) (2 * π) := by
  intro t
  simp only [binormal, curvature_periodic l t, tangent_periodic l t, accel_periodic l t]

theorem pitch_periodic (l : ℝ) : Function.Periodic (pitch l) (2 * π) := by
  intro t
  unfold pitch
  rw [← deriv_comp_add_const, funext (binormal_periodic l), accel_periodic l t]

theorem deriv_pitch_periodic (l : ℝ) : Function.Periodic (deriv (pitch l)) (2 * π) := by
  intro t
  rw [← deriv_comp_add_const, funext (pitch_periodic l)]

theorem ruling_periodic (l : ℝ) : Function.Periodic (ruling l) (2 * π) := by
  intro t
  simp only [ruling, binormal_periodic l t, pitch_periodic l t, tangent_periodic l t]

theorem reflect_add (v w : V3) : reflect (v + w) = reflect v + reflect w := by
  ext i
  fin_cases i <;> simp [reflect, add_comm]

theorem reflect_smul (a : ℝ) (v : V3) : reflect (a • v) = a • reflect v := by
  ext i
  fin_cases i <;> simp [reflect]

theorem reflect_dot (v w : V3) : reflect v ⬝ᵥ reflect w = v ⬝ᵥ w := by
  simp [reflect, dotProduct, Fin.sum_univ_three]

theorem reflect_cross (v w : V3) : (-reflect v) ⨯₃ reflect w = reflect (v ⨯₃ w) := by
  ext i
  fin_cases i <;> simp [reflect, cross_apply]
  ring

theorem binormal_neg (l t : ℝ) : binormal l (-t) = reflect (binormal l t) := by
  rw [binormal, tangent_neg, accel_neg, curvature_neg, reflect_cross, binormal, reflect_smul]

theorem deriv_binormal_neg (l t : ℝ) :
    deriv (binormal l) (-t) = -reflect (deriv (binormal l) t) := by
  have hd := hasDerivAt_pi.mp (binormal_derivative l t)
  have he : HasDerivAt (fun x => binormal l (-x)) (reflect (deriv (binormal l) t)) t := by
    simp_rw [binormal_neg]
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hd 0
    · exact (hd 1).neg
    · exact hd 2
  rw [← he.deriv, deriv_comp_neg, neg_neg]

theorem pitch_neg (l t : ℝ) : pitch l (-t) = -pitch l t := by
  unfold pitch
  rw [deriv_binormal_neg, accel_neg, neg_dotProduct, reflect_dot, reflect_dot, neg_div]

theorem ruling_neg (l t : ℝ) : ruling l (-t) = reflect (ruling l t) := by
  simp only [ruling, binormal_neg, pitch_neg, tangent_neg, reflect_add, reflect_smul,
    neg_smul, smul_neg, neg_neg]

end Symmetry

section Endpoints

theorem binormal_zero (t : ℝ) : binormal 0 t = ![0, 0, 1] := by
  rw [binormal, curvature_zero, tangent_zero, accel_zero, cross_apply]
  ext i
  fin_cases i <;> simp
  linear_combination Real.sin_sq_add_cos_sq t

theorem binormal_pi_div_two (t : ℝ) : binormal (π / 2) t = ![0, 0, -1] := by
  rw [binormal, curvature_pi_div_two, tangent_pi_div_two, accel_pi_div_two, cross_apply]
  ext i
  fin_cases i <;> simp
  linear_combination -Real.sin_sq_add_cos_sq (3 * t)

theorem pitch_zero (t : ℝ) : pitch 0 t = 0 := by
  simp [pitch, show binormal 0 = fun _ => ![0, 0, 1] from funext binormal_zero]

theorem pitch_pi_div_two (t : ℝ) : pitch (π / 2) t = 0 := by
  simp [pitch, show binormal (π / 2) = fun _ => ![0, 0, -1] from funext binormal_pi_div_two]

theorem ruling_zero (t : ℝ) : ruling 0 t = ![0, 0, 1] := by
  simp [ruling, pitch_zero, binormal_zero]

theorem ruling_pi_div_two (t : ℝ) : ruling (π / 2) t = ![0, 0, -1] := by
  simp [ruling, pitch_pi_div_two, binormal_pi_div_two]

end Endpoints

/-- The angular derivative is bounded by the maximum on a compact rectangle. -/
theorem deriv_pitch_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ l ∈ Set.Icc (0 : ℝ) (π / 2), ∀ t : ℝ, |deriv (pitch l) t| ≤ M := by
  have hc := (smooth_angle_deriv (f := pitch) contDiff_pitch).continuous
  have hK : IsCompact (Set.Icc (0 : ℝ) (π / 2) ×ˢ Set.Icc (0 : ℝ) (2 * π)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro l hl t
  obtain ⟨n, hn, _⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos t 0
  rw [zero_add] at hn
  have h := hC (l, t - n • (2 * π)) ⟨hl, Set.Ico_subset_Icc_self hn⟩
  simp only [Real.norm_eq_abs, (deriv_pitch_periodic l).sub_zsmul_eq] at h
  exact h.trans (le_max_right _ _)

/-- One choice of radius works for every curve and every ruling. -/
theorem exists_uniform_radius :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l ∈ Set.Icc (0 : ℝ) (π / 2), ∀ t v : ℝ, |v| ≤ δ →
      1 / 2 ≤ 1 + v * deriv (pitch l) t := by
  obtain ⟨M, hM, hb⟩ := deriv_pitch_bound
  refine ⟨1 / (2 * M), by positivity, ?_⟩
  intro l hl t v hv
  have he : |v * deriv (pitch l) t| ≤ 1 / 2 := by
    rw [abs_mul]
    refine (mul_le_mul hv (hb l hl t) (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  linarith [(abs_le.mp he).1]

end HyperbolicSpace.Ribbon
