import HyperbolicPlane.Profiles

/-! A global smooth frame of the seed normal planes, parallel for the projected connection. -/

noncomputable section
open scoped ContDiff

namespace HyperbolicPlane.Profiles

private theorem dot_comm' (v w : V 4) : dot v w = dot w v := by simp [dot, mul_comm]

private theorem dot_smul_l (r : ℝ) (v w : V 4) : dot (r • v) w = r * dot v w := by
  simp [dot, Finset.mul_sum, mul_assoc]

private theorem dot_smul_r (v : V 4) (r : ℝ) (w : V 4) : dot v (r • w) = r * dot v w := by
  rw [dot_comm', dot_smul_l, dot_comm' w v]

private theorem dot_add_l (u v w : V 4) : dot (u+v) w = dot u w + dot v w := by
  simp [dot, add_mul, Finset.sum_add_distrib]

private theorem dot_add_r (u v w : V 4) : dot u (v+w) = dot u v + dot u w := by
  rw [dot_comm', dot_add_l, dot_comm' v u, dot_comm' w u]

private theorem dot_sub_l (u v w : V 4) : dot (u-v) w = dot u w - dot v w := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

private theorem dot_sub_r (u v w : V 4) : dot u (v-w) = dot u v - dot u w := by
  rw [dot_comm', dot_sub_l, dot_comm' v u, dot_comm' w u]

private theorem dot_pos_of_component {v : V 4} {i : Fin 4} (hi : v i ≠ 0) : 0 < dot v v := by
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (f := fun k => v k*v k) (fun k _ => mul_self_nonneg _) (Finset.mem_univ i))

private theorem dot_smooth {X Z : ℝ → V 4} (hX : ContDiff ℝ ∞ X) (hZ : ContDiff ℝ ∞ Z) :
    ContDiff ℝ ∞ (fun t => dot (X t) (Z t)) := by
  unfold dot
  exact ContDiff.sum fun i _ => (contDiff_pi.mp hX i).mul (contDiff_pi.mp hZ i)

theorem dot_hasDeriv {X Z : ℝ → V 4} {t : ℝ} {X' Z' : V 4}
    (hX : HasDerivAt X X' t) (hZ : HasDerivAt Z Z' t) :
    HasDerivAt (fun u => dot (X u) (Z u)) (dot X' (Z t) + dot (X t) Z') t := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp hX i).mul (hasDerivAt_pi.mp hZ i)

/-- The root margin on the seed controls the square root uniformly, for every real `c`. -/
theorem seedY_smooth (s : Seed) (c : ℝ) : ContDiff ℝ ∞ (seedY s c) := by
  let p (t : ℝ) := s.p₀ * Real.arctan t
  let R (t : ℝ) := 1 - s.b^2 - (1 - c^2 / Real.cosh t^2) * (p t)^2
  have hp : ContDiff ℝ ∞ p := contDiff_const.mul Real.contDiff_arctan
  have hR : ContDiff ℝ ∞ R := contDiff_const.sub
    ((contDiff_const.sub (contDiff_const.div (Real.contDiff_cosh.pow 2)
      (fun t => pow_ne_zero _ (Real.cosh_pos t).ne'))).mul (hp.pow 2))
  have hRp (t : ℝ) : 0 < R t := by
    obtain ⟨δ, hδ, hmargin⟩ := s.root_margin
    have m : δ ≤ 1 - s.b^2 - (p t)^2 := hmargin t
    dsimp [R]
    nlinarith [mul_nonneg (div_nonneg (sq_nonneg c) (sq_nonneg (Real.cosh t))) (sq_nonneg (p t))]
  have hσ := hR.sqrt fun t => (hRp t).ne'
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact hp
  · exact contDiff_const
  · exact hσ.mul Real.contDiff_cos
  · exact hσ.mul Real.contDiff_sin

private def graphVector (i : Fin 4) (Y C : V 4) : V 4 :=
  ![-Y 1*C i, Y 0*C i - Y i*C 0, if i = 2 then Y 1*C 0 else 0,
    if i = 3 then Y 1*C 0 else 0]

private def unitVector (v : V 4) : V 4 := (Real.sqrt (dot v v))⁻¹ • v

private theorem unitVector_unit (v : V 4) (hv : 0 < dot v v) : dot (unitVector v) (unitVector v) = 1 := by
  rw [unitVector, dot_smul_l, dot_smul_r]
  have hs := Real.sq_sqrt hv.le
  field_simp [(Real.sqrt_pos.mpr hv).ne']
  nlinarith

private theorem unitVector_smooth {X : ℝ → V 4} (hX : ContDiff ℝ ∞ X) (hp : ∀ t, 0 < dot (X t) (X t)) :
    ContDiff ℝ ∞ (fun t => unitVector (X t)) :=
  (((dot_smooth hX hX).sqrt (fun t => (hp t).ne')).inv (fun t => (Real.sqrt_pos.mpr (hp t)).ne')).smul hX

private theorem graphVector_smooth (i : Fin 4) {Y C : ℝ → V 4} (hY : ContDiff ℝ ∞ Y) (hC : ContDiff ℝ ∞ C) :
    ContDiff ℝ ∞ (fun t => graphVector i (Y t) (C t)) := by
  have y := contDiff_pi.mp hY
  have c := contDiff_pi.mp hC
  apply contDiff_pi.mpr
  intro k
  fin_cases k
  · exact (y 1).neg.mul (c i)
  · exact ((y 0).mul (c i)).sub ((y i).mul (c 0))
  · by_cases h : i = 2 <;> simp [graphVector, h] <;> first | exact (y 1).mul (c 0) | exact contDiff_const
  · by_cases h : i = 3 <;> simp [graphVector, h] <;> first | exact (y 1).mul (c 0) | exact contDiff_const

/-- Gram–Schmidt on two global graph vectors supplies a smooth orthonormal frame before transport. -/
private theorem exists_normal_pair (s : Seed) (c : ℝ) :
    ∃ U V : ℝ → V 4, ContDiff ℝ ∞ U ∧ ContDiff ℝ ∞ V ∧ ∀ t,
      dot (U t) (U t) = 1 ∧ dot (U t) (V t) = 0 ∧ dot (V t) (V t) = 1 ∧
      dot (U t) (seedY s c t) = 0 ∧ dot (V t) (seedY s c t) = 0 ∧
      dot (U t) (deriv (seedY s c) t) = 0 ∧ dot (V t) (deriv (seedY s c) t) = 0 := by
  let Y := seedY s c
  let C := deriv Y
  have hY := seedY_smooth s c
  have hC : ContDiff ℝ ∞ C := (contDiff_infty_iff_deriv.mp hY).2
  have hder (t : ℝ) := (hY.differentiable (by simp) t).hasDerivAt
  have hzero (t : ℝ) : C t 1 = 0 := (hasDerivAt_pi.mp (hder t) 1).unique (hasDerivAt_const t s.b)
  have hpos (t : ℝ) : 0 < C t 0 := by
    have h := (hasDerivAt_pi.mp (hder t) 0).unique ((Real.hasDerivAt_arctan t).const_mul s.p₀)
    change C t 0 = _ at h
    rw [h]; exact mul_pos s.p_pos (by positivity)
  let P := fun t => graphVector 2 (Y t) (C t)
  let Q := fun t => graphVector 3 (Y t) (C t)
  have hP : ContDiff ℝ ∞ P := graphVector_smooth 2 hY hC
  have hQ : ContDiff ℝ ∞ Q := graphVector_smooth 3 hY hC
  have hp (t : ℝ) : 0 < dot (P t) (P t) := by
    apply dot_pos_of_component (i := 2)
    exact (mul_pos s.b_range.1 (hpos t)).ne'
  let W := fun t => dot (P t) (P t) • Q t - dot (P t) (Q t) • P t
  have hW : ContDiff ℝ ∞ W := ((dot_smooth hP hP).smul hQ).sub ((dot_smooth hP hQ).smul hP)
  have hw (t : ℝ) : 0 < dot (W t) (W t) := by
    apply dot_pos_of_component (i := 3)
    change dot (P t) (P t) * (s.b * C t 0) - dot (P t) (Q t) * 0 ≠ 0
    rw [mul_zero, sub_zero]
    exact (mul_pos (hp t) (mul_pos s.b_range.1 (hpos t))).ne'
  refine ⟨fun t => unitVector (P t), fun t => unitVector (W t), unitVector_smooth hP hp, unitVector_smooth hW hw, ?_⟩
  intro t
  have hpy : dot (P t) (Y t) = 0 := by simp [P, graphVector, dot, Fin.sum_univ_four]; ring
  have hqy : dot (Q t) (Y t) = 0 := by simp [Q, graphVector, dot, Fin.sum_univ_four]; ring
  have hpc : dot (P t) (C t) = 0 := by simp [P, graphVector, dot, Fin.sum_univ_four, hzero]; ring
  have hqc : dot (Q t) (C t) = 0 := by simp [Q, graphVector, dot, Fin.sum_univ_four, hzero]; ring
  have hpw : dot (P t) (W t) = 0 := by simp [W, dot_sub_r, dot_smul_r, mul_comm]
  exact ⟨unitVector_unit _ (hp t), by simp [unitVector, dot_smul_l, dot_smul_r, hpw],
    unitVector_unit _ (hw t), by change dot (unitVector (P t)) (Y t) = 0; simp [unitVector, dot_smul_l, hpy],
    by change dot (unitVector (W t)) (Y t) = 0; simp [unitVector, W, dot_sub_l, dot_smul_l, hpy, hqy],
    by change dot (unitVector (P t)) (C t) = 0; simp [unitVector, dot_smul_l, hpc],
    by change dot (unitVector (W t)) (C t) = 0; simp [unitVector, W, dot_sub_l, dot_smul_l, hpc, hqc]⟩

private theorem dot_const_deriv {X Z : ℝ → V 4} (hX : ContDiff ℝ ∞ X) (hZ : ContDiff ℝ ∞ Z)
    (r : ℝ) (h : ∀ t, dot (X t) (Z t) = r) (t : ℝ) :
    dot (deriv X t) (Z t) + dot (X t) (deriv Z t) = 0 := by
  have hd := dot_hasDeriv ((hX.differentiable (by simp) t).hasDerivAt)
    ((hZ.differentiable (by simp) t).hasDerivAt)
  rw [show (fun u => dot (X u) (Z u)) = fun _ => r from funext h] at hd
  exact hd.unique (hasDerivAt_const t r)

/-- Rotate a smooth orthonormal normal frame by the primitive of its connection coefficient. -/
theorem exists_parallelFrame (s : Seed) (c : ℝ) : ∃ E : Frame, ParallelFrame s c E := by
  obtain ⟨U,V,hU,hV,h⟩ := exists_normal_pair s c
  let a := fun t => dot (U t) (deriv V t)
  let θ := fun t => ∫ u in (0:ℝ)..t, a u
  have ha : ContDiff ℝ ∞ a := dot_smooth hU (contDiff_infty_iff_deriv.mp hV).2
  have ht (t : ℝ) : HasDerivAt θ (a t) t := intervalIntegral.integral_hasDerivAt_right
    (ha.continuous.intervalIntegrable 0 t) ha.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    ha.continuous.continuousAt
  have hθ : ContDiff ℝ ∞ θ := contDiff_infty_iff_deriv.mpr
    ⟨fun t => (ht t).differentiableAt, (show deriv θ = a from funext fun t => (ht t).deriv) ▸ ha⟩
  let R := fun t => Real.cos (θ t) • U t + Real.sin (θ t) • V t
  let S := fun t => (-Real.sin (θ t)) • U t + Real.cos (θ t) • V t
  let E : Frame := fun t i => if i=0 then R t else S t
  have hR : ContDiff ℝ ∞ R := (hθ.cos.smul hU).add (hθ.sin.smul hV)
  have hS : ContDiff ℝ ∞ S := (hθ.sin.neg.smul hU).add (hθ.cos.smul hV)
  refine ⟨E, (fun i => ?_), ?_⟩
  · fin_cases i <;> simpa [E] using (by first | exact hR | exact hS)
  intro t i j
  obtain ⟨huu,huv,hvv,huy,hvy,huc,hvc⟩ := h t
  have hvu := (dot_comm' (V t) (U t)).trans huv
  have hu' : dot (U t) (deriv U t) = 0 := by
    have eq := dot_const_deriv hU hU 1 (fun u => (h u).1) t
    rw [dot_comm' (deriv U t) (U t)] at eq
    linarith
  have hv' : dot (V t) (deriv V t) = 0 := by
    have eq := dot_const_deriv hV hV 1 (fun u => (h u).2.2.1) t
    rw [dot_comm' (deriv V t) (V t)] at eq
    linarith
  have huv' : dot (U t) (deriv V t) = a t := rfl
  have hvu' : dot (V t) (deriv U t) = -a t := by
    have eq := dot_const_deriv hU hV 0 (fun u => (h u).2.1) t
    rw [dot_comm' (deriv U t) (V t), huv'] at eq
    linarith
  have du := (hU.differentiable (by simp) t).hasDerivAt
  have dv := (hV.differentiable (by simp) t).hasDerivAt
  have dR := (((ht t).cos.fun_smul du).add ((ht t).sin.fun_smul dv)).deriv
  have dS := (((ht t).sin.neg.fun_smul du).add ((ht t).cos.fun_smul dv)).deriv
  change deriv R t = _ at dR
  change deriv S t = _ at dS
  fin_cases i <;> fin_cases j <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [E] <;>
    simp only [dR, dS, R, S, dot_add_l, dot_add_r, dot_smul_l, dot_smul_r,
      huu, huv, hvu, hvv, huy, hvy, huc, hvc, hu', hv', huv', hvu', Pi.neg_apply] <;>
    nlinarith only [Real.sin_sq_add_cos_sq (θ t)]

/-- The frame choices are available simultaneously for all translation speeds. -/
def frameChoice (s : Seed) : FrameChoice s where
  frameAt c := (exists_parallelFrame s c).choose
  parallel c _ _ := (exists_parallelFrame s c).choose_spec

end HyperbolicPlane.Profiles
