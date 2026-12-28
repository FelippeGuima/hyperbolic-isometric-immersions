import HyperbolicPlane.CollarMeans
import HyperbolicPlane.DifferentialInverse

/-! Smoothness and angular periodicity for the recursive profiles of §3. -/
noncomputable section
open scoped ContDiff Matrix
namespace HyperbolicPlane.Profiles.CollarRecursion

variable {P X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem smooth_dot {n : ℕ} {f g : P → V n} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p => dot (f p) (g p)) :=
  ContDiff.sum fun i _ => (contDiff_pi.mp hf i).mul (contDiff_pi.mp hg i)

private theorem smooth_lift {E : Frame} (hE : ∀ i, ContDiff ℝ ∞ (fun t => E t i))
    {t : P → ℝ} (ht : ContDiff ℝ ∞ t) {v : P → V 2} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun p => liftVec E (t p) (v p)) :=
  ((contDiff_pi.mp hv 0).smul ((hE 0).comp ht)).add ((contDiff_pi.mp hv 1).smul ((hE 1).comp ht))

private theorem smooth_coordinates {E : Frame} (hE : ∀ i, ContDiff ℝ ∞ (fun t => E t i))
    {t : P → ℝ} (ht : ContDiff ℝ ∞ t) {v : P → V 4} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun p => coordinates E (t p) (v p)) :=
  contDiff_pi.mpr fun i => smooth_dot ((hE i).comp ht) hv

private theorem smooth_rotate {t : P → ℝ} (ht : ContDiff ℝ ∞ t) {v : P → V 2} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun p => rotate (t p) (v p)) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (ht.cos.mul (contDiff_pi.mp hv 0)).sub (ht.sin.mul (contDiff_pi.mp hv 1))
  · exact (ht.sin.mul (contDiff_pi.mp hv 0)).add (ht.cos.mul (contDiff_pi.mp hv 1))

private theorem smooth_switch (g : Geometry) : ContDiff ℝ ∞ (switching g.seed g.cell) := by
  cases h : g.cell with
  | center => exact contDiff_const
  | positive n => exact g.seed.χ_smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => t/width - n - 1))
  | negative n => exact g.seed.χ_smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => -t/width - n - 1))

private theorem smooth_projected (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) :
    ContDiff ℝ ∞ (projectedV g) :=
  smooth_lift hg.2.2.2.1.1 contDiff_id (smooth_coordinates hg.2.2.2.1.1 contDiff_id contDiff_const)

private theorem smooth_radius (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) :
    ContDiff ℝ ∞ (radius g) := by
  have hD : ContDiff ℝ ∞ (splitD g) := contDiff_const.sub (smooth_projected g hg)
  exact ((Real.contDiff_cosh.pow 2).sub (smooth_dot hD hD)).sqrt fun t =>
    (Real.sqrt_pos.mp (hg.2.2.2.2 t).1).ne'

private theorem smooth_bias (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) :
    ContDiff ℝ ∞ (bias g) :=
  ((smooth_radius g hg).inv (fun t => (hg.2.2.2.2 t).1.ne')).smul
    (smooth_rotate (contDiff_const.mul contDiff_id)
      (smooth_coordinates hg.2.2.2.1.1 contDiff_id (smooth_projected g hg)))

/-- A periodic profile in the independent coordinates (t,θ), smooth jointly in the two coordinates. -/
structure SmoothProfile (f : Plane → X) : Prop where
  smooth : ContDiff ℝ ∞ f
  periodic : ∀ t : ℝ, Function.Periodic (fun u : ℝ => f (t,u)) (2*Real.pi)

theorem velocity_smoothProfile {g : Geometry} (hg : Admissible g.seed g.speed g.c g.E)
    :
    SmoothProfile (fun p : Plane => velocity g p.1 p.2) := by
  let args := fun (p : Plane) => ((switching g.seed g.cell p.1,bias g p.1),p.2)
  have hargs : ContDiff ℝ ∞ args := (((smooth_switch g).comp contDiff_fst).prodMk
    ((smooth_bias g hg).comp contDiff_fst)).prodMk contDiff_snd
  have hangle : ContDiff ℝ ∞ (fun p : Plane => reparametrized g.seed.amplitude
      (switching g.seed g.cell p.1) (bias g p.1) p.2) := by
    apply contDiffOn_univ.mp
    exact (reparametrized_param_smoothOn_all_switches g.seed.amplitude_gt).comp (f := args) hargs.contDiffOn
      (fun p _ => (hg.2.2.2.2 p.1).2)
  constructor
  · exact ((smooth_radius g hg).comp contDiff_fst).smul (smooth_lift hg.2.2.2.1.1 contDiff_fst
      (smooth_rotate (contDiff_const.mul contDiff_fst) hangle))
  · intro t u; simp only [velocity,reparametrized_periodic _ _ _ u]

theorem SmoothProfile.partial {f : Plane → X} (hf : SmoothProfile f) (i : Fin 2) :
    SmoothProfile (partialD i f) := by
  constructor
  · exact (hf.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  · intro t u
    let s : Plane := (0,2*Real.pi)
    have he : (fun p : Plane => f (p+s)) = f := by
      funext p
      change f (p.1+0,p.2+2*Real.pi) = f p
      simpa using hf.periodic p.1 p.2
    have hd := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := (t,u)) s
    rw [he] at hd
    simpa [partialD,s] using congrArg (fun d : Plane →L[ℝ] X => d (if i = 0 then (1,0) else (0,1))) hd.symm

theorem SmoothProfile.primitive [CompleteSpace X] {f : Plane → X} (hf : SmoothProfile f)
    (hz : ∀ t, mean (fun u => f (t,u)) = 0) :
    SmoothProfile (fun p : Plane => Profiles.primitive (fun u => f (p.1,u)) p.2) := by
  refine ⟨primitive_param_smooth hf.smooth, fun t => primitive_periodic
    (hf.smooth.continuous.comp (continuous_const.prodMk continuous_id)) (hf.periodic t) (hz t)⟩

end HyperbolicPlane.Profiles.CollarRecursion

namespace HyperbolicPlane.Profiles.CollarRecursion

variable {P X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem SmoothProfile.circle {f : Plane → X} (hf : SmoothProfile f) (t : ℝ) :
    CircleData (fun u : ℝ => f (t,u)) :=
  ⟨hf.smooth.continuous.comp (continuous_const.prodMk continuous_id), hf.periodic t⟩

private theorem SmoothProfile.ofTime {f : ℝ → X} (hf : ContDiff ℝ ∞ f) :
    SmoothProfile (fun p : Plane => f p.1) := ⟨hf.comp contDiff_fst, fun _ _ => rfl⟩

private theorem SmoothProfile.add {f g : Plane → X} (hf : SmoothProfile f) (hg : SmoothProfile g) :
    SmoothProfile (fun p => f p + g p) := ⟨hf.smooth.add hg.smooth, fun t => (hf.periodic t).add (hg.periodic t)⟩

private theorem SmoothProfile.sub {f g : Plane → X} (hf : SmoothProfile f) (hg : SmoothProfile g) :
    SmoothProfile (fun p => f p - g p) := ⟨hf.smooth.sub hg.smooth, fun t => (hf.periodic t).sub (hg.periodic t)⟩

private theorem SmoothProfile.neg {f : Plane → X} (hf : SmoothProfile f) :
    SmoothProfile (fun p => -f p) := ⟨hf.smooth.neg, fun t u => congrArg Neg.neg (hf.periodic t u)⟩

private theorem SmoothProfile.smul {r : Plane → ℝ} {f : Plane → X} (hr : SmoothProfile r) (hf : SmoothProfile f) :
    SmoothProfile (fun p => r p • f p) :=
  ⟨hr.smooth.smul hf.smooth, fun t u => congrArg₂ (· • ·) (hr.periodic t u) (hf.periodic t u)⟩

private theorem SmoothProfile.dotP {n : ℕ} {f g : Plane → V n} (hf : SmoothProfile f) (hg : SmoothProfile g) :
    SmoothProfile (fun p => dot (f p) (g p)) :=
  ⟨smooth_dot hf.smooth hg.smooth, fun t u => congrArg₂ dot (hf.periodic t u) (hg.periodic t u)⟩

private theorem SmoothProfile.sumP {α : Type*} (indices : Finset α) (f : α → Plane → X)
    (hf : ∀ i ∈ indices, SmoothProfile (f i)) : SmoothProfile (fun p => ∑ i ∈ indices, f i p) := by
  refine ⟨ContDiff.sum (fun i hi => (hf i hi).smooth), ?_⟩
  intro t u
  exact Finset.sum_congr rfl fun i hi => (hf i hi).periodic t u

private theorem SmoothProfile.divConst {f : Plane → ℝ} (hf : SmoothProfile f) (c : ℝ) :
    SmoothProfile (fun p => f p / c) :=
  ⟨hf.smooth.div_const c, fun t u => congrArg (· / c) (hf.periodic t u)⟩

private theorem SmoothProfile.timeDeriv {f : Plane → X} (hf : SmoothProfile f) :
    SmoothProfile (fun p : Plane => deriv (fun t => f (t,p.2)) p.1) := by
  have he (p : Plane) : deriv (fun t => f (t,p.2)) p.1 = dt f p := by
    have hd := (hf.smooth.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    exact hd.deriv
  convert hf.partial 0 using 1
  exact funext he

private theorem smooth_det₂ {A : P → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ k l, ContDiff ℝ ∞ (fun p => A p k l)) : ContDiff ℝ ∞ (fun p => (A p).det) := by
  simp only [Matrix.det_fin_two]
  exact ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))

private theorem smooth_inv₂ {A : P → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ k l, ContDiff ℝ ∞ (fun p => A p k l)) (hn : ∀ p, (A p).det ≠ 0) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun p => (A p)⁻¹ i j) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  apply ((smooth_det₂ hA).inv hn).mul
  apply smooth_det₂
  intro k l
  by_cases he : k = j
  · subst k; simp only [Matrix.updateRow_self]; exact contDiff_const
  · simpa [Matrix.updateRow_ne he] using hA k l

private theorem smooth_mulVec₂ {A : P → Matrix (Fin 2) (Fin 2) ℝ} {v : P → V 2}
    (hA : ∀ i j, ContDiff ℝ ∞ (fun p => A p i j)) (hv : ∀ i, ContDiff ℝ ∞ (fun p => v p i)) :
    ContDiff ℝ ∞ (fun p => A p *ᵥ v p) :=
  contDiff_pi.mpr fun i => ContDiff.sum (s := Finset.univ) fun j _ => (hA i j).mul (hv j)

private theorem smooth_dual {u v : P → V 4} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hn : ∀ p, (gramPair (u p) (v p)).det ≠ 0) {a b : P → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun p => dualCombination (u p) (v p) (a p) (b p)) := by
  have hM (i j : Fin 2) : ContDiff ℝ ∞ (fun p => gramPair (u p) (v p) i j) := by
    fin_cases i <;> fin_cases j
    · exact smooth_dot hu hu
    · exact smooth_dot hu hv
    · exact smooth_dot hv hu
    · exact smooth_dot hv hv
  have hs (k : Fin 2) : ContDiff ℝ ∞ (fun p => ![a p,b p] k) := by fin_cases k <;> first | exact ha | exact hb
  have hw := smooth_mulVec₂ (A := fun p => (gramPair (u p) (v p))⁻¹) (smooth_inv₂ hM hn) hs
  exact ((contDiff_pi.mp hw 0).smul hu).add ((contDiff_pi.mp hw 1).smul hv)

private theorem seedCurvatureGram_ne (s : Seed) (c t : ℝ) :
    (gramPair (seedY s c t) (deriv (seedY s c) t)).det ≠ 0 := by
  let Y := seedY s c
  let C := deriv Y
  have hder := ((seedY_smooth s c).differentiable (by simp) t).hasDerivAt
  have hz : C t 1 = 0 := (hasDerivAt_pi.mp hder 1).unique (hasDerivAt_const t s.b)
  have hp : 0 < C t 0 := by
    have hc := (hasDerivAt_pi.mp hder 0).unique ((Real.hasDerivAt_arctan t).const_mul s.p₀)
    change C t 0 = _ at hc
    rw [hc]; exact mul_pos s.p_pos (by positivity)
  have hb : Y t 1 = s.b := rfl
  change (gramPair (Y t) (C t)).det ≠ 0
  rw [gramPair_det, hz, hb, mul_zero, zero_sub]
  apply ne_of_gt
  repeat' apply add_pos_of_pos_of_nonneg _ (sq_nonneg _)
  exact sq_pos_of_ne_zero (neg_ne_zero.mpr (mul_ne_zero s.b_range.1.ne' hp.ne'))

structure RegularCoefficients (a : Coefficients) : Prop where
  slow : ∀ i, ContDiff ℝ ∞ (a.m i)
  osc : ∀ i, SmoothProfile (a.U i)

private theorem RegularCoefficients.y {a : Coefficients} (ha : RegularCoefficients a) (i : ℕ) :
    SmoothProfile (Profiles.y a i) := (SmoothProfile.ofTime (ha.slow i)).add ((ha.osc i).partial 0)

private theorem RegularCoefficients.x {a : Coefficients} (ha : RegularCoefficients a) (i : ℕ) :
    SmoothProfile (Profiles.x a i) := (ha.osc (i+1)).partial 1

private theorem RegularCoefficients.tt {a : Coefficients} (ha : RegularCoefficients a) (i : ℕ) :
    SmoothProfile (ttSum a i) := SmoothProfile.sumP _ _ fun j _ => (ha.y j).dotP (ha.y (i-j))

private theorem RegularCoefficients.tx {a : Coefficients} (ha : RegularCoefficients a) (i : ℕ) :
    SmoothProfile (txSum a i) := SmoothProfile.sumP _ _ fun j _ => (ha.y j).dotP (ha.x (i-j))

private theorem RegularCoefficients.xx {a : Coefficients} (ha : RegularCoefficients a) (i : ℕ) :
    SmoothProfile (xxSum a i) := SmoothProfile.sumP _ _ fun j _ => (ha.x j).dotP (ha.x (i-j))

private theorem fullX_regular {g : Geometry} (hg : Admissible g.seed g.speed g.c g.E)
    :
    SmoothProfile (fun p : Plane => fullX g p.1 p.2) :=
  (SmoothProfile.ofTime (f := splitD g) (contDiff_const.sub (smooth_projected g hg))).add
    (velocity_smoothProfile hg)

theorem centered_velocity_mean {g : Geometry} (hg : Admissible g.seed g.speed g.c g.E) (t : ℝ) :
    mean (fun u => velocity g t u - projectedV g t) = 0 := by
  change mean (velocity g t - fun _ => projectedV g t) = 0
  rw [mean_sub ((velocity_smoothProfile hg).circle t).continuous continuous_const,
    mean_velocity_all_switches hg t,mean_const,sub_self]

private theorem start_regular {g : Geometry} (hg : Admissible g.seed g.speed g.c g.E)
    : RegularCoefficients (start g) := by
  refine ⟨fun _ => contDiff_const, fun i => ?_⟩
  by_cases hi : i = 1
  · have hv := velocity_smoothProfile hg
    have hp := SmoothProfile.ofTime (smooth_projected g hg)
    simpa only [start, if_pos hi] using (hv.sub hp).primitive fun t => by
      exact centered_velocity_mean hg t
  · simpa only [start, if_neg hi] using (SmoothProfile.ofTime (f := fun _ => (0 : V 4)) contDiff_const)

private theorem slowSource_regular {g : Geometry} (hg : Admissible g.seed g.speed g.c g.E)
    {a : Coefficients} (ha : RegularCoefficients a) (i : ℕ) :
    SmoothProfile (fun p => dot (fullX g p.1 p.2) (dt (a.U i) p) + txSum a i p) :=
  ((fullX_regular hg).dotP ((ha.osc i).partial 0)).add (ha.tx i)

private theorem withSlow_regular {g : Geometry} (hg : Admissible g.seed g.speed g.c g.E)
    {a : Coefficients} (ha : RegularCoefficients a) (i : ℕ) : RegularCoefficients (withSlow g a i) := by
  refine ⟨fun j => ?_,ha.osc⟩
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self]
    exact smooth_dual (seedY_smooth _ _) contDiff_const
      (fun t => (lt_of_lt_of_le (mul_pos (sq_pos_of_pos g.seed.b_range.1) (sq_pos_of_pos hg.2.1))
        (gramPair_translation_bound g.seed g.c t)).ne')
      ((mean_param_smooth (ha.tt i).smooth).neg.div_const 2)
      (mean_param_smooth (slowSource_regular hg ha i).smooth).neg
  · simpa only [withSlow, Function.update_of_ne hj] using ha.slow j

private theorem projector_regular {g : Geometry} (hg : Admissible g.seed g.speed g.c g.E)
    (i j : Fin 2) :
    SmoothProfile (fun p : Plane => Qnormal g p.1 p.2 i j) := by
  have hv := velocity_smoothProfile hg
  have hc := smooth_coordinates hg.2.2.2.1.1 contDiff_fst hv.smooth
  refine ⟨contDiff_const.sub (((contDiff_pi.mp hc i).mul (contDiff_pi.mp hc j)).div
    (((smooth_radius g hg).comp contDiff_fst).pow 2) (fun p => pow_ne_zero 2 (hg.2.2.2.2 p.1).1.ne')),?_⟩
  intro t u
  simp only [Qnormal, hv.periodic t u]

private def dualMap (v w : V 4) : Plane →L[ℝ] V 4 := LinearMap.toContinuousLinearMap
  { toFun := fun p => dualCombination v w p.1 p.2
    map_add' := by
      intro p q
      have he : ![(p+q).1, (p+q).2] = (![p.1,p.2] : V 2) + ![q.1,q.2] := by
        ext i; fin_cases i <;> rfl
      simp only [dualCombination, he, Matrix.mulVec_add, Pi.add_apply, add_smul]; abel
    map_smul' := by
      intro r p
      have he : ![(r • p).1, (r • p).2] = r • (![p.1,p.2] : V 2) := by ext i; fin_cases i <;> rfl
      simp only [dualCombination, he, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, smul_add, smul_smul] }

private theorem mean_dual_zero (v w : V 4) {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (ha0 : mean a = 0) (hb0 : mean b = 0) : mean (fun u => dualCombination v w (a u) (b u)) = 0 := by
  let f := fun u => (a u,b u)
  have hf : Continuous f := ha.prodMk hb
  have h1 := mean_linear (ContinuousLinearMap.fst ℝ ℝ ℝ) hf
  have h2 := mean_linear (ContinuousLinearMap.snd ℝ ℝ ℝ) hf
  have hz : mean f = 0 := Prod.ext (h1.symm.trans ha0) (h2.symm.trans hb0)
  change mean (fun u => dualMap v w (f u)) = 0
  rw [mean_linear _ hf, hz, map_zero]

private theorem slice_mean_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    mean (fun u => f u - g u) = mean f - mean g := mean_sub hf hg

private theorem centered_half_mean (f : ℝ → ℝ) (hc : Continuous f) :
    mean (fun u => -(f u - mean f)/2) = 0 := by
  let S : ℝ →L[ℝ] ℝ := (-(2:ℝ)⁻¹) • ContinuousLinearMap.id ℝ ℝ
  have e (u : ℝ) : -(f u - mean f)/2 = S (f u - mean f) := by
    change _ = -(2:ℝ)⁻¹ * (f u - mean f); ring
  simp_rw [e]
  rw [mean_linear _ (hc.sub continuous_const), slice_mean_sub hc continuous_const, mean_const,
    sub_self, map_zero]

private theorem centered_step (v w : ℝ → V 4) {H K : Plane → ℝ} {A B : Map4}
    (hH : SmoothProfile H) (hz : ∀ t, mean (fun u => H (t,u)) = 0) (hK : SmoothProfile K)
    (hA : SmoothProfile A) (hAz : ∀ t, mean (fun u => A (t,u)) = 0) (hB : SmoothProfile B)
    (he : ∀ t u, B (t,u) = dualCombination (v t) (w t) (primitive (fun x => H (t,x)) u)
      (deriv (fun s => primitive (fun x => H (s,x)) u) t - (-(K (t,u) - mean (fun x => K (t,x)))/2))) :
    ∀ t, mean (fun u => B (t,u) + primitive (fun x => A (t,x)) u) = 0 := by
  intro t
  let P := fun (p : Plane) => primitive (fun x => H (p.1,x)) p.2
  have hp : SmoothProfile P := hH.primitive hz
  have hp0 (s : ℝ) : mean (fun u => P (s,u)) = 0 := mean_primitive (hH.circle s).continuous
  let d := fun u => deriv (fun s => P (s,u)) t
  let k := fun u => -(K (t,u) - mean (fun x => K (t,x)))/2
  have hd : Continuous d := (hp.timeDeriv.circle t).continuous
  have hk : Continuous k := ((hK.circle t).continuous.sub continuous_const).neg.div_const _
  have hd0 : mean d = 0 := by
    change mean (fun u => deriv (fun s => P (s,u)) t) = 0
    rw [← deriv_mean_time hp.smooth t, funext hp0, deriv_const]
  have hk0 : mean k = 0 := centered_half_mean _ (hK.circle t).continuous
  have hB0 : mean (fun u => B (t,u)) = 0 := by
    simp_rw [he t]
    exact mean_dual_zero _ _ (hp.circle t).continuous (hd.sub hk) (hp0 t)
      (by rw [slice_mean_sub hd hk, hd0, hk0, sub_self])
  rw [mean_add (hB.circle t).continuous ((hA.primitive hAz).circle t).continuous,
    hB0, mean_primitive (hA.circle t).continuous, add_zero]

structure StepProfiles (g : Geometry) (b : Coefficients) (i : ℕ) : Prop where
  mixed : SmoothProfile (h g b i)
  tangent : SmoothProfile (T g b i)
  normal : SmoothProfile (J g b i)

set_option maxHeartbeats 650000 in
/-- Verification of all the angular integral prerequisites for one recursion step. -/
private theorem regular_step {g : Geometry} (hg : Admissible g.seed g.speed g.c g.E)
    {a : Coefficients} (ha : RegularCoefficients a) (i : ℕ) :
    let b := withSlow g a i
    SmoothProfile (nextOscillation g b i) ∧ OscillationData Set.univ g b i ∧
      (∀ t, mean (fun u => nextOscillation g b i (t,u)) = 0) ∧ StepProfiles g b i := by
  let b := withSlow g a i
  have hb : RegularCoefficients b := withSlow_regular hg ha i
  have hX := fullX_regular hg
  have hV := velocity_smoothProfile hg
  have hrad := (smooth_radius g hg).comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Plane → ℝ))
  have hradne (t : ℝ) := (hg.2.2.2.2 t).1.ne'
  have hh : SmoothProfile (h g b i) := ((hX.dotP (hb.y i)).neg).sub (hb.tx i)
  have hzero (t : ℝ) : mean (fun u => h g b i (t,u)) = 0 := updated_h_mean_zero g hg a i t
    (hX.circle t).continuous ((slowSource_regular hg ha i).circle t).continuous
  have hprim := hh.primitive hzero
  have htt := hb.tt (i+1)
  have hk : SmoothProfile (k₀ b i) :=
    ((htt.sub (SmoothProfile.ofTime (mean_param_smooth htt.smooth))).neg).divConst 2
  have hsecond := hprim.timeDeriv.sub hk
  have hT : SmoothProfile (T g b i) := by
    refine ⟨smooth_dual ((seedY_smooth _ _).comp contDiff_fst)
      ((contDiff_infty_iff_deriv.mp (seedY_smooth _ _)).2.comp contDiff_fst)
      (fun p => seedCurvatureGram_ne g.seed g.c p.1) hprim.smooth hsecond.smooth,?_⟩
    intro t u
    exact congrArg₂ (dualCombination (seedY g.seed g.c t) (deriv (seedY g.seed g.c) t))
      (hprim.periodic t u) (hsecond.periodic t u)
  have hq : SmoothProfile (q g b i) := (((hb.xx i).neg).divConst 2).sub (hX.dotP (hT.partial 1))
  have hqrad : SmoothProfile (fun p : Plane => q g b i p / (radius g p.1)^2) :=
    ⟨hq.smooth.div (hrad.pow 2) (fun p => pow_ne_zero 2 (hradne p.1)),
     fun t u => congrArg (· / (radius g t)^2) (hq.periodic t u)⟩
  have hscaled : SmoothProfile (scaled g b i) := hqrad.smul hV
  let M := fun (t : ℝ) (k l : Fin 2) => mean (fun u => Qnormal g t u k l)
  have hQ := projector_regular hg
  have hM (k l : Fin 2) : ContDiff ℝ ∞ (fun t => M t k l) := mean_param_smooth (hQ k l).smooth
  have hinv := smooth_inv₂ hM (fun t => isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (mean_Qnormal_isUnit_all_switches hg t)))
  let w := fun t => (M t : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *ᵥ
    coordinates g.E t (mean (fun u => scaled g b i (t,u)))
  have hw : ContDiff ℝ ∞ w := smooth_mulVec₂ hinv
    (contDiff_pi.mp (smooth_coordinates hg.2.2.2.1.1 contDiff_id (mean_param_smooth hscaled.smooth)))
  have hproj : SmoothProfile (fun p : Plane => liftVec g.E p.1 (Qnormal g p.1 p.2 *ᵥ w p.1)) := by
    refine ⟨smooth_lift hg.2.2.2.1.1 contDiff_fst (smooth_mulVec₂ (fun k l => (hQ k l).smooth)
      (contDiff_pi.mp (hw.comp contDiff_fst))),?_⟩
    intro t u
    have he : Qnormal g t (u+2*Real.pi) = Qnormal g t u := by ext k l; exact (hQ k l).periodic t u
    change liftVec g.E t (Qnormal g t (u+2*Real.pi) *ᵥ w t) = _
    rw [he]
  have hJ : SmoothProfile (J g b i) := hscaled.sub hproj
  have hJzero (t : ℝ) := updated_J_mean_zero g hg b i t (hq.circle t).continuous
  refine ⟨hT.add (hJ.primitive hJzero), ⟨fun t _ => htt.circle t,
    fun t _ => hh.circle t, fun t _ => hzero t, fun t _ => hscaled.circle t,
    fun t _ k l => (hQ k l).circle t, fun t _ => hJ.circle t, fun t _ => hJzero t⟩, ?_, ⟨hh,hT,hJ⟩⟩
  exact centered_step (seedY g.seed g.c) (deriv (seedY g.seed g.c)) hh hzero htt hJ hJzero hT
    (fun _ _ => rfl)

/-- Every step of (3.10)–(3.13) preserves joint smoothness and angular periodicity. -/
theorem coefficients_regular {g : Geometry} (hg : Admissible g.seed g.speed g.c g.E)
    (n : ℕ) :
    RegularCoefficients (coefficients g n) := by
  induction n with
  | zero => exact start_regular hg
  | succ n ih =>
    let b := withSlow g (coefficients g n) (n+1)
    have hb : RegularCoefficients b := withSlow_regular hg ih (n+1)
    refine ⟨hb.slow, fun j => ?_⟩
    change SmoothProfile ((Function.update b.U (n+1+1) (nextOscillation g b (n+1))) j)
    by_cases hj : j = n+1+1
    · subst j
      rw [Function.update_self]
      exact (regular_step hg ih (n+1)).1
    · rw [Function.update_of_ne hj]
      exact hb.osc j

/-- All angular positions in the actual recursion are centered, as required by (3.7). -/
theorem coefficients_mean_zero {g : Geometry} (hg : Admissible g.seed g.speed g.c g.E)
    (n i : ℕ) (t : ℝ) : mean (fun u => (coefficients g n).U i (t,u)) = 0 := by
  induction n with
  | zero =>
    by_cases h : i = 1
    · simp only [coefficients,start,if_pos h]
      exact mean_primitive (((velocity_smoothProfile hg).circle t).continuous.sub continuous_const)
    · simp only [coefficients,start,if_neg h,mean_const]
  | succ n ih =>
    by_cases h : i = n+1+1
    · subst i; simp only [coefficients,Function.update_self]
      exact (regular_step hg (coefficients_regular hg n) (n+1)).2.2.1 t
    · simpa only [coefficients,Function.update_of_ne h] using ih

theorem coefficients_step_profiles {g : Geometry} (hg : Admissible g.seed g.speed g.c g.E)
    (n : ℕ) : StepProfiles g (withSlow g (coefficients g n) (n+1)) (n+1) :=
  (regular_step hg (coefficients_regular hg n) (n+1)).2.2.2

theorem coefficients_levelData {g : Geometry} (hg : Admissible g.seed g.speed g.c g.E)
    (I : Set ℝ) (n : ℕ) :
    LevelData I g n := by
  have ha := coefficients_regular hg n
  have d := (regular_step hg ha (n+1)).2.1
  exact ⟨fun t _ => (ha.tt (n+1)).circle t,
    fun t _ => (slowSource_regular hg ha (n+1)).circle t,
    ⟨fun t _ => d.tt t trivial, fun t _ => d.mixed t trivial, fun t _ => d.mixedMean t trivial,
      fun t _ => d.projected t trivial, fun t _ => d.matrix t trivial,
      fun t _ => d.normal t trivial, fun t _ => d.normalMean t trivial⟩⟩

/-- Equation (3.14) for every degree and truncation on the constant-one collar. -/
theorem coefficients_double_on_collar (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (I : Set ℝ) (hi : IsOpen I) (hc : ∀ t ∈ I, belongs g.cell t ∧ switching g.seed g.cell t = 1)
    (L : ℕ) : CoefficientScaling I (coefficients g L) (coefficients (inCell g .center) L) :=
  coefficients_double g hg I hi hc L fun n _ =>
    coefficients_levelData (g := inCell g .center) hg I n

end HyperbolicPlane.Profiles.CollarRecursion
