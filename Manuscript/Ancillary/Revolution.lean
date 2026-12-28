import HyperbolicSpace.Definitions
import Manuscript.Annulus.StraightEnds

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Circular surfaces of revolution in the introduction to §8. The critical
height is a sharp upper endpoint for smooth open strips of this form.
Analytic continuation prevents changing to the shorter winding period. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff Real
open HyperbolicSpace.Annulus HyperbolicSpace.Blocks HyperbolicSpace.Blocks.Extension
namespace Manuscript.Revolution

open private fderiv_revolution circular_dot sign_sq from HyperbolicSpace.Turn

variable {a t x : ℝ} {H Z : ℝ → ℝ}

theorem critical_gap (ha : 0 < a) : critical a 1 - critical a 0 = Real.log 3 := by
  simp only [critical,pow_zero,pow_one,Real.log_div (by norm_num : (3:ℝ) ≠ 0) ha.ne',
    Real.log_div one_ne_zero ha.ne', Real.log_one]
  ring

theorem radius_rate (a t : ℝ) (k : ℕ) :
    HasDerivAt (fun v => radius a k * Real.exp v) (radius a k * Real.exp t) t :=
  (Real.hasDerivAt_exp t).const_mul _

theorem rate_lt (ha : 0 < a) (k : ℕ) :
    radius a k * Real.exp t < 1 ↔ t < critical a k := by
  rw [critical,Real.lt_log_iff_exp_lt (by positivity),radius]
  field_simp

theorem rate_le (ha : 0 < a) (k : ℕ) :
    radius a k * Real.exp t ≤ 1 ↔ t ≤ critical a k := by
  rw [critical,Real.le_log_iff_exp_le (by positivity),radius]
  field_simp

theorem metric (ha : 0 < a) (k : ℕ) {h z : ℝ}
    (hH : HasDerivAt H h t) (hZ : HasDerivAt Z z t) (x : ℝ) (v w : Plane) :
    fderiv ℝ (revolution a k H Z) (t,x) v ⬝ᵥ fderiv ℝ (revolution a k H Z) (t,x) w =
      ((radius a k * Real.exp t)^2 + h^2 + z^2) * v.1*w.1 +
      Real.exp (2*t) * v.2*w.2 := by
  rw [fderiv_revolution (p := (t,x)) ha k hH hZ,fderiv_revolution (p := (t,x)) ha k hH hZ]
  simp only [dotProduct, Fin.sum_univ_four, Matrix.cons_val]
  rw [circular_dot _ _ _ _ _ _ _ _ _ (sign_sq k) (Real.cos_sq_add_sin_sq _),
    two_mul t,Real.exp_add]
  ring

theorem parallel (ha : 0 < a) (k : ℕ) {h z : ℝ}
    (hH : HasDerivAt H h t) (hZ : HasDerivAt Z z t) (x : ℝ) :
    da (revolution a k H Z) (t,x) ⬝ᵥ da (revolution a k H Z) (t,x) = Real.exp t ^ 2 := by
  rw [da,metric ha k hH hZ,two_mul t,Real.exp_add]
  simp [sq]

theorem meridian_bound (ha : 0 < a) (k : ℕ) {h z : ℝ}
    (hH : HasDerivAt H h t) (hZ : HasDerivAt Z z t)
    (hm : du (revolution a k H Z) (t,x) ⬝ᵥ du (revolution a k H Z) (t,x) = 1) :
    radius a k * Real.exp t ≤ 1 ∧ t ≤ critical a k := by
  rw [du,metric ha k hH hZ] at hm
  simp only [mul_one,mul_zero,add_zero] at hm
  have h : radius a k * Real.exp t ≤ 1 := by nlinarith [sq_nonneg h,sq_nonneg z]
  exact ⟨h,(rate_le ha k).mp h⟩

theorem hits_before_breakdown (ha : 0 < a) (k : ℕ) (t x : ℝ) (ht : t < critical a k) :
    Fits 0 a (Annular.straight 0 a k 0 0) (t,x) := by
  have hp : 0 < radius a k * Real.exp t := by unfold radius; positivity
  have hs : (radius a k * Real.exp t)^2 < 1 := by nlinarith [(rate_lt ha k).mpr ht]
  apply Annular.straight_fits ha
  simp only [coeff,zero_mul,zero_add,two_mul,Real.exp_add]
  exact sub_pos.mpr (by rw [mul_pow, sq (Real.exp t)] at hs; exact hs)

theorem no_meridian_near_critical (ha : 0 < a) (k : ℕ) (x : ℝ) (H Z : ℝ → ℝ) :
    ¬ ∀ᶠ t in 𝓝 (critical a k), DifferentiableAt ℝ H t ∧ DifferentiableAt ℝ Z t ∧
      du (revolution a k H Z) (t,x) ⬝ᵥ du (revolution a k H Z) (t,x) = 1 := by
  intro h
  have hp : ∀ᶠ t in 𝓝[>] (critical a k), critical a k < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hh,hz,hm⟩ := (hp.and (h.filter_mono nhdsWithin_le_nhds)).exists
  exact (not_le.mpr (show critical a k < t from ht))
    (meridian_bound ha k hh.hasDerivAt hz.hasDerivAt hm).2

theorem shorter_period (ha : 0 < a) (t : ℝ) (H Z : ℝ → ℝ) :
    Function.Periodic (fun x => revolution a 1 H Z (t,x)) (2*π*a/3) := by
  intro x
  have he : (x + 2*π*a/3) / radius a 1 = x / radius a 1 + 2*π := by
    unfold radius
    field_simp
  simp only [revolution,circle,he,Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem shorter_fails (ha : 0 < a) (t : ℝ) (H Z : ℝ → ℝ) :
    ¬ Function.Periodic (fun x => revolution a 0 H Z (t,x)) (2*π*a/3) := by
  intro h
  have e := congrFun (h 0) 0
  have ha' : (2*π*a/3) / a = 2*(π/3) := by field_simp
  simp only [revolution,circle,zero_add,pow_zero,radius,div_one,ha',
    Real.cos_two_mul,Real.cos_pi_div_three,zero_div,Real.cos_zero] at e
  have hp := mul_pos ha (Real.exp_pos t)
  norm_num at e
  linarith

/-- Only the meridian slices need to be analytic. -/
theorem period_continuation {I : Set ℝ} {F : Surface} {b d : ℝ}
    (hI : IsPreconnected I) (hb : b ∈ I)
    (hF : ∀ x : ℝ, AnalyticOnNhd ℝ (fun t => F (t,x)) I)
    (hp : ∀ᶠ t in 𝓝 b, Function.Periodic (fun x => F (t,x)) d) :
    ∀ t ∈ I, Function.Periodic (fun x => F (t,x)) d := by
  intro t ht x
  exact (hF (x+d)).eqOn_of_preconnected_of_eventuallyEq (hF x) hI hb
    (hp.mono fun s hs => hs x) ht

theorem no_analytic_transition {I : Set ℝ} {F : Surface} {b c : ℝ}
    {H₀ H₁ Z₀ Z₁ : ℝ → ℝ} (ha : 0 < a)
    (hI : IsPreconnected I) (hb : b ∈ I) (hc : c ∈ I)
    (h₀ : ∀ x, F (b,x) = revolution a 0 H₀ Z₀ (b,x))
    (h₁ : Match c F (revolution a 1 H₁ Z₁)) :
    ¬ AnalyticOnNhd ℝ F (I ×ˢ univ) := by
  intro hF
  have hs (x : ℝ) : AnalyticOnNhd ℝ (fun t => F (t,x)) I := by
    intro t ht
    exact (hF (t,x) ⟨ht,mem_univ _⟩).comp (f := fun u : ℝ => (u,x))
      (analyticAt_id.prod analyticAt_const)
  apply shorter_fails ha b H₀ Z₀
  have h := period_continuation (d := 2*π*a/3) hI hc hs (by
    filter_upwards [h₁] with t ht
    intro x
    exact (ht _).trans ((shorter_period ha t H₁ Z₁ x).trans (ht _).symm)) b hb
  exact fun x => (h₀ _).symm.trans ((h x).trans (h₀ _))

end Manuscript.Revolution
