import HyperbolicSpace.Warp
import HyperbolicSpace.Unshear

/-! Reflection, angular descent and the exact metric in the original
coordinates of the warped annulus. -/

noncomputable section
open Set
open scoped ContDiff Real Matrix

namespace HyperbolicSpace.Warp
open Annulus Ribbon Blocks

theorem adjust_equivariant (B δ : ℝ) (t : Param) : IsEquivariant (adjust B δ t) := by
  rintro ⟨u,θ⟩ i
  have he : adjust B δ t (u,-θ) = reflect4 (adjust B δ t (u,θ)) := by
    simp only [adjust, gamma_neg, binormal_neg, reflect4_join4, reflect_add, reflect_smul]
  change adjust B δ t (u,-θ) i = reflectionSign i * adjust B δ t (u,θ) i
  rw [he]
  fin_cases i <;> simp [reflect4, reflectionSign]

theorem adjust_periodic (B δ : ℝ) (t : Param) : IsPeriodic (adjust B δ t) := by
  intro u θ
  simp only [adjust, gamma_periodic (path t u) θ, binormal_periodic (path t u) θ]

theorem target_invariant (B δ : ℝ) (t : Param) : IsInvariant (target B δ t) := by
  intro p i
  have hs : ContDiff ℝ ∞ (phase δ t) := contDiff_angle δ (path_smooth t)
  have he : ∀ q, phase δ t (Annulus.reflect q) = -1 * phase δ t q := by
    rintro ⟨u,θ⟩
    rw [neg_one_mul]
    exact angle_neg δ (path t) u θ
  have hfst : (Annulus.reflect p).1 = p.1 := rfl
  fin_cases i <;> simp [target, hfst, du_reflect hs he p, da_reflect hs he p]

/-- The phase increases by one full turn, hence its differential is periodic. -/
theorem phase_deriv_turn (δ : ℝ) (t : Param) (p : Plane) :
    fderiv ℝ (phase δ t) (turn p) = fderiv ℝ (phase δ t) p := by
  let s : Plane := (0, 2*π)
  have hs (x : Plane) : x + s = turn x := by ext <;> simp [s, turn]
  have he : (fun x => phase δ t (x + s)) = (fun x => phase δ t x + 2*π) := by
    funext x
    rw [hs]
    exact angle_shift δ (path t) x.1 x.2
  rw [← hs, ← fderiv_comp_add_right, he, fderiv_add_const]

theorem target_periodic (B δ : ℝ) (t : Param) (i : Fin 3) :
    IsPeriodic (target B δ t i) := by
  intro u θ
  change target B δ t i (turn (u,θ)) = target B δ t i (u,θ)
  have hfst : (turn (u,θ)).1 = u := rfl
  fin_cases i <;> simp [target, du, da, hfst, phase_deriv_turn]

/-- A symmetric, periodic initial map with the correct metric on both
collars gives admissible data for the relative correction. -/
theorem compatible (B δ : ℝ) (t : Param) (hs : ContDiff ℝ ∞ (initial δ t + adjust B δ t))
    (hv : Vanishes (collars t) (target B δ t - Annulus.metric (initial δ t + adjust B δ t))) :
    IsOpen (collars t) ∧ IsEquivariant (initial δ t + adjust B δ t) ∧
    IsPeriodic (initial δ t + adjust B δ t) ∧
    Compatible (collars t) (target B δ t - Annulus.metric (initial δ t + adjust B δ t)) := by
  have he : IsEquivariant (initial δ t + adjust B δ t) :=
    (slow_equivariant δ (path t)).add (adjust_equivariant B δ t)
  have hp : IsPeriodic (initial δ t + adjust B δ t) :=
    (slow_periodic δ (path t)).add (adjust_periodic B δ t)
  refine ⟨isOpen_Ioo.union isOpen_Ioo, he, hp, ⟨?_, ?_, hv⟩⟩
  · intro p i
    simp only [Pi.sub_apply, target_invariant B δ t p i, metric_invariant hs he p i, mul_sub]
  · exact fun i u θ => congrArg₂ (· - ·) (target_periodic B δ t i u θ)
      (metric_periodic hp i u θ)

/-- Restore the diagonal warped metric, including both endpoints. -/
theorem unshear_metric (B δ : ℝ) (t : Param) (hU : 0 < width t)
    (hd : ∀ p, 1/2 ≤ da (phase δ t) p) (F : Surface) (hf : ContDiff ℝ ∞ F)
    (he : Annulus.metric F = target B δ t) :
    ∀ p : Plane, p.1 ∈ Icc 0 (width t) → ∀ x y,
      fderiv ℝ (F ∘ unshear (phase δ t)) p x ⬝ᵥ fderiv ℝ (F ∘ unshear (phase δ t)) p y =
        (1 - B*t.2^2*Real.exp (2*t.2*p.1))*x.1*y.1 + Real.exp (2*t.2*p.1)*x.2*y.2 := by
  refine metric_unshear_on (Θ := phase δ t)
    (a := fun u => 1 - B*t.2^2*Real.exp (2*t.2*u))
    (b := fun u => Real.exp (2*t.2*u)) (s := Icc 0 (width t))
    (contDiff_angle δ (path_smooth t)) hd hf ?_
  intro p hp x y
  have hu : p.1 ∈ Icc (-1) (width t + 1) :=
    ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hw : w t p.1 ^ 2 = Real.exp (2*t.2*p.1) := by
    rw [w, exponent_eq hu hU, sq, ← Real.exp_add]
    congr 1
    ring
  have huu := congrFun (congrFun he 0) p
  have hua := congrFun (congrFun he 1) p
  have haa := congrFun (congrFun he 2) p
  simp [Annulus.metric, target, hw] at huu hua haa
  simp only [fderiv_decompose, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm (da F p) (du F p), huu, hua, haa]
  ring

end HyperbolicSpace.Warp
