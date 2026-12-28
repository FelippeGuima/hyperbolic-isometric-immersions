import Manuscript.Relative.Partial
import HyperbolicSpace.Angular

/-! # Uniform bounds for angular primitives

On each parallel the pure radial contribution is an integral over at most one
turn. Each differentiation also contributes one angular evaluation term. -/

noncomputable section
open HyperbolicSpace.Annulus Real
open scoped ContDiff
namespace Manuscript.Relative

private def radial (g : Plane → ℝ) (p : Plane) := fderiv ℝ g p (1,0)
private abbrev first := ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ)
private abbrev second := ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem primitive_derivative {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g) :
    fderiv ℝ (angularPrimitive g) =
      first ∘ angularPrimitive (radial g) + second ∘ g := by
  funext p
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = v.1 • ((1:ℝ),(0:ℝ)) + v.2 • ((0:ℝ),(1:ℝ)) := by ext <;> simp
  conv_lhs => rw [hv, map_add, map_smul, map_smul,
    angularPrimitive_radial hg, angularPrimitive_angular hg]
  change v.1 * angularPrimitive (radial g) p + v.2 * g p =
    angularPrimitive (radial g) p * v.1 + g p * v.2
  ring

private theorem primitive_radial_periodic {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g)
    (hp : ∀ u : ℝ, Function.Periodic (fun θ => angularPrimitive g (u,θ)) (2*π))
    (u : ℝ) : Function.Periodic (fun θ => angularPrimitive (radial g) (u,θ)) (2*π) := by
  have he : (fun p : Plane => angularPrimitive g (p+(0,2*π))) = angularPrimitive g := by
    funext p
    rcases p with ⟨u,θ⟩
    simpa only [Prod.mk_add_mk, add_zero] using
      hp u θ
  intro θ
  have hd := fderiv_comp_add_right (𝕜 := ℝ) (f := angularPrimitive g) (x := (u,θ)) (0,2*π)
  rw [he, Prod.mk_add_mk, add_zero] at hd
  simpa only [angularPrimitive_radial hg, radial] using
    congrArg (fun L : Plane →L[ℝ] ℝ => L (1,0)) hd.symm

private theorem jet_comp_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (hl : ‖L‖ ≤ 1)
    {g : Plane → E} (hg : ContDiff ℝ ∞ g) (j : ℕ) (p : Plane) :
    ‖iteratedFDeriv ℝ j (L ∘ g) p‖ ≤ ‖iteratedFDeriv ℝ j g p‖ := by
  rw [L.iteratedFDeriv_comp_left hg.contDiffAt (WithTop.coe_le_coe.mpr le_top)]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hl)

theorem angular_jet_bound {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g)
    (hp : ∀ u : ℝ, Function.Periodic (fun θ => angularPrimitive g (u,θ)) (2*π))
    (j : ℕ) {u M : ℝ} (hb : ∀ i ≤ j, ∀ θ, ‖iteratedFDeriv ℝ i g (u,θ)‖ ≤ M)
    (θ : ℝ) : ‖iteratedFDeriv ℝ j (angularPrimitive g) (u,θ)‖ ≤ (2*π+j)*M := by
  induction j generalizing g with
  | zero =>
    have hb' (t : ℝ) : ‖g (u,t)‖ ≤ M := by
      simpa only [norm_iteratedFDeriv_zero] using hb 0 le_rfl t
    rw [norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero,mul_comm]
    exact norm_angularPrimitive_le (hp u) hb' θ
  | succ j ih =>
    have hd : ContDiff ℝ ∞ (radial g) :=
      (hg.fderiv_right (by simp)).clm_apply contDiff_const
    have hd' : ∀ i ≤ j, ∀ t, ‖iteratedFDeriv ℝ i (radial g) (u,t)‖ ≤ M := by
      intro i hi t
      refine le_trans ?_ (hb (i+1) (Nat.succ_le_succ hi) t)
      rw [← norm_iteratedFDeriv_fderiv]
      apply jet_comp_le (ContinuousLinearMap.apply ℝ ℝ ((1:ℝ),(0:ℝ))) _
        (hg.fderiv_right (by simp))
      exact (norm_apply_direction (1,0)).trans (by simp [Prod.norm_def])
    have h₁ := first.contDiff.comp (angularPrimitive_smooth hd)
    have h₂ := second.contDiff.comp hg
    have hfirst : ‖first‖ ≤ 1 := by
      rw [first, ContinuousLinearMap.norm_toSpanSingleton]
      exact ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
    have hsecond : ‖second‖ ≤ 1 := by
      rw [second, ContinuousLinearMap.norm_toSpanSingleton]
      exact ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
    rw [← norm_iteratedFDeriv_fderiv, primitive_derivative hg,
      iteratedFDeriv_add_apply (contDiff_infty.mp h₁ j).contDiffAt
        (contDiff_infty.mp h₂ j).contDiffAt]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (jet_comp_le first hfirst (angularPrimitive_smooth hd) j _)
      (jet_comp_le second hsecond hg j _)).trans ?_
    exact (add_le_add (ih hd (primitive_radial_periodic hg hp) hd')
      (hb j (Nat.le_succ j) θ)).trans (by push_cast; exact le_of_eq (by ring))

end Manuscript.Relative
