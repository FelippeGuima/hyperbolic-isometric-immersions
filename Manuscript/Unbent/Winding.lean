import HyperbolicSpace.Curves

/-! Winding of the endpoint tangents in §9. A continuous deformation of
nonvanishing planar tangents preserves the increment of a logarithm over
one period. Local comparisons use the principal log of a ratio near 1. -/
noncomputable section
open Set Filter Topology
open scoped Real
open HyperbolicSpace.Ribbon
namespace Manuscript.Winding

private abbrev period := 2 * Real.pi
private abbrev arc := Icc (0:ℝ) period

/-- Winding via a continuous lift along one full turn. -/
def HasTurns (f : ℝ → ℂ) (n : ℤ) : Prop :=
  ∃ g : ℝ → ℂ, ContinuousOn g arc ∧ (∀ t ∈ arc, Complex.exp (g t) = f t) ∧
    g period - g 0 = n * (period:ℂ) * Complex.I

private theorem locally_injective_exp : IsLocallyInjective Complex.exp := by
  intro z
  refine ⟨{w | (w-z).im ∈ Ioo (-π) π},
    isOpen_Ioo.preimage (show Continuous (fun w : ℂ => (w-z).im) by fun_prop),?_,?_⟩
  · simp [Real.pi_pos]
  · intro x hx y hy he
    apply sub_left_injective (b := z)
    exact Complex.exp_inj_of_neg_pi_lt_of_le_pi hx.1 hx.2.le hy.1 hy.2.le
      (by rw [Complex.exp_sub,Complex.exp_sub,he])

theorem HasTurns.unique {f : ℝ → ℂ} {m n : ℤ} (hm : HasTurns f m) (hn : HasTurns f n) : m = n := by
  obtain ⟨g,hg,hg',hm⟩ := hm
  obtain ⟨h,hh,hh',hn⟩ := hn
  have hp : 0 < period := by unfold period; positivity
  have he (t : ℝ) (ht : t ∈ arc) : Complex.exp (g t - h t) = 1 := by
    rw [Complex.exp_sub,← show Complex.exp (g t) = Complex.exp (h t) from
      (hg' t ht).trans (hh' t ht).symm,div_self (Complex.exp_ne_zero _)]
  have hc := (T2Space.isSeparatedMap Complex.exp).constOn_of_comp locally_injective_exp
    isPreconnected_Icc (hg.sub hh) (fun t ht s hs => (he t ht).trans (he s hs).symm)
    (right_mem_Icc.mpr hp.le) (left_mem_Icc.mpr hp.le)
  have heq : (m : ℂ) * period * Complex.I = n * period * Complex.I := by
    rw [← hm,← hn]
    change g period - h period = g 0 - h 0 at hc
    linear_combination hc
  have hmn := mul_right_cancel₀ (show (period:ℂ) ≠ 0 by exact_mod_cast hp.ne')
    (mul_right_cancel₀ Complex.I_ne_zero heq)
  exact_mod_cast hmn

private def comparison (f g : ℝ → ℂ) : Prop :=
  ∃ L : ℝ → ℂ, ContinuousOn L arc ∧ L period = L 0 ∧
    ∀ t ∈ arc, g t = Complex.exp (L t) * f t

private theorem comparison.trans {f g h : ℝ → ℂ} (hf : comparison f g) (hg : comparison g h) :
    comparison f h := by
  obtain ⟨L,hL,hp,he⟩ := hf
  obtain ⟨M,hM,hq,hf⟩ := hg
  refine ⟨fun t => M t + L t,hM.add hL,by simp only [hp,hq],fun t ht => ?_⟩
  rw [hf _ ht,he _ ht,Complex.exp_add,mul_assoc]

private theorem comparison.symm {f g : ℝ → ℂ} (hf : comparison f g) : comparison g f := by
  obtain ⟨L,hL,hp,he⟩ := hf
  refine ⟨fun t => -L t,hL.neg,by simp only [hp],fun t ht => ?_⟩
  rw [he _ ht,Complex.exp_neg,inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]

theorem turns_invariant {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (F : X × ℝ → ℂ) (hf : Continuous F) (hz : ∀ z, F z ≠ 0)
    (hp : ∀ x, F (x,period) = F (x,0)) (x y : X) {m : ℤ}
    (hm : HasTurns (fun t => F (x,t)) m) : HasTurns (fun t => F (y,t)) m := by
  let P := fun x y : X => comparison (fun t => F (x,t)) (fun t => F (y,t))
  have hP (x : X) : ∀ᶠ y in 𝓝 x, P x y := by
    let R (z : X × ℝ) := F z / F (x,z.2)
    have hc : Continuous R := hf.div (hf.comp (continuous_const.prodMk continuous_snd))
      (fun z => hz _)
    have ht : ∀ᶠ y in 𝓝 x, ∀ t ∈ arc, R (y,t) ∈ Complex.slitPlane := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually
        (P := fun y t => R (y,t) ∈ Complex.slitPlane) ?_
      intro t _
      exact hc.continuousAt.eventually (Complex.isOpen_slitPlane.eventually_mem
        (by simp [R,div_self (hz (x,t))]))
    filter_upwards [ht] with y hy
    refine ⟨fun t => Complex.log (R (y,t)),
      (hc.comp (continuous_const.prodMk continuous_id')).continuousOn.clog hy,
      by simp [R,hp], fun t ht => ?_⟩
    rw [Complex.exp_log (Complex.slitPlane_ne_zero (hy t ht))]
    exact (div_mul_cancel₀ _ (hz (x,t))).symm
  obtain ⟨L,hL,hp',he⟩ := PreconnectedSpace.induction₂ P hP
    (fun _ _ _ => comparison.trans) (fun _ _ => comparison.symm) x y
  obtain ⟨g,hg,hg',hm⟩ := hm
  refine ⟨fun t => L t + g t,hL.add hg,fun t ht => ?_,?_⟩
  · rw [Complex.exp_add,hg' _ ht,← he _ ht]
  · simp only [hp',add_sub_add_left_eq_sub,hm]

/-- Projection onto the plane of the two endpoint circles. -/
def planar (l t : ℝ) : ℂ := (tangent l t 0 : ℂ) + (tangent l t 1 : ℂ) * Complex.I

theorem first_turn : HasTurns (planar 0) 1 := by
  refine ⟨fun t => Complex.log Complex.I + t * Complex.I,by fun_prop,fun t _ => ?_,?_⟩
  · rw [Complex.exp_add,Complex.exp_log Complex.I_ne_zero,Complex.exp_mul_I]
    simp [planar,tangent_zero]
    linear_combination Complex.sin (t : ℂ) * Complex.I_sq
  · push_cast
    ring

theorem last_turn : HasTurns (planar (π/2)) (-3) := by
  refine ⟨fun t => Complex.log Complex.I + ((↑(-(3*t) : ℝ)) : ℂ) * Complex.I,
    by fun_prop,fun t _ => ?_,?_⟩
  · rw [Complex.exp_add,Complex.exp_log Complex.I_ne_zero,Complex.exp_mul_I]
    simp [planar,tangent_pi_div_two]
    linear_combination -Complex.sin ((3 : ℂ) * t) * Complex.I_sq
  · push_cast
    ring

theorem must_leave_plane {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (F : X × ℝ → ℂ) (hf : Continuous F)
    (hp : ∀ x, Function.Periodic (fun t => F (x,t)) (2*π))
    (x y : X) (h₀ : ∀ t, F (x,t) = planar 0 t) (h₁ : ∀ t, F (y,t) = planar (π/2) t) :
    ∃ z, F z = 0 := by
  by_contra! hz
  have hn := turns_invariant F hf hz (fun s => by simpa using hp s 0) x y
    (m := 1) (by simpa only [h₀] using first_turn)
  simp only [h₁] at hn
  have h := hn.unique last_turn
  norm_num at h

/-- A regular deformation of the two given closed curves must include a
point away from their common plane. Only the tangents need vary continuously. -/
theorem regular_deformation {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (G : X → ℝ → V3) (hd : ∀ x, Differentiable ℝ (G x))
    (hp : ∀ x, Function.Periodic (G x) (2 * π))
    (hr : ∀ x t, deriv (G x) t ≠ 0)
    (hc : Continuous (fun z : X × ℝ => deriv (G z.1) z.2))
    (x y : X) (hx : G x = gamma 0) (hy : G y = gamma (π/2)) :
    ∃ s t, G s t 2 ≠ 0 := by
  let F (z : X × ℝ) := (deriv (G z.1) z.2 0 : ℂ) + (deriv (G z.1) z.2 1 : ℂ) * Complex.I
  have hf : Continuous F :=
    (Complex.continuous_ofReal.comp ((continuous_apply 0).comp hc)).add
      ((Complex.continuous_ofReal.comp ((continuous_apply 1).comp hc)).mul continuous_const)
  have hper (s : X) : Function.Periodic (fun t => F (s,t)) (2 * π) := by
    intro t
    simp only [F,← deriv_comp_add_const,funext (hp s)]
  obtain ⟨⟨s,t⟩,he⟩ := must_leave_plane F hf hper x y
    (fun t => by simp only [F,hx,deriv_gamma,planar])
    (fun t => by simp only [F,hy,deriv_gamma,planar])
  by_contra! h
  apply hr s t
  funext i
  fin_cases i
  · simpa [F] using congrArg Complex.re he
  · simpa [F] using congrArg Complex.im he
  · have h₂ := hasDerivAt_pi.mp (hd s t).hasDerivAt 2
    simp only [h] at h₂
    exact h₂.unique (hasDerivAt_const t (0 : ℝ))

end Manuscript.Winding
