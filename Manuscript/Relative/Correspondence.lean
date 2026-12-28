import Manuscript.Relative.Normalization

/-! # Reflection laws and the integrating factor in the paper's normalization -/

noncomputable section
open Set Filter Topology HyperbolicSpace.Annulus
open scoped ContDiff
namespace Manuscript.Relative
open private weight_odd denom_even from Manuscript.Relative.LocalInverse
namespace Normalization

variable {J : Surface} {p : Plane} {a b u : ℝ} {h : HyperbolicSpace.Annulus.Tensor}

theorem S_anti (hJ : ContDiff ℝ ∞ J) (he : IsEquivariant J) (hd : (frame J p).det ≠ 0)
    (i j : Fin 2) :
    matrixS J (reflect p) i j = -(sign i * sign j) * matrixS J p i j := by
  change matrixS J (HyperbolicSpace.Annulus.reflect p) i j = _
  fin_cases i <;> fin_cases j <;>
    simp [matrixS,S,sign,coefficient_reflect hJ he hd,reflectionSign]

theorem mu_invariant (hJ : ContDiff ℝ ∞ J) (he : IsEquivariant J)
    (hd : (frame J p).det ≠ 0) (i : Fin 2) :
    μ J (reflect p) i = sign i * μ J p i := by
  fin_cases i <;> simp [μ,sign,weight_odd hJ he hd,denom_even hJ he hd,neg_div]

theorem f_odd_on (hJ : ContDiff ℝ ∞ J) (he : IsEquivariant J)
    (hi : IsInvariant h)
    (hg : ∀ x ∈ strip a b, (frame J x).det ≠ 0 ∧ denominator J x ≠ 0)
    (hu : u ∈ Icc a b) : Function.Odd (fun θ => f J h (u,θ)) := by
  intro θ
  let x := (u,θ)
  change f J h (reflect x) = -f J h x
  have hf : scalarF J h (reflect x) = -scalarF J h x := scalarF_odd_on hJ he hi hg hu θ
  rw [f_eq (hg (reflect x) hu).2,f_eq (hg x hu).2,denom_even hJ he (hg x hu).1,hf,mul_neg]

private theorem even_angular {g : Plane → ℝ}
    (hg : ∀ θ, ContDiffAt ℝ ∞ g (u,θ)) (he : ∀ θ, g (u,-θ) = g (u,θ)) (θ : ℝ) :
    da g (u,-θ) = -da g (u,θ) := by
  have d (t : ℝ) : HasDerivAt (fun z => g (u,z)) (da g (u,t)) t :=
    ((hg t).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt t ((hasDerivAt_const t u).prodMk (hasDerivAt_id' t))
  have hsym : (fun t => g (u,t)) ∘ Neg.neg = fun t => g (u,t) := funext he
  have dh := (d (-θ)).comp θ (hasDerivAt_neg θ)
  change HasDerivAt ((fun t => g (u,t)) ∘ Neg.neg) (da g (u,-θ) * -1) θ at dh
  rw [hsym] at dh
  linarith only [dh.unique (d θ)]

theorem q_odd_on (hJ : ContDiff ℝ ∞ J) (hp : IsPeriodic J) (he : IsEquivariant J)
    (hg : ∀ x ∈ strip a b, (frame J x).det ≠ 0 ∧ denominator J x ≠ 0)
    (hu : u ∈ Icc a b) : Function.Odd (fun θ => q J (u,θ)) := by
  intro θ
  have h₁ := hg (u,-θ) hu
  have h₂ := hg (u,θ) hu
  have hs : scalarQ J (u,-θ) = -scalarQ J (u,θ) := scalarQ_odd_on hJ hp he hg hu θ
  have hd (t : ℝ) : denominator J (u,-t) = denominator J (u,t) := by
    simpa only [reflect] using denom_even hJ he (hg (u,t) hu).1
  change q J (u,-θ) = -q J (u,θ)
  rw [q_eq hJ h₁.1 h₁.2,q_eq hJ h₂.1 h₂.2,hs,hd θ,
    even_angular (g := denominator J) (u := u)
      (fun t => denominator_smoothAt hJ.contDiffAt (hg (u,t) hu).1)
      hd]
  ring

private theorem solve_from_ode {Q F V : Plane → ℝ}
    (hq : Continuous (fun t => Q (u,t))) (hf : Continuous (fun t => F (u,t)))
    (hv : ∀ t, DifferentiableAt ℝ V (u,t))
    (he : ∀ t, da V (u,t) + Q (u,t) * V (u,t) = F (u,t))
    (hz : V (u,0) = 0) (θ : ℝ) :
    V (u,θ) = angularSolve Q F (u,θ) := by
  let I := fun t => angularPrimitive Q (u,t)
  have hI (t : ℝ) : HasDerivAt I (Q (u,t)) t :=
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable ..)
      (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt
  have hV (t : ℝ) : HasDerivAt (fun z => V (u,z)) (da V (u,t)) t :=
    (hv t).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t u).prodMk (hasDerivAt_id' t))
  have hd (t : ℝ) : HasDerivAt (fun s => Real.exp (I s) * V (u,s))
      (Real.exp (I t) * F (u,t)) t := by
    rw [← he t,show Real.exp (I t) * (da V (u,t) + Q (u,t) * V (u,t)) =
      Real.exp (I t) * Q (u,t) * V (u,t) + Real.exp (I t) * da V (u,t) by ring]
    exact (hI t).exp.mul (hV t)
  have hc : Continuous (fun t => Real.exp (I t) * F (u,t)) :=
    (Real.continuous_exp.comp (continuous_iff_continuousAt.mpr fun t =>
      (hI t).continuousAt)).mul hf
  have ha : (∫ s in (0:ℝ)..θ, Real.exp (I s) * F (u,s)) =
      Real.exp (I θ) * V (u,θ) - Real.exp (I 0) * V (u,0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hc.intervalIntegrable ..)
  change V (u,θ) = Real.exp (-I θ) * (∫ s in (0:ℝ)..θ, Real.exp (I s) * F (u,s))
  rw [ha,hz,mul_zero,sub_zero,← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

theorem v_eq (hJ : ContDiff ℝ ∞ J) (hp : IsPeriodic J)
    (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hg : ∀ x ∈ strip a b, (frame J x).det ≠ 0 ∧ denominator J x ≠ 0)
    (hx : p ∈ strip a b) : v J h p = angularSolve (q J) (f J h) p := by
  rcases p with ⟨u,θ⟩
  have hs (t : ℝ) : (frame J (u,t)).det ≠ 0 ∧ denominator J (u,t) ≠ 0 := hg (u,t) hx
  have hd (t : ℝ) := denominator_smoothAt hJ.contDiffAt (hs t).1
  have hq : Continuous (fun t => q J (u,t)) := by
    have he : (fun t => q J (u,t)) =
        (fun x => scalarQ J x - da (denominator J) x / denominator J x) ∘
          (fun t => (u,t)) :=
      funext fun t => q_eq hJ (hs t).1 (hs t).2
    rw [he]
    refine continuous_iff_continuousAt.mpr fun t => ContinuousAt.comp (f := fun z => (u,z)) ?_
      ((continuous_const.prodMk continuous_id).continuousAt)
    exact (scalarQ_smoothAt hJ.contDiffAt (hs t).1 (hs t).2).continuousAt.sub
      ((da_smoothAt (hd t)).continuousAt.div (hd t).continuousAt (hs t).2)
  have hf : Continuous (fun t => f J h (u,t)) := by
    have he : (fun t => f J h (u,t)) = (denominator J * scalarF J h) ∘ (fun t => (u,t)) :=
      funext fun t => f_eq (hs t).2 h
    rw [he]
    refine continuous_iff_continuousAt.mpr fun t => ContinuousAt.comp (f := fun z => (u,z)) ?_
      ((continuous_const.prodMk continuous_id).continuousAt)
    exact ((hd t).mul (scalarF_smoothAt hJ.contDiffAt (fun i => (hh i).contDiffAt)
      (hs t).1 (hs t).2)).continuousAt
  refine solve_from_ode hq hf (fun t => ?_) (fun t =>
    equation hJ hp hh hg (p := (u,t)) hx) ?_ θ
  · exact ((hd t).mul (scalarV_smoothAt_on hJ hp hh hg
      (p := (u,t)) hx)).differentiableAt (by simp)
  · simp [v,scalarV]

end Normalization
end Manuscript.Relative
