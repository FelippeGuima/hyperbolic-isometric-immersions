import HyperbolicSpace.Definitions
import Manuscript.Planar.Data
import HyperbolicPlane.ProjectorModel

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The balanced unit loop and invertibility of its averaged normal projector in §3. -/

noncomputable section
open scoped ContDiff Matrix
open Set Real

namespace HyperbolicPlane.Profiles.Planar

open IndependentApproximation (ψ balanceRoot balanceRoot_contDiff balanceRoot_spec balanceWave
  balanceWave_pos balanceRoot_balanced ψ_periodic integral_sin_ψ)

theorem unitLoop_smooth : ContDiff ℝ ∞ (fun u : Plane => unitLoop u.1 u.2) := by
  have hψ : ContDiff ℝ ∞ (fun u : Plane => ψ balanceRoot u.1 u.2) := by
    have ha : ContDiff ℝ ∞ arctan := Real.contDiff_arctan
    have hl := balanceRoot_contDiff
    unfold ψ
    fun_prop
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact hψ.cos
  · exact hψ.sin

theorem unitLoop_periodic (s : ℝ) : Function.Periodic (unitLoop s) (2*π) := by
  intro θ
  simp only [unitLoop, ψ_periodic balanceRoot s θ]

theorem unitLoop_doubles (θ : ℝ) : unitLoop 1 θ = unitLoop 0 (2*θ) := by
  simp only [unitLoop, balanceRoot_balanced.ψ_doubles]

theorem unitLoop_unit (s θ : ℝ) : dot (unitLoop s θ) (unitLoop s θ) = 1 := by
  simp [unitLoop, dot, Fin.sum_univ_two, ← sq, Real.cos_sq_add_sin_sq]

theorem unitLoop_continuous (s : ℝ) : Continuous (unitLoop s) := by
  have h := unitLoop_smooth.continuous.comp
    (show Continuous (fun θ : ℝ => (s,θ)) by fun_prop)
  exact h

private theorem mean_pair_zero (f g : ℝ → ℝ)
    (hc : Continuous (fun u => (![f u,g u] : V 2))) (hf : mean f = 0) (hg : mean g = 0) :
    mean (fun u => (![f u,g u] : V 2)) = 0 := by
  ext i
  have h := mean_linear (ContinuousLinearMap.proj i : V 2 →L[ℝ] ℝ) hc
  change mean (fun u => ![f u, g u] i) = mean (fun u => (![f u,g u] : V 2)) i at h
  rw [← h]
  fin_cases i
  · simp [hf]
  · simp [hg]

/-- The canonical balance works for every real switch. -/
theorem mean_unitLoop (s : ℝ) : mean (unitLoop s) = 0 := by
  have hc := unitLoop_continuous s
  unfold unitLoop at hc ⊢
  apply mean_pair_zero _ _ hc
  · have hz := (IndependentApproximation.balanceMean_eq_zero_iff balanceRoot s).mp (balanceRoot_spec s).2
    rw [mean, hz, smul_zero]
  · rw [mean, integral_sin_ψ, smul_zero]

private theorem direction_unit (s r u : ℝ) :
    dot (angularDirection s r u) (angularDirection s r u) = 1 := by
  rw [angularDirection, rotate_dot, unitLoop_unit]

private theorem direction_continuous (s r : ℝ) : Continuous (angularDirection s r) := by
  have hw := unitLoop_continuous s
  apply continuous_pi
  intro i
  fin_cases i <;> simp [angularDirection,rotate] <;> fun_prop

/-- At the first angle the unrotated direction is (1,0). At π/3 it has
strictly positive second component. The determinant is unchanged by rotation. -/
theorem angularDirection_det_pos (s r : ℝ) :
    0 < angularDirection s r 0 0 * angularDirection s r (π/3) 1 -
        angularDirection s r 0 1 * angularDirection s r (π/3) 0 := by
  have hs : 0 < sin (ψ balanceRoot s (π/3)) := by
    change 0 < sin (2 * arctan (balanceRoot s * balanceWave s (π/3)))
    have h₁ := (balanceRoot_spec s).1
    have h₂ := balanceWave_pos s
    rw [Real.sin_two_mul, Real.sin_arctan]
    positivity
  have hz : ψ balanceRoot s 0 = 0 := by simp [ψ]
  refine hs.trans_eq ?_
  simp [angularDirection, rotate, unitLoop, hz]
  linear_combination -(sin (ψ balanceRoot s (π/3))) * Real.sin_sq_add_cos_sq r

private theorem test_positive_somewhere (s r : ℝ) {v : V 2} (hv : v ≠ 0) :
    ∃ u ∈ Icc 0 (2*π), 0 < (v 0 * angularDirection s r u 1 - v 1 * angularDirection s r u 0)^2 := by
  let a := angularDirection s r 0
  let b := angularDirection s r (π/3)
  have hd : a 0 * b 1 - a 1 * b 0 ≠ 0 := (angularDirection_det_pos s r).ne'
  by_cases ha : v 0 * a 1 - v 1 * a 0 = 0
  · refine ⟨π/3, ⟨by positivity, by linarith [pi_pos]⟩, sq_pos_of_ne_zero ?_⟩
    intro hb
    change v 0 * b 1 - v 1 * b 0 = 0 at hb
    apply hv
    ext i
    change v i = 0
    refine (mul_eq_zero.mp (show v i * (a 0 * b 1 - a 1 * b 0) = 0 from ?_)).resolve_right hd
    fin_cases i
    · change v 0 * _ = 0
      linear_combination a 0 * hb - b 0 * ha
    · change v 1 * _ = 0
      linear_combination a 1 * hb - b 1 * ha
  · exact ⟨0, ⟨le_rfl, by positivity⟩, sq_pos_of_ne_zero ha⟩

/-- On one slice, the average of the normal projection has positive quadratic form in every
nonzero direction because the angular profile attains a transverse direction in one period. -/
theorem model_mean_positive (s r : ℝ)
     (v : V 2) (hv : v ≠ 0) :
    0 < dot v ((fun i j => mean (fun u => modelProjector s r u i j) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) := by
  let Q : ℝ → Fin 2 → V 2 := modelProjector s r
  let M : Matrix (Fin 2) (Fin 2) ℝ := fun i j => mean (fun u => Q u i j)
  let L : (Fin 2 → V 2) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun T => dot v (T *ᵥ v)
      map_add' := by intro T W; simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      map_smul' := by intro r T; simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring }
  have hangle := direction_continuous s r
  have hc : Continuous Q := continuous_pi fun i => continuous_pi fun j => by
    simp only [Q, modelProjector]
    exact continuous_const.sub (((continuous_apply i).comp hangle).mul ((continuous_apply j).comp hangle))
  have hM : M = mean Q := by
    ext i j
    let P : (Fin 2 → V 2) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj j : V 2 →L[ℝ] ℝ).comp (ContinuousLinearMap.proj i)
    exact mean_linear P hc
  have he (u : ℝ) : L (Q u) = (v 0 * angularDirection s r u 1 - v 1 * angularDirection s r u 0)^2 := by
    have hu := direction_unit s r u
    simp only [dot, Fin.sum_univ_two] at hu
    change dot v (modelProjector s r u *ᵥ v) = _
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_two, modelProjector]
    linear_combination -(v 0 ^ 2 + v 1 ^ 2) * hu
  change 0 < L M
  rw [hM, ← mean_linear L hc]
  unfold mean
  refine mul_pos (by positivity) (intervalIntegral.integral_pos (by positivity) (L.continuous.comp hc).continuousOn
    (fun u _ => (he u).symm ▸ sq_nonneg _) ?_)
  simpa only [he] using test_positive_somewhere s r hv

/-- The matrix inverted in the profile recursion is invertible on each active slice. -/
theorem model_mean_isUnit (s r : ℝ) :
    IsUnit (M := Matrix (Fin 2) (Fin 2) ℝ) (fun i j => mean (fun u => modelProjector s r u i j)) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := fun i j => mean (fun u => modelProjector s r u i j)
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective M.mulVecLin
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  by_contra hne
  have hp := model_mean_positive s r v hne
  change 0 < dot v (M.mulVecLin v) at hp
  rw [hv] at hp
  simp [dot] at hp

private theorem modelMean_periodic (s : ℝ) :
    Function.Periodic (fun r => modelMean (s,r)) (2*π) := by
  intro r
  ext i j
  unfold modelMean
  apply congrArg mean
  funext u
  simp [modelProjector,angularDirection,rotate,Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem modelMean_continuous : Continuous modelMean := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun q : Plane => mean (fun u => modelProjector q.1 q.2 u i j))
  unfold mean
  apply continuous_const.smul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  let w := fun p : Plane × ℝ => unitLoop p.1.1 p.2
  have hcomp := unitLoop_smooth.continuous.comp
    (show Continuous (fun p : Plane × ℝ => (p.1.1,p.2)) by fun_prop)
  have hw : Continuous w := hcomp
  let n := fun p : Plane × ℝ => rotate p.1.2 (w p)
  have hn (k : Fin 2) : Continuous (fun p => n p k) := by
    fin_cases k <;> simp [n,rotate] <;> fun_prop
  exact continuous_const.sub ((hn i).mul (hn j))

/-- A single positive determinant margin suffices for the whole switch interval
and every rotation. -/
theorem modelMean_margin :
    ∃ δ > (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ r, δ ≤ |(modelMean (s,r)).det| := by
  let K : Set Plane := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) (2*π)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have h0 : ((0,0) : Plane) ∈ K := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, by positivity⟩
  have hc := modelMean_continuous
  have hc' : ContinuousOn (fun q => |(modelMean q).det|) K :=
    continuous_abs.comp_continuousOn (by fun_prop)
  obtain ⟨q,hq,hmin⟩ := hK.exists_isMinOn ⟨_,h0⟩ hc'
  have hu : IsUnit (modelMean q) := model_mean_isUnit q.1 q.2
  refine ⟨_,abs_pos.mpr (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)),?_⟩
  intro s hs r
  obtain ⟨u,hm,he⟩ := (modelMean_periodic s).exists_mem_Ico₀ Real.two_pi_pos r
  change modelMean (s,r) = modelMean (s,u) at he
  rw [he]
  exact hmin (show (s,u) ∈ K from ⟨hs,hm.1,hm.2.le⟩)

end HyperbolicPlane.Profiles.Planar
