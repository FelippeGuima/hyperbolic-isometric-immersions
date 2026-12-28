import HyperbolicPlane.AngleParam
import HyperbolicPlane.Primitive

/-! Invertibility on the compact family of angular parameters in §3.1. -/
noncomputable section
open scoped ContDiff Matrix
namespace HyperbolicPlane.Profiles

theorem rotate_dot (r : ℝ) (v w : V 2) : dot (rotate r v) (rotate r w) = dot v w := by
  simp [dot, rotate, Fin.sum_univ_two]
  linear_combination (v 0*w 0 + v 1*w 1) * Real.sin_sq_add_cos_sq r

theorem mean_linear {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (L : X →L[ℝ] Y) {f : ℝ → X} (h : Continuous f) :
    mean (fun u => L (f u)) = L (mean f) := by
  unfold mean
  rw [L.intervalIntegral_comp_comm (h.intervalIntegrable _ _), map_smul]

def angularDirection (A s : ℝ) (η : V 2) (r u : ℝ) : V 2 :=
  rotate r (reparametrized A s η u)

def modelProjector (A s : ℝ) (η : V 2) (r u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => (if i=j then 1 else 0) - angularDirection A s η r u i * angularDirection A s η r u j

private theorem direction_unit (A s : ℝ) (η : V 2) (r u : ℝ) :
    dot (angularDirection A s η r u) (angularDirection A s η r u) = 1 := by
  rw [angularDirection,rotate_dot]
  simp [reparametrized,template,dot,Fin.sum_univ_two,← sq,Real.cos_sq_add_sin_sq]

private theorem direction_continuous (A s : ℝ) (η : V 2) (r : ℝ) : Continuous (angularDirection A s η r) := by
  have hw : Continuous (reparametrized A s η) :=
    (template_continuous A s).comp (continuous_iff_continuousAt.mpr fun u =>
      (angleInverse_hasDerivAt A s (tilt A s η) u).continuousAt)
  apply continuous_pi
  intro i
  fin_cases i <;> simp [angularDirection,rotate] <;> fun_prop

private theorem test_positive_somewhere {A : ℝ} (hA : 4*Real.pi < A) (s : ℝ) (η : V 2) (r : ℝ) 
    {v : V 2} (hv : v ≠ 0) :
    ∃ u ∈ Set.Icc 0 (2*Real.pi), 0 < (v 0 * angularDirection A s η r u 1 - v 1 * angularDirection A s η r u 0)^2 := by
  let n : V 2 := ![-v 1,v 0]
  let w := rotate (-r) n
  have hn : n ≠ 0 := by
    intro h
    have a := congrFun h 0
    have b := congrFun h 1
    apply hv
    ext i; fin_cases i <;> simpa [n] using (by first | exact b | exact neg_eq_zero.mp a)
  have hw : w ≠ 0 := by
    intro hh
    apply hn
    have he := congrArg (fun w => dot w w) hh
    change dot (rotate (-r) n) (rotate (-r) n) = dot (0 : V 2) 0 at he
    rw [rotate_dot] at he
    simp [dot,Fin.sum_univ_two,n] at he
    ext i; fin_cases i <;> simp [n] <;> nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
  let τ := angleLift A s (tilt A s η)
  obtain ⟨y,hy,hnz⟩ := exists_dot_template_ne_all_switches (s := s) hA hw 0
  have hmono : Monotone τ := (angleLift_strictMono ..).monotone
  have h0 : τ 0 = 0 := by simp [τ, angleLift]
  have hT : τ (2*Real.pi) = 2*Real.pi := angleLift_period ..
  refine ⟨τ y, ⟨h0 ▸ hmono hy.1, hT ▸ hmono hy.2⟩, sq_pos_of_ne_zero ?_⟩
  have hi : Function.invFun τ (τ y) = y := Function.leftInverse_invFun (angleLift_bijective ..).1 y
  have he : angularDirection A s η r (τ y) = rotate r (template A s y) := by
    change rotate r (template A s (Function.invFun τ (τ y))) = _
    rw [hi]
  rw [he]
  convert hnz using 1
  simp [w, n, rotate, dot, Fin.sum_univ_two]
  ring

/-- On one slice, the average of the normal projection has positive quadratic form in every
nonzero direction because the angular profile attains a transverse direction in one period. -/
theorem model_mean_positive {A : ℝ} (hA : 4*Real.pi < A) (s : ℝ) (η : V 2) (r : ℝ)
     (v : V 2) (hv : v ≠ 0) :
    0 < dot v ((fun i j => mean (fun u => modelProjector A s η r u i j) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) := by
  let Q : ℝ → Fin 2 → V 2 := modelProjector A s η r
  let M : Matrix (Fin 2) (Fin 2) ℝ := fun i j => mean (fun u => Q u i j)
  let L : (Fin 2 → V 2) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun T => dot v (T *ᵥ v)
      map_add' := by intro T W; simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      map_smul' := by intro r T; simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring }
  have hangle := direction_continuous A s η r
  have hc : Continuous Q := continuous_pi fun i => continuous_pi fun j => by
    simp only [Q, modelProjector]
    exact continuous_const.sub (((continuous_apply i).comp hangle).mul ((continuous_apply j).comp hangle))
  have hM : M = mean Q := by
    ext i j
    let P : (Fin 2 → V 2) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj j : V 2 →L[ℝ] ℝ).comp (ContinuousLinearMap.proj i)
    exact mean_linear P hc
  have he (u : ℝ) : L (Q u) = (v 0 * angularDirection A s η r u 1 - v 1 * angularDirection A s η r u 0)^2 := by
    have hu := direction_unit A s η r u
    simp only [dot, Fin.sum_univ_two] at hu
    change dot v (modelProjector A s η r u *ᵥ v) = _
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_two, modelProjector]
    linear_combination -(v 0 ^ 2 + v 1 ^ 2) * hu
  change 0 < L M
  rw [hM, ← mean_linear L hc]
  unfold mean
  refine mul_pos (by positivity) (intervalIntegral.integral_pos (by positivity) (L.continuous.comp hc).continuousOn
    (fun u _ => (he u).symm ▸ sq_nonneg _) ?_)
  simpa only [he] using test_positive_somewhere hA s η r hv

/-- The matrix inverted in the profile recursion is invertible on each active slice. -/
theorem model_mean_isUnit {A : ℝ} (hA : 4*Real.pi < A) (s : ℝ) (η : V 2) (r : ℝ)
     :
    IsUnit (M := Matrix (Fin 2) (Fin 2) ℝ) (fun i j => mean (fun u => modelProjector A s η r u i j)) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := fun i j => mean (fun u => modelProjector A s η r u i j)
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective M.mulVecLin
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  by_contra hne
  have hp := model_mean_positive hA s η r v hne
  change 0 < dot v (M.mulVecLin v) at hp
  rw [hv] at hp
  simp [dot] at hp

end HyperbolicPlane.Profiles
