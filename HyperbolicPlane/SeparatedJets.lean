import HyperbolicPlane.DefectEstimates

/-! Mixed derivatives of the separated slow and translating terms of the cell position. -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles

variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

private theorem iter_clm (A : E →L[ℝ] D) {f : Plane → E} (hf : ContDiff ℝ ∞ f) (i : Fin 2) (n : ℕ) :
    (partialD i)^[n] (fun p => A (f p)) = fun p => A (((partialD i)^[n] f) p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih]
    funext p
    have he := (A.hasFDerivAt.comp p ((contDiff_iter_partial hf i n).differentiable (by simp) p).hasFDerivAt).fderiv
    exact congrArg (fun T : Plane →L[ℝ] D => T (if i = 0 then (1,0) else (0,1))) he

theorem mixedD_clm (A : E →L[ℝ] D) {f : Plane → E} (hf : ContDiff ℝ ∞ f) (j h : ℕ) :
    mixedD j h (fun p => A (f p)) = fun p => A (mixedD j h f p) := by
  simp only [mixedD, iter_clm A hf 1 h, iter_clm A (contDiff_iter_partial hf 1 h) 0 j]

private theorem iter_add {f g : Plane → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 2) (n : ℕ) :
    (partialD i)^[n] (f+g) = (partialD i)^[n] f + (partialD i)^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih]
    funext p
    simp only [partialD, Pi.add_apply, fderiv_add ((contDiff_iter_partial hf i n).differentiable (by simp) p)
      ((contDiff_iter_partial hg i n).differentiable (by simp) p), ContinuousLinearMap.add_apply]

theorem mixedD_add {f g : Plane → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (j h : ℕ) :
    mixedD j h (f+g) = mixedD j h f + mixedD j h g := by
  simp only [mixedD, iter_add hf hg 1 h, iter_add (contDiff_iter_partial hf 1 h) (contDiff_iter_partial hg 1 h) 0 j]

private theorem partial_timeLift {f : ℝ → E} (hf : Differentiable ℝ f) (p : Plane) :
    dt (fun q : Plane => f q.1) p = deriv f p.1 ∧ dx (fun q : Plane => f q.1) p = 0 := by
  have he := (((hf p.1).hasDerivAt.hasFDerivAt).comp p
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).fderiv
  constructor <;> simp [partialD, show (fun q : Plane => f q.1) = f ∘ Prod.fst from rfl, he]

private theorem iter_zero (i : Fin 2) (n : ℕ) : (partialD i)^[n] (0 : Plane → E) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih]; funext p; simp [partialD]

/-- Time derivatives of a slow term agree with the ordinary one-dimensional derivatives.
Any angular derivative annihilates it. -/
theorem mixedD_timeLift {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (j h : ℕ) :
    mixedD j h (fun p : Plane => f p.1) = if h = 0 then (fun p : Plane => iteratedDeriv j f p.1) else (0 : Plane → E) := by
  cases h with
  | zero =>
    simp only [mixedD, Function.iterate_zero_apply]
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih,iteratedDeriv_succ]
      exact funext fun p => (partial_timeLift (ContDiff.differentiable_iteratedDeriv' j (contDiff_infty.mp hf (j+1))) p).1
  | succ h =>
    simp only [mixedD, Function.iterate_succ_apply, Nat.succ_ne_zero, if_false]
    have hx : dx (fun q : Plane => f q.1) = 0 := funext fun p => (partial_timeLift (hf.differentiable (by simp)) p).2
    rw [show partialD 1 (fun q : Plane => f q.1) = 0 from hx, iter_zero, iter_zero]

/-- A linear term contributes only its prescribed derivative at order one. -/
theorem mixedD_translation (v : E) (j h : ℕ) (hr : 0 < j+h) :
    mixedD j h (fun p : Plane => p.2 • v) = if j=0 ∧ h=1 then (fun _ : Plane => v) else (0 : Plane → E) := by
  let A := (ContinuousLinearMap.id ℝ ℝ).smulRight v |>.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have he : (fun p : Plane => p.2 • v) = A := rfl
  have hx : partialD 1 (fun p : Plane => p.2 • v) = fun _ => v := by
    funext p; rw [partialD, he, A.hasFDerivAt.fderiv]; simp [A]
  have ht : partialD 0 (fun p : Plane => p.2 • v) = 0 := by
    funext p; rw [partialD, he, A.hasFDerivAt.fderiv]; simp [A]
  have hconst (i : Fin 2) : partialD i (fun _ : Plane => v) = 0 := by
    funext p; simp [partialD]
  cases h with
  | zero =>
    cases j with
    | zero => omega
    | succ j => simp [mixedD, Function.iterate_succ_apply, ht, iter_zero]
  | succ h =>
    rw [mixedD,Function.iterate_succ_apply (f := partialD 1),hx]
    cases h with
    | zero =>
      cases j with
      | zero => simp
      | succ j => simp [Function.iterate_succ_apply,hconst,iter_zero]
    | succ h =>
      rw [Function.iterate_succ_apply, hconst, iter_zero, iter_zero]
      simp

end HyperbolicPlane.Profiles
