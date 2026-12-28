import Manuscript.Substitution.Fields

/-! Differentiating a family of jets in an external parameter, including on
the two boundary circles by extension and restriction. -/
noncomputable section
namespace Manuscript.Relative
open Set
open scoped ContDiff

abbrev Family := ℝ × Plane → ℝ

def direction (H : Family) (v : ℝ × Plane) (x : ℝ × Plane) : ℝ := fderiv ℝ H x v

theorem direction_smooth {H : Family} (hH : ContDiff ℝ ∞ H) (v : ℝ × Plane) :
    ContDiff ℝ ∞ (direction H v) :=
  (hH.fderiv_right (by simp)).clm_apply contDiff_const

theorem exchange {H : Family} (hH : ContDiff ℝ ∞ H) (v w : ℝ × Plane) :
    direction (direction H v) w = direction (direction H w) v := by
  funext x
  have hd := (hH.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hs := hH.contDiffAt (x := x) |>.isSymmSndFDerivAt
    (by simp; exact WithTop.coe_le_coe.mpr le_top)
  unfold direction
  simp only [fderiv_clm_apply hd (differentiableAt_const _), fderiv_const_apply,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact hs _ _

theorem slice_dir {H : Family} (hH : ContDiff ℝ ∞ H) (s : ℝ) (v : Plane) :
    (fun p => direction H (0,v) (s,p)) =
    (fun p => fderiv ℝ (fun q => H (s,q)) p v) := by
  funext p
  have h := (hH.differentiable (by simp) (s,p)).hasFDerivAt.comp p
    ((hasFDerivAt_const (𝕜 := ℝ) s p).prodMk (hasFDerivAt_id (𝕜 := ℝ) p))
  rw [show fderiv ℝ (fun q => H (s,q)) p = _ from h.fderiv]
  simp [direction]

theorem slice_succ {H : Family} (hH : ContDiff ℝ ∞ H) (n : ℕ) (p : Plane)
    (v : Fin (n+1) → Plane) (s : ℝ) :
    iteratedFDeriv ℝ (n+1) (fun q => H (s,q)) p v =
    iteratedFDeriv ℝ n (fun q => direction H (0,v (Fin.last n)) (s,q)) p (Fin.init v) := by
  have hd : ContDiff ℝ ∞ (fun q => H (s,q)) :=
    hH.comp (contDiff_const.prodMk contDiff_id)
  rw [slice_dir hH,iteratedFDeriv_succ_apply_right,
    iteratedFDeriv_clm_apply_const_apply (hd.fderiv_right (m := ∞) (by simp))
      (WithTop.coe_le_coe.mpr le_top)]

theorem time_dir {H : Family} (hH : ContDiff ℝ ∞ H) (s : ℝ) (p : Plane) :
    HasDerivAt (fun t => H (t,p)) (direction H (1,0) (s,p)) s :=
  (hH.differentiable (by simp) (s,p)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s p))

theorem slice_deriv {H : Family} (hH : ContDiff ℝ ∞ H) (n : ℕ) (p : Plane)
    (v : Fin n → Plane) (s : ℝ) :
    HasDerivAt (fun t => iteratedFDeriv ℝ n (fun q => H (t,q)) p v)
      (iteratedFDeriv ℝ n (fun q => direction H (1,0) (s,q)) p v) s := by
  induction n generalizing H with
  | zero =>
    simp only [iteratedFDeriv_zero_apply]
    exact time_dir hH s p
  | succ n ih =>
    simp only [slice_succ hH,slice_succ (direction_smooth hH (1,0))]
    rw [exchange hH (1,0)]
    exact ih (direction_smooth hH _) _

variable {a b : ℝ} {ψ : ℝ → ℝ} {p : Plane}

def jetAt (hab : a < b) (n : ℕ) (hp : p ∈ strip a b) :
    scalars a b →ₗ[ℝ] (Plane [×n]→L[ℝ] ℝ) where
  toFun f := iteratedFDerivWithin ℝ n f.val (strip a b) p
  map_add' f g := iteratedFDerivWithin_add_apply
    (contDiffOn_infty.mp (scalar_smooth f).1 n p hp)
    (contDiffOn_infty.mp (scalar_smooth g).1 n p hp) (strip_uniqueDiff hab) hp
  map_smul' _r f := iteratedFDerivWithin_const_smul_apply
    (contDiffOn_infty.mp (scalar_smooth f).1 n p hp) (strip_uniqueDiff hab) hp

theorem jetAt_eq (hab : a < b) (n : ℕ) (hp : p ∈ strip a b) (f : scalars a b)
    {F : Plane → ℝ} (hf : ContDiff ℝ ∞ F) (h : EqOn f.val F (strip a b)) :
    jetAt hab n hp f = iteratedFDeriv ℝ n F p := by
  change iteratedFDerivWithin ℝ n f.val (strip a b) p = _
  rw [iteratedFDerivWithin_congr h hp]
  exact iteratedFDerivWithin_eq_iteratedFDeriv (strip_uniqueDiff hab)
    (hf.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hp

end Manuscript.Relative
