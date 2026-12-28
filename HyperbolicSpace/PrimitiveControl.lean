import HyperbolicSpace.Scale
import HyperbolicSpace.LinearSymmetry

/-! Uniform estimates for ordered derivatives of the angular integral.
The estimates can be made on one parallel at a time. In particular the
inverse of §8 preserves vanishing of every derivative on the boundary. -/

noncomputable section
open scoped ContDiff Matrix
namespace HyperbolicSpace.Annulus

variable {f g : Scalar} {A C u : ℝ}

theorem diff_radial_angularPrimitive (hf : ContDiff ℝ ∞ f) :
    diff false (angularPrimitive f) = angularPrimitive (diff false f) :=
  funext (angularPrimitive_radial hf)

theorem diff_angle_angularPrimitive (hf : ContDiff ℝ ∞ f) :
    diff true (angularPrimitive f) = f :=
  funext (angularPrimitive_angular hf)

/-- A word with an angular derivative reduces to a derivative of the input.
If every letter is radial, use the bound over a single turn. -/
theorem pd_angularPrimitive_le (hf : ContDiff ℝ ∞ f)
    (hp : IsPeriodic (angularPrimitive f)) (l : List Bool) (hC : 0 ≤ C)
    (hb : ∀ m : List Bool, m.length ≤ l.length → ∀ θ : ℝ, |pd m f (u,θ)| ≤ C)
    (θ : ℝ) : |pd l (angularPrimitive f) (u,θ)| ≤ C * (2 * Real.pi) := by
  induction l generalizing f with
  | nil =>
    rw [pd_nil, ← Real.norm_eq_abs]
    exact norm_angularPrimitive_le (hp u)
      (fun s => by rw [Real.norm_eq_abs]; exact hb [] le_rfl s) θ
  | cons i l ih =>
    rw [pd_cons]
    cases i with
    | false =>
      rw [diff_radial_angularPrimitive hf]
      have hpd : IsPeriodic (angularPrimitive (diff false f)) := by
        rw [← diff_radial_angularPrimitive hf]
        exact hp.du
      exact ih (diff_smooth hf false) hpd (fun m hm => hb (false::m) (by simpa using hm))
    | true =>
      rw [diff_angle_angularPrimitive hf]
      exact (hb l (by simp) θ).trans (le_mul_of_one_le_right hC (by linarith [Real.pi_gt_three]))

/-- The angular primitive loses no order in the scale and multiplies the
constant by at most the circumference of the angular parameter circle. -/
theorem Control.angularPrimitive_of_periodic (hf : Control A C f) (hA : 0 ≤ A)
    (hp : IsPeriodic (angularPrimitive f)) :
    Control A (C * (2 * Real.pi)) (angularPrimitive f) := by
  have hc := hf.nonneg
  refine ⟨by positivity, angularPrimitive_smooth hf.smooth, ?_⟩
  intro l p
  rw [mul_right_comm]
  apply pd_angularPrimitive_le hf.smooth hp l (by unfold wt; positivity)
  intro m hm θ
  apply (hf.bound m (p.1,θ)).trans
  apply mul_le_mul_of_nonneg_left _ hc
  unfold wt
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm) 2) hA)

theorem Control.angularPrimitive (hf : Control A C f) (hA : 0 ≤ A)
    (ho : ∀ t : ℝ, Function.Odd (fun θ => f (t,θ))) (hp : IsPeriodic f) :
    Control A (C * (2 * Real.pi)) (angularPrimitive f) :=
  hf.angularPrimitive_of_periodic hA (angularPrimitive_periodic hf.smooth.continuous ho hp)

/-- Every ordered derivative vanishes on the entire parallel, including
the empty word, which tests the value itself. -/
def FlatOnParallel (u : ℝ) (f : Scalar) : Prop :=
  ∀ (l : List Bool) (θ : ℝ), pd l f (u,θ) = 0

theorem FlatOnParallel.diff (hf : FlatOnParallel u f) (i : Bool) :
    FlatOnParallel u (diff i f) :=
  fun l θ => hf (i::l) θ

theorem FlatOnParallel.add (hf : FlatOnParallel u f) (hg : FlatOnParallel u g)
    (hsf : ContDiff ℝ ∞ f) (hsg : ContDiff ℝ ∞ g) : FlatOnParallel u (f+g) := by
  intro l θ
  rw [pd_add hsf hsg, Pi.add_apply, hf, hg, add_zero]

theorem FlatOnParallel.mul_right (hf : FlatOnParallel u f) (hsf : ContDiff ℝ ∞ f)
    (hsg : ContDiff ℝ ∞ g) : FlatOnParallel u (f*g) := by
  intro l θ
  have h := pd_mul_abs hsf hsg l (u,θ) 0
    (fun a _ _ => by rw [hf a θ, abs_zero, zero_mul])
  simpa using h

theorem FlatOnParallel.mul_left (hg : FlatOnParallel u g) (hsf : ContDiff ℝ ∞ f)
    (hsg : ContDiff ℝ ∞ g) : FlatOnParallel u (f*g) := by
  rw [mul_comm]
  exact hg.mul_right hsg hsf

theorem FlatOnParallel.sub (hf : FlatOnParallel u f) (hg : FlatOnParallel u g)
    (hsf : ContDiff ℝ ∞ f) (hsg : ContDiff ℝ ∞ g) : FlatOnParallel u (f-g) := by
  have he : f-g = f + (fun _ => (-1:ℝ)) * g := by
    ext p
    simp [sub_eq_add_neg]
  rw [he]
  exact hf.add (hg.mul_left contDiff_const hsg) hsf (contDiff_const.mul hsg)

theorem FlatOnParallel.div (hf : FlatOnParallel u f) (hsf : ContDiff ℝ ∞ f)
    (hsg : ContDiff ℝ ∞ g) (hne : ∀ x, g x ≠ 0) : FlatOnParallel u (f/g) := by
  rw [div_eq_mul_inv]
  exact hf.mul_right hsf (hsg.inv hne)

theorem FlatOnParallel.div_const (hf : FlatOnParallel u f) (hsf : ContDiff ℝ ∞ f)
    (c : ℝ) : FlatOnParallel u (fun x => f x / c) := by
  simp only [div_eq_mul_inv]
  exact hf.mul_right hsf (contDiff_const (c := c⁻¹))

/-- Commutation with radial derivatives preserves flatness even for
nonperiodic data. -/
theorem FlatOnParallel.angularPrimitive (hf : FlatOnParallel u f)
    (hsf : ContDiff ℝ ∞ f) : FlatOnParallel u (angularPrimitive f) := by
  intro l θ
  induction l generalizing f with
  | nil =>
    have h0 (t : ℝ) : f (u,t) = 0 := hf [] t
    simp [HyperbolicSpace.Annulus.angularPrimitive, h0]
  | cons i l ih =>
    rw [pd_cons]
    cases i with
    | false =>
      rw [diff_radial_angularPrimitive hsf]
      exact ih (hf.diff false) (diff_smooth hsf false)
    | true =>
      rw [diff_angle_angularPrimitive hsf]
      exact hf l θ

theorem FlatOnParallel.angularSolve (hf : FlatOnParallel u f)
    (hq : ContDiff ℝ ∞ g) (hsf : ContDiff ℝ ∞ f) :
    FlatOnParallel u (angularSolve g f) := by
  have h := angularPrimitive_smooth hq
  have hp := (hf.mul_left h.exp hsf).angularPrimitive (h.exp.mul hsf)
  exact hp.mul_left h.neg.exp (angularPrimitive_smooth (h.exp.mul hsf))

section Inverse

open private inv_smoothAt from HyperbolicSpace.LinearInverse

variable {J : Surface} {h : Tensor}

theorem scalarV_flat (hJ : ContDiff ℝ ∞ J) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hdet : ∀ x, (frame J x).det ≠ 0) (hd : ∀ x, denominator J x ≠ 0)
    (hz : ∀ i, FlatOnParallel u (h i)) :
    FlatOnParallel u (scalarV J h) := by
  have hc (i : Fin 4) : ContDiff ℝ ∞ (coefficient J i) :=
    contDiff_iff_contDiffAt.mpr fun p => coefficient_smoothAt hJ.contDiffAt (hdet p) i
  have hden : ContDiff ℝ ∞ (denominator J) :=
    contDiff_iff_contDiffAt.mpr fun p => denominator_smoothAt hJ.contDiffAt (hdet p)
  have h1 := (hz 1).sub ((hz 0).mul_left (hc 2) (hh 0)) (hh 1) ((hc 2).mul (hh 0))
  have h2 := h1.sub ((hz 2).mul_left (hc 3) (hh 2)) ((hh 1).sub ((hc 2).mul (hh 0)))
    ((hc 3).mul (hh 2))
  have hF : FlatOnParallel u (scalarF J h) :=
    h2.div (((hh 1).sub ((hc 2).mul (hh 0))).sub ((hc 3).mul (hh 2))) hden hd
  exact hF.angularSolve (scalarQ_smooth hJ hdet hd) (scalarF_smooth hJ hh hdet hd)

theorem frameData_flat (hJ : ContDiff ℝ ∞ J) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hdet : ∀ x, (frame J x).det ≠ 0) (hd : ∀ x, denominator J x ≠ 0)
    (hz : ∀ i, FlatOnParallel u (h i)) (i : Fin 4) :
    FlatOnParallel u (fun x => frameData J h x i) := by
  have hv := scalarV_flat hJ hh hdet hd hz
  have hs := scalarV_smooth hJ hh hdet hd
  have hw := scalarWeight_smooth hJ hdet
  have hwv := hv.mul_left hw hs
  fin_cases i
  · exact hv
  · exact hwv
  · exact (hv.diff false).sub ((hz 0).div_const (hh 0) 2)
      (du_smooth hs) ((hh 0).div_const 2)
  · exact (hwv.diff true).sub ((hz 2).div_const (hh 2) 2)
      (da_smooth (hw.mul hs)) ((hh 2).div_const 2)

/-- Every component of the variation is flat wherever the input tensor
is flat on an entire parallel. Apply this separately at both ends. -/
theorem linearInverse_flat (hJ : ContDiff ℝ ∞ J) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hdet : ∀ x, (frame J x).det ≠ 0) (hd : ∀ x, denominator J x ≠ 0)
    (hz : ∀ i, FlatOnParallel u (h i)) (i : Fin 4) :
    FlatOnParallel u (fun x => linearInverse J h x i) := by
  let term := fun (j : Fin 4) (x : Plane) => (frame J x)⁻¹ i j * frameData J h x j
  have hA (j : Fin 4) : ContDiff ℝ ∞ (fun x => (frame J x)⁻¹ i j) :=
    contDiff_iff_contDiffAt.mpr fun p =>
      inv_smoothAt (frame_smoothAt hJ.contDiffAt) (hdet p) i j
  have hB (j : Fin 4) : ContDiff ℝ ∞ (fun x => frameData J h x j) :=
    contDiff_iff_contDiffAt.mpr fun p => contDiffAt_pi.mp
      (frameData_smoothAt hJ.contDiffAt (fun k => (hh k).contDiffAt) (hdet p)
        (scalarV_smooth hJ hh hdet hd).contDiffAt) j
  have ht (j : Fin 4) : ContDiff ℝ ∞ (term j) := (hA j).mul (hB j)
  have hf (j : Fin 4) : FlatOnParallel u (term j) :=
    (frameData_flat hJ hh hdet hd hz j).mul_left (hA j) (hB j)
  have he : (fun x => linearInverse J h x i) = term 0 + term 1 + term 2 + term 3 := by
    ext p
    simp only [linearInverse, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.add_apply, term]
  rw [he]
  exact (((hf 0).add (hf 1) (ht 0) (ht 1)).add (hf 2) ((ht 0).add (ht 1)) (ht 2)).add
    (hf 3) (((ht 0).add (ht 1)).add (ht 2)) (ht 3)

end Inverse

end HyperbolicSpace.Annulus
