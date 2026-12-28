import HyperbolicSpace.Definitions
import HyperbolicSpace.Angular

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-!
# Right inverse for metric variation on the annulus

In §8 one can solve for the variation using its four ambient pairings
with the frame Jᵤ, Jθ, Jᵤᵤ, Jθθ. Expanding Jᵤθ in these rows gives the
same annihilator as projection onto the two-dimensional normal space.
The two tangent pairings are v and 2γv, so radial derivatives of v
cancel in the mixed equation. The only integration is around each circle.
-/

noncomputable section
open scoped ContDiff Matrix
open Filter

namespace HyperbolicSpace.Annulus

section Calculus

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} {p : Plane}

theorem du_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (du f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem da_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (da f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem du_smoothAt (hf : ContDiffAt ℝ ∞ f p) : ContDiffAt ℝ ∞ (du f) p :=
  (hf.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem da_smoothAt (hf : ContDiffAt ℝ ∞ f p) : ContDiffAt ℝ ∞ (da f) p :=
  (hf.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem da_du (hf : ContDiffAt ℝ ∞ f p) : da (du f) p = du (da f) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hSym := hf.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)
  unfold da du
  simp only [fderiv_clm_apply hd (differentiableAt_const _), fderiv_const_apply,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact hSym _ _

theorem fderiv_dot {U V : Surface} (hU : DifferentiableAt ℝ U p)
    (hV : DifferentiableAt ℝ V p) (d : Plane) :
    fderiv ℝ (fun x => U x ⬝ᵥ V x) p d =
      U p ⬝ᵥ fderiv ℝ V p d + fderiv ℝ U p d ⬝ᵥ V p := by
  let u := fun i x => U x i
  let v := fun i x => V x i
  have hu : ∀ i, DifferentiableAt ℝ (u i) p := differentiableAt_pi.mp hU
  have hv : ∀ i, DifferentiableAt ℝ (v i) p := differentiableAt_pi.mp hV
  have hdu : fderiv ℝ U p = ContinuousLinearMap.pi (fun i => fderiv ℝ (u i) p) :=
    fderiv_pi hu
  have hdv : fderiv ℝ V p = ContinuousLinearMap.pi (fun i => fderiv ℝ (v i) p) :=
    fderiv_pi hv
  have he : (fun x => U x ⬝ᵥ V x) = ∑ i, u i * v i := by
    funext x
    simp only [dotProduct, Finset.sum_apply, Pi.mul_apply, u, v]
  rw [he, hdu, hdv, fderiv_sum (fun i _ => (hu i).mul (hv i))]
  simp only [ContinuousLinearMap.sum_apply, fderiv_mul (hu _) (hv _),
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, dotProduct,
    ContinuousLinearMap.pi_apply, Finset.sum_add_distrib, u, v, mul_comm]

end Calculus

section Smoothness

variable {J : Surface} {h : Tensor} {p : Plane}

theorem frame_smoothAt (hJ : ContDiffAt ℝ ∞ J p) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun x => frame J x i j) p := by
  fin_cases i
  · exact contDiffAt_pi.mp (du_smoothAt hJ) j
  · exact contDiffAt_pi.mp (da_smoothAt hJ) j
  · exact contDiffAt_pi.mp (du_smoothAt (du_smoothAt hJ)) j
  · exact contDiffAt_pi.mp (da_smoothAt (da_smoothAt hJ)) j

private theorem det_smoothAt {A : Plane → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun x => A x i j) p) :
    ContDiffAt ℝ ∞ (fun x => (A x).det) p := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hA (σ i) i)

private theorem inv_smoothAt {A : Plane → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun x => A x i j) p) (hdet : (A p).det ≠ 0)
    (i j : Fin 4) : ContDiffAt ℝ ∞ (fun x => (A x)⁻¹ i j) p := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply,
    smul_eq_mul, Matrix.adjugate_apply]
  apply ((det_smoothAt hA).inv hdet).mul
  apply det_smoothAt
  intro k m
  by_cases hkj : k = j
  · subst k; simp only [Matrix.updateRow_self]; exact contDiffAt_const
  · simpa [Matrix.updateRow_ne hkj] using hA k m

theorem coefficient_smoothAt (hJ : ContDiffAt ℝ ∞ J p) (hdet : (frame J p).det ≠ 0)
    (i : Fin 4) : ContDiffAt ℝ ∞ (coefficient J i) p :=
  ContDiffAt.sum (s := Finset.univ) fun j _ =>
    (contDiffAt_pi.mp (du_smoothAt (da_smoothAt hJ)) j).mul
      (inv_smoothAt (frame_smoothAt hJ) hdet j i)

theorem scalarWeight_smoothAt (hJ : ContDiffAt ℝ ∞ J p) (hdet : (frame J p).det ≠ 0) :
    ContDiffAt ℝ ∞ (scalarWeight J) p :=
  contDiffAt_const.mul (coefficient_smoothAt hJ hdet 2)

theorem denominator_smoothAt (hJ : ContDiffAt ℝ ∞ J p) (hdet : (frame J p).det ≠ 0) :
    ContDiffAt ℝ ∞ (denominator J) p := by
  have hc := coefficient_smoothAt hJ hdet
  exact contDiffAt_const.sub ((contDiffAt_const.mul (hc 2)).mul (hc 3))

theorem scalarQ_smoothAt (hJ : ContDiffAt ℝ ∞ J p) (hdet : (frame J p).det ≠ 0)
    (hd : denominator J p ≠ 0) : ContDiffAt ℝ ∞ (scalarQ J) p := by
  have hc := coefficient_smoothAt hJ hdet
  have hw := scalarWeight_smoothAt hJ hdet
  exact ((du_smoothAt hw).sub (contDiffAt_const.mul
    (((hc 0).add ((hc 1).mul hw)).add ((hc 3).mul (da_smoothAt hw))))).div
      (denominator_smoothAt hJ hdet) hd

theorem scalarF_smoothAt (hJ : ContDiffAt ℝ ∞ J p) (hh : ∀ i, ContDiffAt ℝ ∞ (h i) p)
    (hdet : (frame J p).det ≠ 0) (hd : denominator J p ≠ 0) :
    ContDiffAt ℝ ∞ (scalarF J h) p := by
  have hc := coefficient_smoothAt hJ hdet
  exact (((hh 1).sub ((hc 2).mul (hh 0))).sub ((hc 3).mul (hh 2))).div
    (denominator_smoothAt hJ hdet) hd

theorem scalarQ_smooth (hJ : ContDiff ℝ ∞ J) (hdet : ∀ x, (frame J x).det ≠ 0)
    (hd : ∀ x, denominator J x ≠ 0) : ContDiff ℝ ∞ (scalarQ J) :=
  contDiff_iff_contDiffAt.mpr fun p => scalarQ_smoothAt hJ.contDiffAt (hdet p) (hd p)

theorem scalarF_smooth (hJ : ContDiff ℝ ∞ J) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hdet : ∀ x, (frame J x).det ≠ 0) (hd : ∀ x, denominator J x ≠ 0) :
    ContDiff ℝ ∞ (scalarF J h) :=
  contDiff_iff_contDiffAt.mpr fun p => scalarF_smoothAt hJ.contDiffAt
    (fun i => (hh i).contDiffAt) (hdet p) (hd p)

theorem scalarV_smooth (hJ : ContDiff ℝ ∞ J) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hdet : ∀ x, (frame J x).det ≠ 0) (hd : ∀ x, denominator J x ≠ 0) :
    ContDiff ℝ ∞ (scalarV J h) :=
  angularSolve_smooth (scalarQ_smooth hJ hdet hd) (scalarF_smooth hJ hh hdet hd)

theorem frameData_smoothAt (hJ : ContDiffAt ℝ ∞ J p) (hh : ∀ i, ContDiffAt ℝ ∞ (h i) p)
    (hdet : (frame J p).det ≠ 0) (hv : ContDiffAt ℝ ∞ (scalarV J h) p) :
    ContDiffAt ℝ ∞ (frameData J h) p := by
  have hw := scalarWeight_smoothAt hJ hdet
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact hv
  · exact hw.mul hv
  · exact (du_smoothAt hv).sub ((hh 0).div_const 2)
  · exact (da_smoothAt (hw.mul hv)).sub ((hh 2).div_const 2)

theorem linearInverse_smoothAt (hJ : ContDiffAt ℝ ∞ J p) (hh : ∀ i, ContDiffAt ℝ ∞ (h i) p)
    (hdet : (frame J p).det ≠ 0) (hv : ContDiffAt ℝ ∞ (scalarV J h) p) :
    ContDiffAt ℝ ∞ (linearInverse J h) p := by
  apply contDiffAt_pi.mpr
  intro i
  exact ContDiffAt.sum (s := Finset.univ) fun j _ =>
    (inv_smoothAt (frame_smoothAt hJ) hdet i j).mul
      (contDiffAt_pi.mp (frameData_smoothAt hJ hh hdet hv) j)

theorem linearInverse_smooth (hJ : ContDiff ℝ ∞ J) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hdet : ∀ x, (frame J x).det ≠ 0) (hd : ∀ x, denominator J x ≠ 0) :
    ContDiff ℝ ∞ (linearInverse J h) :=
  contDiff_iff_contDiffAt.mpr fun p => linearInverse_smoothAt hJ.contDiffAt
    (fun i => (hh i).contDiffAt) (hdet p) (scalarV_smooth hJ hh hdet hd).contDiffAt

end Smoothness

section Verification

variable {J : Surface} {h : Tensor} {p : Plane}

/-- The four pairing equations, solved by one ambient matrix inverse. -/
theorem linearInverse_pairings (hdet : (frame J p).det ≠ 0) (h : Tensor) :
    frame J p *ᵥ linearInverse J h p = frameData J h p := by
  unfold linearInverse
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec]

/-- The coefficient vector acts on the prescribed pairings. -/
theorem linearInverse_mixed (J : Surface) (h : Tensor) (p : Plane) :
    du (da J) p ⬝ᵥ linearInverse J h p =
      coefficient J 0 p * scalarV J h p +
      coefficient J 1 p * (scalarWeight J p * scalarV J h p) +
      coefficient J 2 p * (du (scalarV J h) p - h 0 p / 2) +
      coefficient J 3 p * (da (scalarWeight J * scalarV J h) p - h 2 p / 2) := by
  unfold linearInverse
  rw [Matrix.dotProduct_mulVec, dotProduct, Fin.sum_univ_four]
  rfl

/-- In the mixed equation the u derivative of v drops out because w = 2γ.
The coefficient on ∂θv is 1−4γδ and the forcing is h₁−γh₀−δh₂. -/
private theorem compatibility_algebra
    (α β γ δ w wu wa v vu va a b c : ℝ) (hw : w = 2*γ)
    (hd : 1 - 4*γ*δ ≠ 0)
    (he : va + (wu - 2 * (α + β*w + δ*wa)) / (1 - 4*γ*δ) * v =
      (b - γ*a - δ*c) / (1 - 4*γ*δ)) :
    2 * (α*v + β*(w*v) + γ*(vu-a/2) + δ*(w*va + v*wa - c/2)) =
      va + (w*vu + v*wu) - b := by
  rw [div_mul_eq_mul_div, add_div_eq_mul_add_div _ _ hd, div_left_inj' hd] at he
  subst w
  linear_combination -he

theorem linearInverse_compatibility (hJ : ContDiffAt ℝ ∞ J p)
    (hdet : (frame J p).det ≠ 0) (hd : denominator J p ≠ 0)
    (hv : DifferentiableAt ℝ (scalarV J h) p)
    (he : da (scalarV J h) p + scalarQ J p * scalarV J h p = scalarF J h p) :
    2 * (du (da J) p ⬝ᵥ linearInverse J h p) =
      da (scalarV J h) p + du (scalarWeight J * scalarV J h) p - h 1 p := by
  have hw := (scalarWeight_smoothAt hJ hdet).differentiableAt (by simp)
  rw [linearInverse_mixed]
  simp only [du, da, fderiv_mul hw hv, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  exact compatibility_algebra (coefficient J 0 p) (coefficient J 1 p) (coefficient J 2 p)
    (coefficient J 3 p) (scalarWeight J p) (du (scalarWeight J) p) (da (scalarWeight J) p)
    (scalarV J h p) (du (scalarV J h) p) (da (scalarV J h) p)
    (h 0 p) (h 1 p) (h 2 p) rfl hd he

/-- At one point, the frame and scalar denominator must be nonsingular.
Regularity and the scalar ODE for v carry the dependence on the rest of the parallel. -/
theorem metricVariation_linearInverse_at (hJ : ContDiffAt ℝ ∞ J p)
    (hh : ∀ i, ContDiffAt ℝ ∞ (h i) p) (hdet : (frame J p).det ≠ 0)
    (hd : denominator J p ≠ 0) (hv : ContDiffAt ℝ ∞ (scalarV J h) p)
    (he : da (scalarV J h) p + scalarQ J p * scalarV J h p = scalarF J h p) (i : Fin 3) :
    metricVariation J (linearInverse J h) i p = h i p := by
  let V := linearInverse J h
  let v := scalarV J h
  let w := scalarWeight J
  have hu := (du_smoothAt hJ).differentiableAt (by simp)
  have ha := (da_smoothAt hJ).differentiableAt (by simp)
  have hV : DifferentiableAt ℝ V p :=
    (linearInverse_smoothAt hJ hh hdet hv).differentiableAt (by simp)
  have hnear : ∀ᶠ x in nhds p, (frame J x).det ≠ 0 :=
    (det_smoothAt (frame_smoothAt hJ)).continuousAt.eventually_ne hdet
  have h0 : (fun x => du J x ⬝ᵥ V x) =ᶠ[nhds p] v := by
    filter_upwards [hnear] with x hx
    exact congrFun (linearInverse_pairings hx h) 0
  have h1 : (fun x => da J x ⬝ᵥ V x) =ᶠ[nhds p] w * v := by
    filter_upwards [hnear] with x hx
    exact congrFun (linearInverse_pairings hx h) 1
  have huu : du (du J) p ⬝ᵥ V p = du v p - h 0 p / 2 :=
    congrFun (linearInverse_pairings hdet h) 2
  have haa : da (da J) p ⬝ᵥ V p = da (w * v) p - h 2 p / 2 :=
    congrFun (linearInverse_pairings hdet h) 3
  have hua : 2 * (du (da J) p ⬝ᵥ V p) = da v p + du (w * v) p - h 1 p :=
    linearInverse_compatibility hJ hdet hd (hv.differentiableAt (by simp)) he
  have h00 : du v p = du J p ⬝ᵥ du V p + du (du J) p ⬝ᵥ V p := by
    unfold du
    rw [← h0.fderiv_eq]
    exact fderiv_dot hu hV _
  have h01 : da v p = du J p ⬝ᵥ da V p + da (du J) p ⬝ᵥ V p := by
    unfold da
    rw [← h0.fderiv_eq]
    exact fderiv_dot hu hV _
  have h10 : du (w * v) p = da J p ⬝ᵥ du V p + du (da J) p ⬝ᵥ V p := by
    unfold du
    rw [← h1.fderiv_eq]
    exact fderiv_dot ha hV _
  have h11 : da (w * v) p = da J p ⬝ᵥ da V p + da (da J) p ⬝ᵥ V p := by
    unfold da
    rw [← h1.fderiv_eq]
    exact fderiv_dot ha hV _
  rw [da_du hJ] at h01
  fin_cases i
  · change 2 * (du J p ⬝ᵥ du V p) = h 0 p
    linarith only [h00, huu]
  · change du J p ⬝ᵥ da V p + da J p ⬝ᵥ du V p = h 1 p
    linarith only [h01, h10, hua]
  · change 2 * (da J p ⬝ᵥ da V p) = h 2 p
    linarith only [h11, haa]

/-- The scalar inverse from the angular primitive supplies the missing pairing.
No periodicity hypothesis is needed for the equation on the coordinate cover. -/
theorem metricVariation_linearInverse (hJ : ContDiff ℝ ∞ J) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hdet : ∀ x, (frame J x).det ≠ 0) (hd : ∀ x, denominator J x ≠ 0) :
    metricVariation J (linearInverse J h) = h := by
  funext i p
  exact metricVariation_linearInverse_at hJ.contDiffAt (fun j => (hh j).contDiffAt)
    (hdet p) (hd p) (scalarV_smooth hJ hh hdet hd).contDiffAt
    (angularSolve_eq (scalarQ_smooth hJ hdet hd) (scalarF_smooth hJ hh hdet hd) p) i

end Verification

end HyperbolicSpace.Annulus
