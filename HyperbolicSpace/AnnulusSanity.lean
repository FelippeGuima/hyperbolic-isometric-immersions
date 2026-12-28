import HyperbolicSpace.LinearSymmetry

/-! Checks for the angular inverse and the unit product of circles. -/

noncomputable section
open scoped ContDiff Matrix
namespace HyperbolicSpace.Annulus

theorem angularSolve_sine (u θ : ℝ) :
    angularSolve (fun _ => 0) (fun x => Real.sin x.2) (u,θ) = 1 - Real.cos θ := by
  simp [angularSolve, angularPrimitive, integral_sin]

def flatProduct (p : Plane) : Vec :=
  ![Real.cos p.2, Real.sin p.2, Real.cos p.1, Real.sin p.1]

theorem flatProduct_smooth : ContDiff ℝ ∞ flatProduct := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [flatProduct] <;> fun_prop

theorem flatProduct_periodic : IsPeriodic flatProduct := by
  intro u θ
  simp [flatProduct, Real.cos_add, Real.sin_add]

theorem flatProduct_equivariant : IsEquivariant flatProduct := by
  intro p i
  fin_cases i <;> simp [flatProduct, reflect, reflectionSign]

private theorem du_slice {f : Surface} (hf : ContDiff ℝ ∞ f) (p : Plane) (i : Fin 4) :
    du f p i = deriv (fun t => f (t,p.2) i) p.1 := by
  rw [du_apply hf]
  exact (((contDiff_pi.mp hf i).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv.symm

private theorem da_slice {f : Surface} (hf : ContDiff ℝ ∞ f) (p : Plane) (i : Fin 4) :
    da f p i = deriv (fun t => f (p.1,t) i) p.2 := by
  rw [da_apply hf]
  exact (((contDiff_pi.mp hf i).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).deriv.symm

theorem du_flatProduct (p : Plane) :
    du flatProduct p = ![0, 0, -Real.sin p.1, Real.cos p.1] := by
  funext i
  rw [du_slice flatProduct_smooth]
  fin_cases i <;> simp [flatProduct, Real.deriv_sin, Real.deriv_cos]

theorem da_flatProduct (p : Plane) :
    da flatProduct p = ![-Real.sin p.2, Real.cos p.2, 0, 0] := by
  funext i
  rw [da_slice flatProduct_smooth]
  fin_cases i <;> simp [flatProduct, Real.deriv_sin, Real.deriv_cos]

theorem du_du_flatProduct (p : Plane) :
    du (du flatProduct) p = ![0, 0, -Real.cos p.1, -Real.sin p.1] := by
  funext i
  rw [du_slice (du_smooth flatProduct_smooth)]
  fin_cases i <;> simp [du_flatProduct, Real.deriv_sin, Real.deriv_cos]

theorem da_da_flatProduct (p : Plane) :
    da (da flatProduct) p = ![-Real.cos p.2, -Real.sin p.2, 0, 0] := by
  funext i
  rw [da_slice (da_smooth flatProduct_smooth)]
  fin_cases i <;> simp [da_flatProduct, Real.deriv_sin, Real.deriv_cos]

theorem du_da_flatProduct (p : Plane) : du (da flatProduct) p = 0 := by
  funext i
  rw [du_slice (da_smooth flatProduct_smooth)]
  fin_cases i <;> simp [da_flatProduct]

theorem flatProduct_frame (p : Plane) :
    frame flatProduct p * (frame flatProduct p)ᵀ = 1 := by
  ext i j
  simp only [frame, du_du_flatProduct, da_da_flatProduct, du_flatProduct, da_flatProduct]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
    nlinarith [Real.sin_sq_add_cos_sq p.1, Real.sin_sq_add_cos_sq p.2]

theorem flatProduct_det (p : Plane) : (frame flatProduct p).det ≠ 0 := by
  have eq := congrArg Matrix.det (flatProduct_frame p)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at eq
  exact left_ne_zero_of_mul (ne_zero_of_eq_one eq)

theorem flatProduct_denominator (p : Plane) : denominator flatProduct p = 1 := by
  simp [denominator, coefficient, du_da_flatProduct]

def flatTensor : Tensor := ![fun _ => 1, fun _ => 0, fun _ => 1]

/-- A nonzero test tensor on a globally nondegenerate equivariant immersion. -/
theorem annular_test :
    ∃ J V : Surface, ContDiff ℝ ∞ J ∧ ContDiff ℝ ∞ V ∧ IsEquivariant J ∧ IsEquivariant V ∧
      IsPeriodic J ∧ IsPeriodic V ∧ (∀ p, (frame J p).det ≠ 0) ∧
      (∀ p, denominator J p ≠ 0) ∧ metricVariation J V = flatTensor := by
  have hJ := flatProduct_smooth
  have hh : ∀ i, ContDiff ℝ ∞ (flatTensor i) := by
    intro i; fin_cases i <;> exact contDiff_const
  have hd (p : Plane) : denominator flatProduct p ≠ 0 := by simp [flatProduct_denominator]
  have hi : IsInvariant flatTensor := by
    intro p i
    fin_cases i <;> simp [flatTensor]
  have hp : ∀ i, IsPeriodic (flatTensor i) := by
    intro i u θ
    fin_cases i <;> rfl
  exact ⟨flatProduct, linearInverse flatProduct flatTensor, hJ,
    linearInverse_smooth hJ hh flatProduct_det hd, flatProduct_equivariant,
    linearInverse_equivariant hJ hh flatProduct_det hd flatProduct_equivariant hi,
    flatProduct_periodic, linearInverse_periodic hJ hh flatProduct_det hd
      flatProduct_equivariant hi flatProduct_periodic hp, flatProduct_det, hd,
    metricVariation_linearInverse hJ hh flatProduct_det hd⟩

end HyperbolicSpace.Annulus
