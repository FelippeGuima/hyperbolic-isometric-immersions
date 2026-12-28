import HyperbolicSpace.Definitions

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The frame test in §11 expresses the full metric identity and implies immersion. -/

noncomputable section

namespace HyperbolicSpace

variable {r : ℕ}

/-- Components of a tangent vector in the orthonormal frame at p. -/
def frameCoeff (p v : Point r) : Axis r → ℝ
  | none => v.1
  | some i => Real.exp p.1 * v.2 i

theorem sum_frameCoeff (p v : Point r) :
    ∑ i : Axis r, frameCoeff p v i • basisVector p i = v := by
  rw [Fintype.sum_option]
  ext j
  · simp [Prod.fst_sum, frameCoeff, basisVector]
  · simp [Prod.snd_sum, Finset.sum_apply, frameCoeff, basisVector, mul_ite,
      Real.exp_neg, mul_right_comm, Real.exp_ne_zero]

theorem metric_eq_sum (p v w : Point r) :
    metric p v w = ∑ i : Axis r, frameCoeff p v i * frameCoeff p w i := by
  simp only [metric, Fintype.sum_option, frameCoeff, two_mul, Real.exp_add, Finset.mul_sum]
  apply congrArg (v.1 * w.1 + ·)
  exact Finset.sum_congr rfl fun i _ => mul_mul_mul_comm _ _ _ _

theorem frameCoeff_basisVector (p : Point r) (i j : Axis r) :
    frameCoeff p (basisVector p i) j = if i = j then 1 else 0 := by
  cases i <;> cases j <;>
    simp [basisVector, frameCoeff, mul_ite, Real.exp_neg, Real.exp_ne_zero]

theorem metric_basisVector (p : Point r) (i j : Axis r) :
    metric p (basisVector p i) (basisVector p j) = if i = j then 1 else 0 := by
  rw [metric_eq_sum]
  simp [frameCoeff_basisVector]

theorem fderiv_eq_sum (F : Point r → Target r) (p v : Point r) :
    fderiv ℝ F p v = ∑ i : Axis r, frameCoeff p v i • velocity F p i := by
  simpa only [map_sum, map_smul, velocity] using
    congrArg (fderiv ℝ F p) (sum_frameCoeff p v).symm

/-- The Gram matrix test is equivalent to preservation of the metric on all vectors. -/
theorem isometric_iff (F : Point r → Target r) :
    Isometric F ↔ ∀ p v w, inner ℝ (fderiv ℝ F p v) (fderiv ℝ F p w) = metric p v w := by
  constructor
  · intro h p v w
    have ho : Orthonormal ℝ (velocity F p) := orthonormal_iff_ite.mpr (h p)
    rw [fderiv_eq_sum F p v, fderiv_eq_sum F p w, ho.inner_sum, metric_eq_sum]
    simp
  · intro h p i j
    rw [← metric_basisVector p]
    exact h p _ _

/-- The coefficients can be recovered by pairing with the frame images. -/
theorem injective_derivative {F : Point r → Target r} (h : Isometric F) (p : Point r) :
    Function.Injective (fderiv ℝ F p) := by
  have ho : Orthonormal ℝ (velocity F p) := orthonormal_iff_ite.mpr (h p)
  intro v w hvw
  rw [fderiv_eq_sum F p v, fderiv_eq_sum F p w] at hvw
  have hc : frameCoeff p v = frameCoeff p w := by
    funext i
    rw [← ho.inner_right_fintype (frameCoeff p v) i, hvw, ho.inner_right_fintype]
  calc
    v = ∑ i : Axis r, frameCoeff p v i • basisVector p i := (sum_frameCoeff p v).symm
    _ = w := by rw [hc, sum_frameCoeff]

end HyperbolicSpace
