import HyperbolicSpace.Metric
import HyperbolicSpace.Bounds

/-! Checks for the moving frame used in Theorem B. -/

noncomputable section
namespace HyperbolicSpace

variable {r : ℕ}

/-- For a fixed derivative direction the connection matrix is skew. -/
theorem connection_skew (i j k : Axis r) :
    connection i j k + connection i k j = 0 := by
  cases i <;> cases j <;> cases k <;> simp [connection] <;> split <;> norm_num

/-- The two connection terms give the derivative of the metric pairing. -/
theorem connection_metric (p : Point r) (i j k : Axis r) :
    fderiv ℝ (fun q => metric q (basisVector q j) (basisVector q k)) p (basisVector p i) =
      connection i j k + connection i k j := by
  simp only [metric_basisVector, connection_skew]
  simp

/-- The derivative of a horizontal frame field only sees radial motion. -/
theorem fderiv_horizontal_basis (p v : Point r) (j : Fin r) :
    fderiv ℝ (fun q => basisVector q (some j)) p v = (-v.1) • basisVector p (some j) := by
  let e := basisVector (0 : Point r) (some j)
  have he : (fun q : Point r => basisVector q (some j)) =
      fun q => Real.exp (-q.1) • e := by
    funext q
    ext a
    · simp [e, basisVector]
    · by_cases h : j = a <;> simp [e, basisVector, h]
  have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).neg.exp.smul_const e
  simp only [Pi.neg_apply] at hd
  rw [he, hd.fderiv, congrFun he p]
  simp [smul_smul, mul_comm]

/-- The connection has zero torsion. The bracket is computed directly
from the derivatives of the actual frame fields in horospherical coordinates. -/
theorem connection_torsion_free (p : Point r) (i j : Axis r) :
    fderiv ℝ (fun q => basisVector q j) p (basisVector p i) -
      fderiv ℝ (fun q => basisVector q i) p (basisVector p j) =
    ∑ k : Axis r, (connection i j k - connection j i k) • basisVector p k := by
  have hn (v : Point r) :
      fderiv ℝ (fun q : Point r => basisVector q none) p v = 0 := by simp [basisVector]
  cases i with
  | none =>
    cases j with
    | none => simp
    | some j =>
      rw [fderiv_horizontal_basis, hn]
      simp [Fintype.sum_option, connection, basisVector, ite_smul]
  | some i =>
    cases j with
    | none =>
      rw [hn, fderiv_horizontal_basis]
      simp [Fintype.sum_option, connection, basisVector, ite_smul]
    | some j =>
      rw [fderiv_horizontal_basis, fderiv_horizontal_basis]
      simp [Fintype.sum_option, connection, basisVector, eq_comm]

variable {F : Point r → Target r}

/-- Subtracting the tangent projection leaves a normal vector. -/
theorem normalPart_normal (h : Isometric F) (p : Point r) (v : Target r) (i : Axis r) :
    inner ℝ (normalPart F p v) (velocity F p i) = 0 := by
  simp [-Fintype.sum_option, normalPart, inner_sub_left, sum_inner, real_inner_smul_left, h p]

/-- The normal connection and the corrections in all covariant slots
preserve orthogonality to the tangent frame at every derivative order. -/
theorem formJet_normal (h : Isometric F) (j : ℕ) (I : Fin (j+2) → Axis r)
    (p : Point r) (i : Axis r) :
    inner ℝ (formJet F j I p) (velocity F p i) = 0 := by
  induction j with
  | zero => exact normalPart_normal h p _ i
  | succ j ih =>
    simp [-Fintype.sum_option, formJet, nabla, inner_sub_left, normalPart_normal h, sum_inner,
      real_inner_smul_left, ih]

/-- The same conclusion holds against any tangent vector. -/
theorem formJet_normal_fderiv (h : Isometric F) (j : ℕ) (I : Fin (j+2) → Axis r)
    (p v : Point r) :
    inner ℝ (formJet F j I p) (fderiv ℝ F p v) = 0 := by
  rw [fderiv_eq_sum F p v]
  simp [-Fintype.sum_option, inner_sum, real_inner_smul_right, formJet_normal h]

end HyperbolicSpace
