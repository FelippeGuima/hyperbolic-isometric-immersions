import HyperbolicPlane.FrameDeterminant
import HyperbolicPlane.LimitRelation

/-! Exact normalization of the finite-frequency Cramer solve of §5.2. -/
noncomputable section
open Real
open scoped Matrix
namespace HyperbolicPlane.Profiles

def normalizedRelation (F : Surface) (N : ℕ) (c : Cell) (p : Plane) : V 4 :=
  (Matrix.transpose (normalizedFrame F N c p))⁻¹ *ᵥ -dx (normalizedTangent F N c) p

/-- Under the fast chart the four raw frame coefficients are respectively ε times
the normalized time component, the normalized angular component, ε times the
curvature component and one half of the mixed component. -/
theorem relation_eq_normalized (F : Surface) {N : ℕ} (hN : 1 ≤ N) (c : Cell) (p : Plane)
    (H : Matrix.det (normalizedFrame F N c p) ≠ 0) :
    let ε := cosh (cellMidpoint c)/frequency N c
    let v := normalizedRelation F N c p
    relation (fastMap F N c) p = ![ε*v 0,v 2,ε*v 1,v 3/2] := by
  let G := fastMap F N c
  let ac := cosh (cellMidpoint c)
  let k := frequency N c
  let ε := ac/k
  let d := k/ac
  let v := normalizedRelation F N c p
  let A : Matrix (Fin 4) (Fin 4) ℝ := normalizedFrame F N c p
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  have he : ε*d=1 := by have hk : k ≠ 0 := (frequency_pos hN c).ne'; have ha : ac ≠ 0 := (cosh_pos _).ne'; dsimp [ε,d]; field_simp
  have hd (i : Fin 2) (f : Surface) : partialD i (L ∘ f) p = L (partialD i f p) := by
    unfold partialD; rw [L.comp_fderiv]; rfl
  have hs (i : Fin 2) : partialD i (normalizedTangent F N c) p = d • L (partialD i (dx G) p) := by
    change partialD i (d • (L ∘ dx G)) p = _
    unfold partialD
    rw [congrFun (fderiv_const_smul_of_field (𝕜 := ℝ) (f := L ∘ dx G) d) p]
    exact congrArg (d • ·) (hd i (dx G))
  have hf : (frameMatrix G p).det ≠ 0 := by
    have h := fastFrame_det_scale F hN c p
    have hε : 0 < ε := div_pos (cosh_pos _) (frequency_pos hN c)
    apply abs_pos.mp
    change 0 < |(frameMatrix (fastMap F N c) p).det|
    rw [h]
    exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hε)) (abs_pos.mpr H)
  have hrel : A.transpose *ᵥ v = -dx (normalizedTangent F N c) p := by
    change A.transpose *ᵥ (A.transpose⁻¹ *ᵥ _) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by simpa [A] using H)),Matrix.one_mulVec]
  have ht : dt (timeTangent F N c) p = L (dt (dt G) p) := hd 0 _
  change relation G p = ![ε*v 0,v 2,ε*v 1,v 3/2]
  apply Matrix.mulVec_injective_of_isUnit ((frameMatrix G p).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hf))
  unfold relation
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hf),Matrix.one_mulVec]
  ext j
  have hz := congrFun hrel j
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_four,Matrix.transpose_apply] at hz
  change dt G p j * v 0 + (dt (timeTangent F N c) p) j * v 1 + (d*dx G p j)*v 2 +
    (dt (normalizedTangent F N c) p) j*v 3 = -(dx (normalizedTangent F N c) p j) at hz
  rw [ht,show dt (normalizedTangent F N c) p = _ from hs 0,show dx (normalizedTangent F N c) p = _ from hs 1] at hz
  change dt G p j*v 0 + dt (dt G) p j*v 1 + (d*dx G p j)*v 2 +
    (d*dt (dx G) p j)*v 3 = -(d*dx (dx G) p j) at hz
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_four,frameMatrix,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  change -dx (dx G) p j = dt G p j*(ε*v 0)+dx G p j*v 2+dt (dt G) p j*(ε*v 1)+(2*dt (dx G) p j)*(v 3/2)
  linear_combination -ε*hz + (dx G p j*v 2+dt (dx G) p j*v 3+dx (dx G) p j)*he

end HyperbolicPlane.Profiles
