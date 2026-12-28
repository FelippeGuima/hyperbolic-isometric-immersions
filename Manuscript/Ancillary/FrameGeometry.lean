import HyperbolicSpace.Definitions
import Manuscript.Preliminaries.Compatibility

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! # The geometric frame and the Cramer relation of §5

The matrix in the differential operator uses twice the mixed column. We
retain the factor explicitly when passing to the signed volume Δ of §5.
The Euclidean area of a pair is the square root of its Gram determinant.
-/

noncomputable section
open scoped ContDiff Matrix RealInnerProductSpace
open Module
namespace HyperbolicPlane.Preliminaries.FrameGeometry
open Profiles (dt dx frameMatrix relation detQ)
open Gauss (secondForm induced)
open DifferentialInverse (partial_commute)

variable {F : Surface} {p : Plane}

theorem double_delta (F : Surface) (p : Plane) : (frameMatrix F p).det = 2 * Δ F p := by
  let A := rows (dt F p) (dx F p) (dt (dt F) p) (dt (dx F) p)
  have he : (frameMatrix F p).transpose = A.updateRow 3 ((2:ℝ) • A 3) := by
    ext i j
    fin_cases i <;> simp [A,rows,Matrix.updateRow,frameMatrix]
  rw [← Matrix.det_transpose,he,Matrix.det_updateRow_smul,Matrix.updateRow_eq_self]
  rfl

theorem normal_columns (F : Surface) (p : Plane) :
    Δ F p = (rows (dt F p) (dx F p) (secondForm F p 0 0) (secondForm F p 0 1)).det := by
  let A := rows (dt F p) (dx F p) (dt (dt F) p) (dt (dx F) p)
  let B := rows (dt F p) (dx F p) (secondForm F p 0 0) (dt (dx F) p)
  let C := rows (dt F p) (dx F p) (secondForm F p 0 0) (secondForm F p 0 1)
  let x := raised F p (lowerVec F p (dt (dt F) p))
  let y := raised F p (lowerVec F p (dt (dx F) p))
  have hb : B = A.updateRow 2 (∑ i : Fin 4, ![-x.1,-x.2,1,0] i • A i) := by
    ext i j
    fin_cases i
    · simp [A,B,rows,Matrix.updateRow]
    · simp [A,B,rows,Matrix.updateRow]
    · simp only [Matrix.updateRow,Fin.sum_univ_four]
      change dt (dt F) p j - (x.1 * dt F p j + x.2 * dx F p j) =
        -x.1 * dt F p j + -x.2 * dx F p j + 1 * dt (dt F) p j + 0 * dt (dx F) p j
      ring
    · simp [A,B,rows,Matrix.updateRow]
  have hc : C = B.updateRow 3 (∑ i : Fin 4, ![-y.1,-y.2,0,1] i • B i) := by
    ext i j
    fin_cases i
    · simp [B,C,rows,Matrix.updateRow]
    · simp [B,C,rows,Matrix.updateRow]
    · simp [B,C,rows,Matrix.updateRow]
    · simp only [Matrix.updateRow,Fin.sum_univ_four]
      change dt (dx F) p j - (y.1 * dt F p j + y.2 * dx F p j) =
        -y.1 * dt F p j + -y.2 * dx F p j + 0 * secondForm F p 0 0 j + 1 * dt (dx F) p j
      ring
  change A.det = C.det
  rw [hc,Matrix.det_updateRow_sum,hb,Matrix.det_updateRow_sum]
  simp

private theorem det_blocks (X : Matrix (Fin 4) (Fin 4) ℝ)
    (h₀ : X 0 3 = 0) (h₁ : X 1 3 = 0) (ha : X 0 2 = 0) (hb : X 1 2 = 0) :
    X.det = (X 0 0*X 1 1-X 0 1*X 1 0) * (X 2 2*X 3 3-X 2 3*X 3 2) := by
  rw [Matrix.det_succ_column X 3, Fin.sum_univ_four, h₀, h₁]
  simp only [mul_zero, zero_mul, zero_add, Matrix.det_fin_three, Matrix.submatrix_apply]
  change (-1:ℝ)^5 * X 2 3 * (X 0 0*X 1 1*X 3 2-X 0 0*X 1 2*X 3 1-X 0 1*X 1 0*X 3 2+
    X 0 1*X 1 2*X 3 0+X 0 2*X 1 0*X 3 1-X 0 2*X 1 1*X 3 0) +
    (-1:ℝ)^6 * X 3 3 * (X 0 0*X 1 1*X 2 2-X 0 0*X 1 2*X 2 1-X 0 1*X 1 0*X 2 2+
    X 0 1*X 1 2*X 2 0+X 0 2*X 1 0*X 2 1-X 0 2*X 1 1*X 2 0) = _
  rw [ha,hb]
  ring

private theorem det_orthogonal (X Y U V : Ambient)
    (hx : ⟪U,X⟫ = 0) (hy : ⟪U,Y⟫ = 0) (hx' : ⟪V,X⟫ = 0) (hy' : ⟪V,Y⟫ = 0) :
    (rows X Y U V).det ^ 2 = (Matrix.gram ℝ ![X,Y]).det * (Matrix.gram ℝ ![U,V]).det := by
  let M := rows X Y U V
  have he (i j : Fin 4) : (M * M.transpose) i j =
      ⟪(![X,Y,U,V] j),(![X,Y,U,V] i)⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    have h (i : Fin 4) : M i = (![X,Y,U,V] i).ofLp := by fin_cases i <;> rfl
    change M i ⬝ᵥ M j = _
    rw [h,h]
  change M.det ^ 2 = _
  rw [sq]
  have hd := det_blocks (M * M.transpose)
    ((he 0 3).trans hx') ((he 1 3).trans hy') ((he 0 2).trans hx) ((he 1 2).trans hy)
  rw [Matrix.det_mul,Matrix.det_transpose] at hd
  rw [hd]
  simp [he,Matrix.det_fin_two,real_inner_comm]

theorem delta_squared (hi : Function.Injective (fderiv ℝ F p)) :
    (Δ F p)^2 = Gauss.det (induced F) p *
      (Matrix.gram ℝ ![secondForm F p 0 0,secondForm F p 0 1]).det := by
  have hn (i j : Fin 2) : ⟪secondForm F p 0 i,partialD j F p⟫ = 0 :=
    Gauss.normalPart_orthogonal (gram_det_pos hi).ne' _ j
  rw [normal_columns,det_orthogonal _ _ _ _ (hn 0 0) (hn 0 1) (hn 1 0) (hn 1 1)]
  congr 1
  simp [Gauss.det,induced,Matrix.det_fin_two,sq,real_inner_comm]

theorem delta_area (hi : Function.Injective (fderiv ℝ F p)) :
    |Δ F p| = Real.sqrt (Gauss.det (induced F) p) *
      wedgeArea (secondForm F p 0 0) (secondForm F p 0 1) := by
  rw [← Real.sqrt_sq_eq_abs,delta_squared hi,Real.sqrt_mul (gram_det_pos hi).le]
  rfl

private theorem gram_nonzero (w : Fin 2 → Ambient) :
    (Matrix.gram ℝ w).det ≠ 0 ↔ LinearIndependent ℝ w := by
  constructor
  · intro hd
    apply Fintype.linearIndependent_iff.mpr
    intro v hv i
    have he : Matrix.gram ℝ w *ᵥ v = 0 := by
      funext j
      have he' := congrArg (inner ℝ (w j)) hv
      simpa only [Matrix.mulVec,dotProduct,Matrix.gram_apply,inner_sum,real_inner_smul_right,
        inner_zero_right,Pi.zero_apply,mul_comm] using he'
    have hz : v = 0 := by
      by_contra hn
      exact hd (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hn,he⟩)
    exact congrFun hz i
  · exact fun h => (Matrix.posDef_gram_of_linearIndependent h).det_pos.ne'

theorem delta_iff_span (hi : Function.Injective (fderiv ℝ F p)) :
    Δ F p ≠ 0 ↔ Submodule.span ℝ
      (Set.range ![secondForm F p 0 0,secondForm F p 0 1]) = normal F p := by
  let w := ![secondForm F p 0 0,secondForm F p 0 1]
  have hw : Submodule.span ℝ (Set.range w) ≤ normal F p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> exact normalPart_mem hi _
  have hsq : Δ F p ≠ 0 ↔ Δ F p ^ 2 ≠ 0 := by simp
  rw [hsq,delta_squared hi,mul_ne_zero_iff, and_iff_right (gram_det_pos hi).ne',gram_nonzero,
    linearIndependent_iff_card_eq_finrank_span]
  change Fintype.card (Fin 2) = finrank ℝ (Submodule.span ℝ (Set.range w)) ↔ _
  rw [Fintype.card_fin]
  exact ⟨fun h => Submodule.eq_of_le_of_finrank_eq hw (h.symm.trans (normal_finrank hi).symm),
    fun h => by rw [show Submodule.span ℝ (Set.range w) = _ from h, normal_finrank hi]⟩

theorem fullRank (hi : Function.Injective (fderiv ℝ F p)) (hd : Δ F p ≠ 0) :
    FullRank F p := by
  apply le_antisymm (firstNormal_le hi)
  rw [← (delta_iff_span hi).mp hd]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact Submodule.subset_span ⟨0,rfl⟩
  · exact Submodule.subset_span ⟨1,rfl⟩

theorem q_normalized (F : Surface) (p : Plane) :
    Q F p 2 = 1 ∧ Q F p 0 * Q F p 2 - Q F p 1 ^ 2 = detQ F p := by
  simp [Q,detQ]

private theorem frame_split (hF : ContDiffAt ℝ ∞ F p) (hd : Δ F p ≠ 0) :
    fderiv ℝ F p (γ F p + contractedConnection F p) + shape F p (Q F p) = 0 := by
  have he := DifferentialInverse.frame_relation F p (by rw [double_delta]; positivity)
  dsimp only at he
  have hs : christoffel F p 1 0 = christoffel F p 0 1 := by
    unfold christoffel
    congr 1
    funext k
    rw [Gauss.lower_induced hF,Gauss.lower_induced hF,partial_commute hF 1 0]
  unfold dt dx at he
  rw [gauss_formula hF 0 0,gauss_formula hF 0 1,gauss_formula hF 1 1] at he
  rw [map_add,differential_apply F p (γ F p)]
  simp [contractedConnection,hs,map_add,map_smul,shape,forms,Q,γ]
  refine Eq.trans ?_ he
  module

theorem normalized_relation (hF : ContDiffAt ℝ ∞ F p)
    (hi : Function.Injective (fderiv ℝ F p)) (hd : Δ F p ≠ 0) :
    shape F p (Q F p) = 0 ∧ γ F p = -contractedConnection F p := by
  have he := frame_split hF hd
  have hn : shape F p (Q F p) ∈ normal F p := by
    rw [← fullRank hi hd,← shape_range]
    exact LinearMap.mem_range_self _ _
  have ho := (mem_normal ..).mp hn
  have ho' (v : Plane) : ⟪shape F p (Q F p),fderiv ℝ F p v⟫ = 0 := by
    rw [differential_apply]
    simp only [inner_add_right,real_inner_smul_right,ho,mul_zero,add_zero]
  have hz : shape F p (Q F p) = 0 := by
    have ha := ho' (γ F p + contractedConnection F p)
    rw [eq_neg_of_add_eq_zero_left he,inner_neg_right,neg_eq_zero] at ha
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp ha
  rw [hz,add_zero] at he
  exact ⟨hz,eq_neg_of_add_eq_zero_left ((injective_iff_map_eq_zero _).mp hi _ he)⟩

theorem q_unique (hF : ContDiffAt ℝ ∞ F p) (hi : Function.Injective (fderiv ℝ F p))
    (hd : Δ F p ≠ 0) (q : SymEntries ℝ) (h₁ : q 2 = 1) (hq : shape F p q = 0) :
    q = Q F p := by
  obtain ⟨r,_,_,hr⟩ := exists_annihilator hi (fullRank hi hd)
  obtain ⟨a,rfl⟩ := hr _ hq
  obtain ⟨b,hb⟩ := hr _ (normalized_relation hF hi hd).1
  have h₂ := (q_normalized F p).1
  rw [← hb] at h₂ ⊢
  change a * r 2 = 1 at h₁
  change b * r 2 = 1 at h₂
  have hz : r 2 ≠ 0 := by intro hz; rw [hz,mul_zero] at h₁; exact zero_ne_one h₁
  rw [mul_right_cancel₀ hz (h₁.trans h₂.symm)]

end HyperbolicPlane.Preliminaries.FrameGeometry
