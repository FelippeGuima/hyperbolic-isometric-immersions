import Manuscript.Representation.Forward
import Manuscript.Representation.Residual

/-! Smooth tameness of the family of right inverses in §8.3. -/
noncomputable section
namespace Manuscript.Relative
open Set Hamilton
open scoped ContDiff
open HyperbolicSpace.Annulus (Surface du da du_smooth da_smooth frame denominator
  IsPeriodic IsEquivariant IsInvariant metricVariation linearInverse)

variable {a b : ℝ}

def Backward (h : a < b) (W : Set (Point a b)) (R : Point a b × Data a b → Point a b) : Prop :=
  ∀ q ∈ W, ∀ d, (R (q,d)).1 = d.1 ∧ ∀ p ∈ strip a b, ∀ i,
    ((R (q,d)).2.val i).val p = solution h q d p i

attribute [local instance high] fields_top variations_top tensors_top
attribute [local instance high] scalar_top parity_top
variable [UniformSpace ↥(scalars a b)] [UniformSpace ↥(equivariantFields a b)]
  [UniformSpace ↥(flatEquivariant a b)] [UniformSpace ↥(flatTensors a b)] {h : a < b}

namespace Model
variable {W : Set (Point a b)} {δ : ℝ}

theorem pointRep (m : Model h) (W : Set (Point a b)) :
    SurfaceRep (m.atJoint W) (fun x => base h x.1) ∧
    SurfaceRep (m.atJoint W) (fun x => displacement h x.1) True :=
  (m.atJoint W).point (LinearMap.fst ℝ (Point a b) (Data a b))
    (fun k x => le_add_of_nonneg_right (apply_nonneg (dataGrade h k) x.2))

theorem dataRep (m : Model h) (W : Set (Point a b)) :
    SurfaceRep (m.atJoint W) (fun x => fieldExt h x.2.1) ∧
    TensorRep (m.atJoint W) (fun x => tensorExt h x.2.2) True :=
  (m.atJoint W).input (LinearMap.snd ℝ (Point a b) (Data a b))
    (fun k x => le_add_of_nonneg_left (apply_nonneg (pointGrade h k) x.1))

theorem residualRep (m : Model h) (W : Set (Point a b)) :
    TensorRep (m.atJoint W) (fun x => residual h x.1 x.2) True := by
  intro i
  have hm := (m.dataRep W).1.variation (m.pointRep W).2
    (fun x => fieldExt_smooth h x.2.1) (fun x => displacement_smooth h x.1) i
  apply (((m.dataRep W).2 i).sub hm).congr
  intro x _ p _
  change tensorExt h x.2.2 i p - metricVariation (fieldExt h x.2.1) (displacement h x.1) i p =
    tensorExt h x.2.2 i p - metricVariation (displacement h x.1) (fieldExt h x.2.1) i p
  rw [variation_symm]

theorem family (m : Model h) (hδ : 0 < δ) (hw : ∀ q ∈ W, Margin a b δ (moved h q)) :
    RegularFamily (m.atJoint W) (fun x => moved h x.1) δ :=
  ⟨fun i => ((m.pointRep W).1 i).add ((m.pointRep W).2.forget i),
    fun x => moved_smooth h x.1,fun x => moved_periodic h x.1,fun x => moved_equiv h x.1,
    hδ,fun _ hx => hw _ hx.1⟩

theorem solutionRep (m : Model h) (hδ : 0 < δ) (hw : ∀ q ∈ W, Margin a b δ (moved h q)) :
    SurfaceRep (m.atJoint W) (fun x => solution h x.1 x.2) True :=
  (m.family hδ hw).solve (m.residualRep W)
    (fun x => residual_smooth h x.1 x.2) (fun x => residual_invariant h x.1 x.2)

theorem backward (m : Model h) (ho : IsOpen W) (hδ : 0 < δ)
    (hw : ∀ q ∈ W, Margin a b δ (moved h q)) :
    ∃ R : Point a b × Data a b → Point a b, Backward h W R ∧
      smoothTameOn (jointNorm h) (pointNorm h) (W ×ˢ univ) R := by
  letI : UniformSpace ↥(FlatParity a b 4) := inferInstanceAs (UniformSpace ↥(flatEquivariant a b))
  obtain ⟨L,hL,hl⟩ := lift_parity (m := 4) (C := m.atJoint W)
    (f := fun i x p => solution h x.1 x.2 p i) m.variations (ho.prod isOpen_univ)
    (m.solutionRep hδ hw) (fun x hx _ hp i => solution_equiv h hδ (hw x.1 hx.1) x.2 hp i)
  refine ⟨fun x => (x.2.1,L x),
    fun q hq d => ⟨rfl,fun p hp i => hl (q,d) ⟨hq,trivial⟩ p hp i⟩,
    smoothTameOn_of_smoothTo m.joint m.points fun n => ?_⟩
  let K : Point a b × Data a b →ₗ[ℝ] equivariantFields a b :=
    (LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _)
  have hk := SmoothTo.linear n m.joint m.fields K ⟨0,0,fun k _ =>
    ⟨1,one_pos,fun x => by
      rw [one_mul,Nat.add_zero]
      have h₁ : equivariantFieldsGrade h k x.2.1 ≤ dataGrade h k x.2 :=
        le_add_of_nonneg_right (apply_nonneg (flatTensorsGrade h k) x.2.2)
      exact h₁.trans (le_add_of_nonneg_left (apply_nonneg (pointGrade h k) x.1))⟩⟩
    (ho.prod isOpen_univ)
  exact hk.prodMk (hL n) m.joint.grading

end Model
end Manuscript.Relative
