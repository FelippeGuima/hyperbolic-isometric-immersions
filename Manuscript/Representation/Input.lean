import Manuscript.Representation.Model
import Manuscript.Relative.Variation

/-! Projections from either parameter product to fields on the annulus. -/
noncomputable section
namespace Manuscript.Relative
open Set Hamilton Filter Topology
open scoped ContDiff
open HyperbolicSpace.Annulus (Surface du da du_smooth da_smooth frame denominator
  IsPeriodic IsEquivariant IsInvariant metricVariation linearInverse)
attribute [local instance high] scalar_top

variable {a b : ℝ}
attribute [local instance high] fields_top variations_top tensors_top

variable [UniformSpace ↥(scalars a b)]
  {E : Type} [AddCommGroup E] [Module ℝ E] [UniformSpace E]

namespace Chart
variable (C : Chart a b E)

theorem coordinate (L : E →ₗ[ℝ] scalars a b)
    (hb : ∀ n x, scale C.lt n (L x) ≤ C.grade n x) (n : ℕ) :
    SmoothTo n (fun k x => C.grade k x) (SGrade C.lt) univ L :=
  SmoothTo.linear n C.source C.target L ⟨0,0,fun k _ =>
    ⟨1,one_pos,fun x => by rw [one_mul,Nat.add_zero]; exact hb k x⟩⟩ isOpen_univ

theorem field (L : E →ₗ[ℝ] equivariantFields a b)
    (hb : ∀ k x, equivariantFieldsGrade C.lt k (L x) ≤ C.grade k x) :
    SurfaceRep C (fun x => fieldExt C.lt (L x)) := by
  intro i
  let M := (LinearMap.proj i).comp ((equivariantFields a b).subtype.comp L)
  apply Rep.simple (C.coordinate M (fun k x =>
    (le_piGrade (scale C.lt) k (L x).val i).trans (hb k x)))
  exact fun x _ _ hp => (fieldExt_eq C.lt (L x) i hp).symm

theorem variation (L : E →ₗ[ℝ] flatEquivariant a b)
    (hb : ∀ k x, flatEquivariantGrade C.lt k (L x) ≤ C.grade k x) :
    SurfaceRep C (fun x => fieldExt C.lt (embedFlat a b (L x))) True := by
  intro i
  let M := (LinearMap.proj i).comp ((flatEquivariantInclusion a b).comp L)
  refine ⟨M,C.coordinate M (fun k x =>
    (le_piGrade (scale C.lt) k (flatEquivariantInclusion a b (L x)) i).trans (hb k x)),
    fun x _ => ⟨fun _ hp => (fieldExt_eq C.lt (embedFlat a b (L x)) i hp).symm,fun _ => ?_⟩⟩
  exact (mem_flatFields.mp ((L x).val i).property).2

theorem tensor (L : E →ₗ[ℝ] flatTensors a b)
    (hb : ∀ k x, flatTensorsGrade C.lt k (L x) ≤ C.grade k x) :
    TensorRep C (fun x => tensorExt C.lt (L x)) True := by
  intro i
  let M := (LinearMap.proj i).comp ((flatTensorsInclusion a b).comp L)
  refine ⟨M,C.coordinate M (fun k x =>
    (le_piGrade (scale C.lt) k (flatTensorsInclusion a b (L x)) i).trans (hb k x)),
    fun x _ => ⟨fun _ hp => (tensorExt_eq C.lt (L x) i hp).symm,fun _ => ?_⟩⟩
  exact (mem_flatFields.mp ((L x).val i).property).2

theorem point (L : E →ₗ[ℝ] Point a b)
    (hb : ∀ k x, pointGrade C.lt k (L x) ≤ C.grade k x) :
    SurfaceRep C (fun x => fieldExt C.lt (L x).1) ∧
    SurfaceRep C (fun x => fieldExt C.lt (embedFlat a b (L x).2)) True :=
  ⟨C.field ((LinearMap.fst ℝ _ _).comp L) (fun k x =>
    (le_add_of_nonneg_right (apply_nonneg (flatEquivariantGrade C.lt k) (L x).2)).trans (hb k x)),
   C.variation ((LinearMap.snd ℝ _ _).comp L) (fun k x =>
    (le_add_of_nonneg_left (apply_nonneg (equivariantFieldsGrade C.lt k) (L x).1)).trans (hb k x))⟩

theorem input (L : E →ₗ[ℝ] Data a b)
    (hb : ∀ k x, dataGrade C.lt k (L x) ≤ C.grade k x) :
    SurfaceRep C (fun x => fieldExt C.lt (L x).1) ∧
    TensorRep C (fun x => tensorExt C.lt (L x).2) True :=
  ⟨C.field ((LinearMap.fst ℝ _ _).comp L) (fun k x =>
    (le_add_of_nonneg_right (apply_nonneg (flatTensorsGrade C.lt k) (L x).2)).trans (hb k x)),
   C.tensor ((LinearMap.snd ℝ _ _).comp L) (fun k x =>
    (le_add_of_nonneg_left (apply_nonneg (equivariantFieldsGrade C.lt k) (L x).1)).trans (hb k x))⟩

end Chart
end Manuscript.Relative
