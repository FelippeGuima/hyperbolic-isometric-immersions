import Manuscript.Representation.Input

/-! The metric difference on the full source space. Its smoothness
does not require nondegeneracy. -/
noncomputable section
namespace Manuscript.Relative
open Set Hamilton
open scoped ContDiff
open HyperbolicSpace.Annulus (Surface du da du_smooth da_smooth frame denominator
  IsPeriodic IsEquivariant IsInvariant metricVariation linearInverse)

variable {a b : ℝ}

def base (h : a < b) : Point a b →ₗ[ℝ] Surface :=
  (fieldExt h).comp (LinearMap.fst ℝ _ _)

def displacement (h : a < b) : Point a b →ₗ[ℝ] Surface :=
  ((fieldExt h).comp (embedFlat a b)).comp (LinearMap.snd ℝ _ _)

def moved (h : a < b) : Point a b →ₗ[ℝ] Surface := base h + displacement h

theorem moved_eq (h : a < b) (q : Point a b) :
    moved h q = fieldExt h (q.1 + embedFlat a b q.2) := (map_add (fieldExt h) q.1 (embedFlat a b q.2)).symm

theorem base_smooth (h : a < b) (q : Point a b) : ContDiff ℝ ∞ (base h q) :=
  fieldExt_smooth h q.1

theorem displacement_smooth (h : a < b) (q : Point a b) : ContDiff ℝ ∞ (displacement h q) :=
  fieldExt_smooth h (embedFlat a b q.2)

theorem moved_smooth (h : a < b) (q : Point a b) : ContDiff ℝ ∞ (moved h q) :=
  (base_smooth h q).add (displacement_smooth h q)

theorem moved_periodic (h : a < b) (q : Point a b) : IsPeriodic (moved h q) :=
  moved_eq h q ▸ fieldExt_periodic h (q.1 + embedFlat a b q.2)

theorem moved_equiv (h : a < b) (q : Point a b) : IsEquivariant (moved h q) := by
  rw [moved_eq]
  exact fieldExt_equivariant h _

theorem displacement_equiv (h : a < b) (q : Point a b) : IsEquivariant (displacement h q) :=
  fieldExt_equivariant h (embedFlat a b q.2)

def difference (h : a < b) (q : Point a b) : Entries :=
  metricEntries (moved h q) - metricEntries (base h q)

theorem difference_expand (h : a < b) (q : Point a b) :
    difference h q = metricVariation (base h q) (displacement h q) +
      metricEntries (displacement h q) :=
  metric_expand (base_smooth h q) (displacement_smooth h q)

theorem invariant_sub {D G : Entries} (hd : IsInvariant D) (hg : IsInvariant G) :
    IsInvariant (D-G) := by
  intro p i
  simp only [Pi.sub_apply,hd p i,hg p i,mul_sub]

theorem difference_invariant (h : a < b) (q : Point a b) : IsInvariant (difference h q) :=
  invariant_sub (metric_invariant (moved_smooth h q) (moved_equiv h q))
    (metric_invariant (base_smooth h q) (fieldExt_equivariant h q.1))

attribute [local instance high] fields_top variations_top tensors_top
attribute [local instance high] scalar_top
variable [UniformSpace ↥(scalars a b)] [UniformSpace ↥(equivariantFields a b)]
  [UniformSpace ↥(flatEquivariant a b)] [UniformSpace ↥(flatTensors a b)] {h : a < b}

namespace Model

theorem baseRep (m : Model h) : SurfaceRep m.atPoints (base h) :=
  (m.atPoints.point LinearMap.id (fun _ _ => le_rfl)).1

theorem displacementRep (m : Model h) : SurfaceRep m.atPoints (displacement h) True :=
  (m.atPoints.point LinearMap.id (fun _ _ => le_rfl)).2

theorem movedRep (m : Model h) : SurfaceRep m.atPoints (moved h) :=
  fun i => (m.baseRep i).add (m.displacementRep.forget i)

theorem differenceRep (m : Model h) : TensorRep m.atPoints (difference h) True := by
  have hu := m.displacementRep.radial (displacement_smooth h)
  have ha := m.displacementRep.angular (displacement_smooth h)
  intro i
  simp only [difference_expand]
  apply (m.baseRep.variation m.displacementRep (base_smooth h) (displacement_smooth h) i).add
  fin_cases i
  · exact hu.forget.dot hu
  · exact hu.forget.dot ha
  · exact ha.forget.dot ha

end Model
end Manuscript.Relative
