import Manuscript.Representation.Lift
import Manuscript.Relative.CoordinateExt
import Manuscript.Relative.SymmetryTame
import Manuscript.Torus.Tame

/-! The three spaces for the relative submersion. The topology on each
space is that of the Cᵏ seminorms, including both endpoints. -/
noncomputable section
namespace Manuscript.Relative
open Set Hamilton Filter Topology
open scoped ContDiff
open HyperbolicSpace.Annulus (Surface du da du_smooth da_smooth frame denominator
  IsPeriodic IsEquivariant IsInvariant metricVariation linearInverse)
attribute [local instance high] scalar_top

variable {a b : ℝ}

local instance (priority := high) fields_top [u : UniformSpace ↥(equivariantFields a b)] :
    TopologicalSpace ↥(equivariantFields a b) := u.toTopologicalSpace
local instance (priority := high) variations_top [u : UniformSpace ↥(flatEquivariant a b)] :
    TopologicalSpace ↥(flatEquivariant a b) := u.toTopologicalSpace
local instance (priority := high) tensors_top [u : UniformSpace ↥(flatTensors a b)] :
    TopologicalSpace ↥(flatTensors a b) := u.toTopologicalSpace

abbrev Point (a b : ℝ) := ↥(equivariantFields a b) × ↥(flatEquivariant a b)
abbrev Data (a b : ℝ) := ↥(equivariantFields a b) × ↥(flatTensors a b)

def pointGrade (h : a < b) : ℕ → Seminorm ℝ (Point a b) :=
  sumGrading (equivariantFieldsGrade h) (flatEquivariantGrade h)

def dataGrade (h : a < b) : ℕ → Seminorm ℝ (Data a b) :=
  sumGrading (equivariantFieldsGrade h) (flatTensorsGrade h)

def jointGrade (h : a < b) : ℕ → Seminorm ℝ (Point a b × Data a b) :=
  sumGrading (E := Point a b) (F := Data a b) (pointGrade h) (dataGrade h)


structure Model (h : a < b) [UniformSpace ↥(scalars a b)] [UniformSpace ↥(equivariantFields a b)]
    [UniformSpace ↥(flatEquivariant a b)] [UniformSpace ↥(flatTensors a b)] : Prop where
  scalar : tameSpace.{0,0} (scale h)
  fields : tameSpace.{0,0} (E := ↥(equivariantFields a b)) (equivariantFieldsGrade h)
  variations : tameSpace.{0,0} (E := ↥(flatEquivariant a b)) (flatEquivariantGrade h)
  tensors : tameSpace.{0,0} (E := ↥(flatTensors a b)) (flatTensorsGrade h)

theorem model_exists (h : a < b) :
    ∃ (_ : UniformSpace ↥(scalars a b)) (_ : UniformSpace ↥(equivariantFields a b))
      (_ : UniformSpace ↥(flatEquivariant a b)) (_ : UniformSpace ↥(flatTensors a b)), Model h := by
  obtain ⟨s,hs⟩ := (scalar_bare h (fun _ hL => Torus.bare hL)).realize
  obtain ⟨e,he⟩ := (equivariantFields_bare h (fun _ hL => Torus.bare hL)).realize
  obtain ⟨v,hv⟩ := (flatEquivariant_bare h (fun _ hL => Torus.bare hL)).realize
  obtain ⟨t,ht⟩ := (flatTensors_bare h (fun _ hL => Torus.bare hL)).realize
  exact ⟨s,e,v,t,hs,he,hv,ht⟩

variable [UniformSpace ↥(scalars a b)] [UniformSpace ↥(equivariantFields a b)]
  [UniformSpace ↥(flatEquivariant a b)] [UniformSpace ↥(flatTensors a b)] {h : a < b}
namespace Model

theorem points (m : Model h) : tameSpace.{0,0} (E := Point a b) (pointGrade h) :=
  m.fields.prod m.variations

theorem data (m : Model h) : tameSpace.{0,0} (E := Data a b) (dataGrade h) :=
  m.fields.prod m.tensors

theorem joint (m : Model h) : tameSpace.{0,0} (E := Point a b × Data a b) (jointGrade h) :=
  m.points.prod m.data

def atPoints (m : Model h) : Chart a b (Point a b) :=
  ⟨h,pointGrade h,m.points,m.scalar,univ⟩

def atJoint (m : Model h) (W : Set (Point a b)) : Chart a b (Point a b × Data a b) :=
  ⟨h,jointGrade h,m.joint,m.scalar,W ×ˢ univ⟩

end Model

end Manuscript.Relative
