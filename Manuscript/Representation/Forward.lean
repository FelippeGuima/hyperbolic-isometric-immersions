import Manuscript.Representation.Metric

/-! The forward map and its exact coordinate formula on the strip. -/
noncomputable section
namespace Manuscript.Relative
open Set Hamilton
open scoped ContDiff
open HyperbolicSpace.Annulus (Surface du da du_smooth da_smooth frame denominator
  IsPeriodic IsEquivariant IsInvariant metricVariation linearInverse)

variable {a b : ℝ}

def Forward (h : a < b) (Φ : Point a b → Data a b) : Prop :=
  ∀ q, (Φ q).1 = q.1 ∧ ∀ i p, p ∈ strip a b →
    ((Φ q).2.val i).val p = difference h q i p

attribute [local instance high] fields_top variations_top tensors_top
attribute [local instance high] scalar_top parity_top
variable [UniformSpace ↥(scalars a b)] [UniformSpace ↥(equivariantFields a b)]
  [UniformSpace ↥(flatEquivariant a b)] [UniformSpace ↥(flatTensors a b)] {h : a < b}

abbrev pointNorm (h : a < b) (k : ℕ) (x : Point a b) := pointGrade h k x
abbrev dataNorm (h : a < b) (k : ℕ) (x : Data a b) := dataGrade h k x
abbrev jointNorm (h : a < b) (k : ℕ) (x : Point a b × Data a b) := jointGrade h k x

namespace Model

theorem forward (m : Model h) :
    ∃ Φ : Point a b → Data a b, Forward h Φ ∧
      smoothTameOn (pointNorm h) (dataNorm h) univ Φ := by
  letI : UniformSpace ↥(FlatParity a b 3) := inferInstanceAs (UniformSpace ↥(flatTensors a b))
  obtain ⟨L,hL,hl⟩ := lift_parity (m := 3) (C := m.atPoints)
    (f := fun i q => difference h q i) m.tensors isOpen_univ m.differenceRep
    (fun q _ p _ i => difference_invariant h q p i)
  refine ⟨fun q => (q.1,L q),fun q => ⟨rfl,fun i p hp => hl q trivial p hp i⟩,
    smoothTameOn_of_smoothTo m.points m.data fun n => ?_⟩
  have h₁ := SmoothTo.linear n m.points m.fields
    (LinearMap.fst ℝ ↥(equivariantFields a b) ↥(flatEquivariant a b)) ⟨0,0,fun k _ =>
      ⟨1,one_pos,fun x => by
        rw [one_mul,Nat.add_zero]
        exact le_add_of_nonneg_right (apply_nonneg (flatEquivariantGrade h k) x.2)⟩⟩ isOpen_univ
  exact h₁.prodMk (hL n) m.points.grading

theorem open_margins (m : Model h) (Z : equivariantFields a b)
    (hz : ∀ p ∈ strip a b, (frame (fieldExt h Z) p).det ≠ 0 ∧
      denominator (fieldExt h Z) p ≠ 0) :
    ∃ δ > (0:ℝ), ∃ W : Set (Point a b), IsOpen W ∧ (Z,0) ∈ W ∧
      ∀ q ∈ W, Margin a b δ (base h q) ∧ Margin a b δ (moved h q) := by
  have hn : moved h (Z,0) = fieldExt h Z := by rw [moved_eq]; simp
  obtain ⟨δ,hδ,V,hV,_,hv⟩ := m.baseRep.margins (base_smooth h)
    (x := (Z,0)) Filter.univ_mem hz
  obtain ⟨γ,hγ,U,hU,_,hu⟩ := m.movedRep.margins (moved_smooth h)
    (x := (Z,0)) Filter.univ_mem (by rw [hn]; exact hz)
  obtain ⟨W,hs,ho,hw⟩ := mem_nhds_iff.mp (Filter.inter_mem hV hU)
  refine ⟨min δ γ,lt_min hδ hγ,W,ho,hw,fun q hq => ?_⟩
  have hv' := hv q (hs hq).1
  have hu' := hu q (hs hq).2
  exact ⟨fun p hp => ⟨(min_le_left _ _).trans (hv' p hp).1,(min_le_left _ _).trans (hv' p hp).2⟩,
    fun p hp => ⟨(min_le_right _ _).trans (hu' p hp).1,(min_le_right _ _).trans (hu' p hp).2⟩⟩

end Model
end Manuscript.Relative
