import Manuscript.Representation.Derivative
import Manuscript.Hamilton.Quadratic
import Manuscript.Hamilton.Theorem
import Manuscript.Hamilton.Ball

/-! Local surjectivity of the relative metric problem at every regular
equivariant reference field. The derivative is verified using the exact
quadratic remainder, in the actual target subspace. -/
noncomputable section
namespace Manuscript.Relative
open Set Hamilton
open scoped ContDiff
open HyperbolicSpace.Annulus (Surface du da du_smooth da_smooth frame denominator
  IsPeriodic IsEquivariant IsInvariant metricVariation linearInverse)

variable {a b : ℝ}
open Filter Topology

variable {h : a < b} {W : Set (Point a b)} {R : Point a b × Data a b → Point a b}
  {Φ : Point a b → Data a b} {δ : ℝ} {q : Point a b}

theorem Forward.center (hf : Forward h Φ) (Z : equivariantFields a b) :
    Φ (Z,0) = (Z,0) := by
  apply Prod.ext (hf _).1
  apply flatParity_ext (n := 3)
  intro p hp i
  rw [(hf _).2 i p hp]
  have hz : moved h (Z,0) = base h (Z,0) := by
    rw [moved_eq]
    change fieldExt h (Z + embedFlat a b 0) = fieldExt h Z
    rw [map_zero,add_zero]
  rw [difference,hz,sub_self]
  rfl

theorem Forward.taylor (hf : Forward h Φ) (hb : Backward h W R)
    (hq : q ∈ W) (hd : 0 < δ) (hm : Margin a b δ (moved h q)) (d : Data a b) :
    ∃ r : Data a b, ∀ t : ℝ, Φ (q + t • R (q,d)) = Φ q + t • d + t^2 • r := by
  let z := R (q,d)
  refine ⟨(0,(Φ z).2),fun t => ?_⟩
  apply Prod.ext
  · rw [(hf _).1]
    simp only [Prod.fst_add,Prod.smul_fst,(hf q).1,(hb q hq d).1,smul_zero,add_zero]
  apply flatParity_ext (n := 3)
  intro p hp i
  change ((Φ (q + t • z)).2.val i).val p = ((Φ q).2.val i).val p +
    t * (d.2.val i).val p + t^2 * ((Φ z).2.val i).val p
  rw [(hf _).2 i p hp,(hf _).2 i p hp,(hf _).2 i p hp,difference_taylor]
  have hr : linearized h q z i p = (d.2.val i).val p :=
    (hb.right hq hd hm d i hp).trans (tensorExt_eq h d.2 i hp)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hr]

attribute [local instance high] fields_top variations_top tensors_top
attribute [local instance high] scalar_top
variable [UniformSpace ↥(scalars a b)] [UniformSpace ↥(equivariantFields a b)]
  [UniformSpace ↥(flatEquivariant a b)] [UniformSpace ↥(flatTensors a b)]

namespace Model

theorem onto (m : Model h) (Z : equivariantFields a b)
    (hz : ∀ p ∈ strip a b, (frame (fieldExt h Z) p).det ≠ 0 ∧
      denominator (fieldExt h Z) p ≠ 0) :
    ∃ k : ℕ, ∃ r > (0:ℝ), ∀ d : Data a b, dataGrade h k (d-(Z,0)) ≤ r →
    ∃ q : Point a b, q.1 = d.1 ∧ (∀ i p, p ∈ strip a b → difference h q i p = (d.2.val i).val p) ∧
      ∀ p ∈ strip a b, (frame (moved h q) p).det ≠ 0 ∧ denominator (moved h q) p ≠ 0 := by
  obtain ⟨δ,hδ,U,ho,hz',hu⟩ := m.open_margins Z hz
  obtain ⟨Φ,hf,hΦ⟩ := m.forward
  obtain ⟨R,hb,hR⟩ := m.backward ho hδ (fun x hx => (hu x hx).2)
  have him := Hamilton.submersion (Point a b) (Data a b) (pointGrade h) (dataGrade h)
    m.points m.data univ Φ (Z,0) isOpen_univ trivial hΦ
    ⟨U,R,ho,hz',subset_univ _,hR,fun x hx =>
      ⟨hb.linear hx hδ (hu x hx).2,fun d => hasVariation_quadratic m.data
        (hf.taylor hb hx hδ (hu x hx).2 d)⟩⟩ U (ho.mem_nhds hz')
  rw [hf.center Z,inter_univ] at him
  obtain ⟨k,r,hr,ha⟩ := m.data.ball him
  refine ⟨k,r,hr,fun d hd => ?_⟩
  obtain ⟨q,hq,rfl⟩ := ha d hd
  exact ⟨q,(hf q).1.symm,fun i p hp => ((hf q).2 i p hp).symm,(hu q hq).2.good hδ⟩

end Model
end Manuscript.Relative
