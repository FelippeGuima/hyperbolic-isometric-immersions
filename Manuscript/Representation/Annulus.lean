import Manuscript.Representation.Apply
import Manuscript.Relative.Regular

/-! Lemma 8.3 in the original coordinates of the reviewed statement. -/
noncomputable section
namespace Manuscript.Relative
open Set Hamilton
open scoped ContDiff
open HyperbolicSpace.Annulus (Surface du da du_smooth da_smooth frame denominator
  IsPeriodic IsEquivariant IsInvariant metricVariation linearInverse)

variable {a b : ℝ}

theorem field_pack (h : a < b) {J : Surface} (hj : smoothCylinder a b J)
    (he : equivariant a b J) : EqOn J (fieldExt h (packField h hj he)) (strip a b) := by
  intro p hp
  exact funext fun i => ((fieldExt_eq h _ i hp).trans (packField_eq h hj he i hp)).symm

theorem unpack_metric (h : a < b) {J : Surface} {D : Plane → Tensor} {q : Point a b}
    (he : EqOn J (base h q) (strip a b)) (hi : invariantSymmetric a b D)
    (hd : ∀ i p, p ∈ strip a b → difference h q i p = tensorEntry i (D p))
    (p : Plane) (hp : p ∈ strip a b) :
    metric a b (J + fieldValue q.2) p = metric a b J p + D p := by
  have hk : EqOn (J + fieldValue q.2) (moved h q) (strip a b) :=
    fun x hx => congrArg₂ (· + ·) (he hx)
      (show fieldValue q.2 x = displacement h q x from funext fun i =>
        (fieldExt_eq h (embedFlat a b q.2) i hx).symm)
  have de {F G : Surface} (hg : ContDiff ℝ ∞ G) (e : EqOn F G (strip a b)) :
      fderivWithin ℝ F (strip a b) p = fderiv ℝ G p := by
    rw [fderivWithin_congr e (e hp), (hg.differentiable (by simp) p).fderivWithin
      (strip_uniqueDiff h p hp)]
  have H (i : Fin 3) : metricEntries (moved h q) i p =
      metricEntries (base h q) i p + tensorEntry i (D p) :=
    (sub_eq_iff_eq_add'.mp (hd i p hp))
  funext i j
  simp only [metric,de (moved_smooth h q) hk,de (base_smooth h q) he,Pi.add_apply]
  fin_cases i <;> fin_cases j
  · exact H 0
  · exact H 1
  · change da (moved h q) p ⬝ᵥ du (moved h q) p =
      da (base h q) p ⬝ᵥ du (base h q) p + D p 1 0
    rw [dotProduct_comm (da (moved h q) p), dotProduct_comm (da (base h q) p), (hi p hp 1 0).1]
    exact H 1
  · exact H 2

theorem relative : relativeAnnulus := by
  intro a b h Z hz he hi hr
  obtain ⟨us,ue,uv,ut,m⟩ := model_exists h
  have hg := (regular_iff h (fieldExt_smooth h _) (field_pack h hz he)).mp ⟨hi,hr⟩
  obtain ⟨k,r,h₀,ho⟩ := m.onto (packField h hz he) hg
  have hε : 0 < r/7 := by positivity
  refine ⟨k,r/7,hε,?_⟩
  intro J D hj hej _ hd hid hflat hn hn'
  let d : Data a b := (packField h hj hej,packTensor h hd hid hflat)
  have hb : dataGrade h k (d - (packField h hz he,0)) ≤ r := by
    change equivariantFieldsGrade h k (packField h hj hej - packField h hz he) +
      flatTensorsGrade h k (packTensor h hd hid hflat - 0) ≤ r
    erw [sub_zero (packTensor h hd hid hflat)]
    exact (add_le_add (packField_bound h hj hej hz he hε hn)
      (packTensor_bound h hd hid hflat hε hn')).trans (by linarith)
  obtain ⟨q,hq,hD,hreg⟩ := ho d hb
  have hJ : EqOn J (base h q) (strip a b) := by
    change EqOn J (fieldExt h q.1) _
    rw [hq]
    exact field_pack h hj hej
  have hK : EqOn (J + fieldValue q.2) (moved h q) (strip a b) :=
    fun x hx => congrArg₂ (· + ·) (hJ hx)
      (show fieldValue q.2 x = displacement h q x from funext fun i =>
        (fieldExt_eq h (embedFlat a b q.2) i hx).symm)
  exact ⟨fieldValue q.2,fieldValue_smooth _,fieldValue_equivariant _,fieldValue_flat h _,
    unpack_metric h hJ hid (fun i p hp => (hD i p hp).trans (packTensor_eq h hd hid hflat i hp)),
    (regular_iff h (moved_smooth h q) hK).mpr hreg⟩

end Manuscript.Relative
