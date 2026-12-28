import Review.CompareEightBounds

/-! Lemma 8.3. The comparison works for each correction field separately.
Each implication of the full statement keeps the same order of derivatives,
chooses a smaller common radius, and uses the transported input and output. -/

noncomputable section

open Set IndependentEight

namespace Manuscript.Relative
open EightComparison

theorem EightComparison.correction_iff {a b : ℝ} {J : Plane → Ambient}
    (hab : a < b) (hJ : smoothCylinder a b J) (D : Plane → Tensor) (V : Plane → Ambient) :
    (Annulus.smoothPeriodic a b (euclid ∘ V) ∧ Annulus.equivariant a b (euclid ∘ V) ∧
      Annulus.flat a b (euclid ∘ V) ∧
      EqOn (Annulus.metric a b (euclid ∘ J + euclid ∘ V))
        (Annulus.metric a b (euclid ∘ J) + D) (strip a b) ∧
      Annulus.immersion a b (euclid ∘ J + euclid ∘ V) ∧
      Annulus.nondegenerate a b (euclid ∘ J + euclid ∘ V)) ↔
    (smoothCylinder a b V ∧ equivariant a b V ∧ flat a b V ∧
      (∀ p ∈ strip a b, metric a b (J + V) p = metric a b J p + D p) ∧
      immersion a b (J + V) ∧ regular a b (J + V)) := by
  rw [smooth_iff, equivariant_iff, euclid_add, immersion_iff hab]
  apply and_congr_right
  intro hV
  have hsum := smooth_add hJ hV
  rw [flat_euclid_iff hab hV, EightComparison.regular_iff hab hsum,
    and_iff_right hsum]
  have hm (p : Plane) (hp : p ∈ strip a b) :
      Annulus.metric a b (euclid ∘ (J + V)) p =
        (Annulus.metric a b (euclid ∘ J) + D) p ↔
      metric a b (J + V) p = metric a b J p + D p := by
    rw [Pi.add_apply, metric_eq hab _ hp, metric_eq hab _ hp]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_left fun _ => ⟨fun h p hp => (hm p hp).mp (h hp),
      fun h _ hp => (hm _ hp).mpr (h _ hp)⟩

theorem lemma83_agrees : relativeAnnulus ↔ IndependentEight.Annulus.lemma83 := by
  constructor
  · intro H a b hab Z
    obtain ⟨Z,rfl⟩ := euclid_onto Z
    intro hZi hZe hZr
    obtain ⟨hZ,hiZ⟩ := (immersion_iff hab).mp hZi
    obtain ⟨k,ε,hε,h⟩ := H a b hab Z hZ (equivariant_iff.mp hZe) hiZ
      ((EightComparison.regular_iff hab hZ).mp hZr)
    refine ⟨k,radius euclid.symm.toContinuousLinearMap ε,radius_pos _ hε,?_⟩
    intro J D
    obtain ⟨J,rfl⟩ := euclid_onto J
    intro hJi hJe hD hJZ hD0
    obtain ⟨hJ,hiJ⟩ := (immersion_iff hab).mp hJi
    obtain ⟨hs,hi,hf⟩ := tensor_iff.mp hD
    obtain ⟨V,hV⟩ := h J D hJ (equivariant_iff.mp hJe) hiJ hs hi hf
      (jets_to_near hab hJ hZ hε hJZ) (tensor_to_near euclid.symm.toContinuousLinearMap hε hD0)
    exact ⟨euclid ∘ V,(correction_iff hab hJ D V).mpr hV⟩
  · intro H a b hab Z hZ hZe hZi hZr
    obtain ⟨k,ε,hε,h⟩ := H a b hab (euclid ∘ Z) ((immersion_iff hab).mpr ⟨hZ,hZi⟩)
      (equivariant_iff.mpr hZe) ((EightComparison.regular_iff hab hZ).mpr hZr)
    refine ⟨k,radius euclid.toContinuousLinearMap ε,radius_pos _ hε,?_⟩
    intro J D hJ hJe hJi hs hi hf hJZ hD0
    obtain ⟨V,hV⟩ := h (euclid ∘ J) D ((immersion_iff hab).mpr ⟨hJ,hJi⟩)
      (equivariant_iff.mpr hJe) (tensor_iff.mpr ⟨hs,hi,hf⟩)
      (near_to_jets hab hJ hZ hε hJZ) (tensor_to_jets euclid.toContinuousLinearMap hε hD0)
    obtain ⟨V,rfl⟩ := euclid_onto V
    exact ⟨V,(correction_iff hab hJ D V).mp hV⟩

end Manuscript.Relative
