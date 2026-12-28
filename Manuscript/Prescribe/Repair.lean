import Manuscript.Prescribe.Neighborhood

/-! Apply Lemma 8.3 on the fixed flat strip and extend its flat correction
by zero. The whole exterior of the strip is still given by the exact ends. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff Real
open HyperbolicSpace.Annulus
namespace Manuscript.Prescribe.Base

variable (b : Base) {ρ w : Profile} {V : Surface}

def realized (ρ w : Profile) (F : Surface) : Prop :=
  ContDiff ℝ ∞ F ∧ IsPeriodic F ∧ IsEquivariant F ∧
  (∀ p, Join.gram F p = target ρ w p) ∧
  (∀ p : Plane, p.1 < 0 → F p = collar b.δ 0 0 ρ w p) ∧
  ∀ p : Plane, b.T < p.1 → F p = collar b.δ b.T 1 ρ w p

theorem realize (hρ : goodProfile ρ) (hw : goodProfile w)
    (hv : Relative.smoothCylinder 0 b.T V) (he : Relative.equivariant 0 b.T V)
    (hz : Relative.flat 0 b.T V) (hm : ∀ p ∈ Relative.strip 0 b.T,
      Relative.metric 0 b.T (b.patch ρ w + V) p =
        Relative.metric 0 b.T (b.patch ρ w) p + b.defect ρ w p) :
    ∃ F, b.realized ρ w F := by
  let F := b.patch ρ w + Relative.zeroExtend 0 b.T V
  have hs := b.patch_smooth hρ.1 hw.1
  have hF : ContDiff ℝ ∞ F := hs.add (Relative.zeroExtend_smooth b.pos hv.1 hz)
  have h0 (p : Plane) (hp : p ∉ Relative.strip 0 b.T) : F p = b.patch ρ w p := by
    simp only [F,Pi.add_apply,Relative.zeroExtend_eq_zero V hp,add_zero]
  have hl (p : Plane) (hp : p.1 < 0) : F =ᶠ[𝓝 p] collar b.δ 0 0 ρ w := by
    refine EventuallyEq.trans ?_ (b.left_germ ρ w hp.le)
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds hp)] with q hq
    exact h0 q (fun h => (not_le.mpr hq) h.1)
  have hr (p : Plane) (hp : b.T < p.1) : F =ᶠ[𝓝 p] collar b.δ b.T 1 ρ w := by
    refine EventuallyEq.trans ?_ (b.right_germ ρ w hp.le)
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hp)] with q hq
    exact h0 q (fun h => (not_le.mpr hq) h.2)
  refine ⟨F,hF,?_,?_,?_,fun p hp => (hl p hp).eq_of_nhds,fun p hp => (hr p hp).eq_of_nhds⟩
  · intro u t
    exact congrArg₂ (· + ·) (b.patch_periodic ρ w u t) (Join.periodic_zeroExtend hv u t)
  · intro p i
    simp only [F,Pi.add_apply,b.patch_equivariant ρ w p i,
      Join.equivariant_zeroExtend he p i,mul_add]
  · intro p
    rcases lt_or_ge p.1 0 with hp|hp
    · rw [← collar_metric hρ hw b.δ 0 0 p]
      unfold Join.gram
      rw [(hl p hp).fderiv_eq]
    rcases lt_or_ge b.T p.1 with hp'|hp'
    · rw [← collar_metric hρ hw b.δ b.T 1 p]
      unfold Join.gram
      rw [(hr p hp').fderiv_eq]
    have hmem : p ∈ Relative.strip 0 b.T := ⟨hp,hp'⟩
    have eq : EqOn (b.patch ρ w + V) F (Relative.strip 0 b.T) :=
      fun _ h => by simp only [F,Pi.add_apply,Relative.zeroExtend_eq V h]
    rw [← Join.metric_eq_gram b.pos hF eq hmem,hm p hmem,
      Join.metric_eq_gram b.pos hs (fun _ _ => rfl) hmem,defect]
    abel

theorem eventually_realized (h : Relative.relativeAnnulus)
    {ι : Type} {L : Filter ι} {R W : ι → Profile}
    (hr : JetLimit L R one) (hw : JetLimit L W one)
    (hR : ∀ᶠ i in L, goodProfile (R i)) (hW : ∀ᶠ i in L, goodProfile (W i)) :
    ∀ᶠ i in L, ∃ F, b.realized (R i) (W i) F := by
  have hi : Relative.immersion 0 b.T b.Z := by
    intro p hp
    rw [Join.within_deriv b.pos b.smooth (fun _ _ => rfl) hp]
    exact (b.valid p hp).1.injective
  have hz : Relative.regular 0 b.T b.Z :=
    (Join.regular_iff b.pos b.smooth (fun _ _ => rfl) (fun p hp => (b.valid p hp).1)).mpr b.valid
  obtain ⟨k,ε,hε,happly⟩ := h 0 b.T b.pos b.Z (Join.cylinder_of_periodic b.smooth b.period)
    (Join.equivariant_of_global b.equiv) hi hz
  filter_upwards [hR,hW,b.eventual_data hr hw k hε] with i hρ hw' hdata
  obtain ⟨V,hv,he,hflat,hm,_,_⟩ := happly (b.patch (R i) (W i)) (b.defect (R i) (W i))
    (Join.cylinder_of_periodic (b.patch_smooth hρ.1 hw'.1) (b.patch_periodic _ _))
    (Join.equivariant_of_global (b.patch_equivariant _ _)) hdata.1
    (Join.cylinder_of_periodic (b.defect_smooth hρ hw') (b.defect_periodic _ _))
    (b.defect_invariant hρ hw') (b.defect_flat hρ hw') hdata.2.1 hdata.2.2
  exact b.realize hρ hw' hv he hflat hm

end Manuscript.Prescribe.Base
