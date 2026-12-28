import Manuscript.Representation.Frame

/-! Compactness and a C⁰ variation bound yield a common lower bound
on the entire lift, with a single neighborhood for both determinants. -/
noncomputable section
namespace Manuscript.Relative
open Set Hamilton
open scoped ContDiff
attribute [local instance high] scalar_top

variable {a b : ℝ} [UniformSpace ↥(scalars a b)]
  {E : Type} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
open HyperbolicSpace.Annulus (Surface du da du_apply da_apply du_smooth da_smooth
  frame coefficient scalarWeight denominator scalarQ scalarF scalarV frameData linearInverse
  metricVariation IsPeriodic IsEquivariant IsInvariant)
variable {C : Chart a b E} {J K : E → Surface} {P : Prop}
open Filter Topology

omit [UniformSpace ↥(scalars a b)] in
theorem scalar_margin (h : a < b) (F : scalars a b)
    (hf : ∀ p ∈ strip a b, F.val p ≠ 0) :
    ∃ δ > (0:ℝ), ∀ p ∈ strip a b, δ ≤ |F.val p| := by
  let S := Icc a b ×ˢ Icc 0 (2*Real.pi)
  have hs : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hi : S ⊆ strip a b := fun _ hp => hp.1
  have hn : S.Nonempty := ⟨(a,0),⟨le_rfl,h.le⟩,le_rfl,Real.two_pi_pos.le⟩
  obtain ⟨p,hp,hmin⟩ := hs.exists_isMinOn hn ((scalar_smooth F).1.continuousOn.abs.mono hi)
  refine ⟨|F.val p|,abs_pos.mpr (hf p (hi hp)),fun q hq => ?_⟩
  have ht : Function.Periodic (fun t => F.val (q.1,t)) (2*Real.pi) :=
    fun t => (scalar_smooth F).2 (q.1,t) hq
  obtain ⟨u,hu,he⟩ := ht.exists_mem_Ico₀ Real.two_pi_pos q.2
  change F.val q = F.val (q.1,u) at he
  rw [he]
  exact hmin (show (q.1,u) ∈ S from ⟨hq,hu.1,hu.2.le⟩)

theorem Rep.margin {f : E → Plane → ℝ} (hf : Rep C f) {x : E}
    (hx : C.region ∈ 𝓝 x) (hn : ∀ p ∈ strip a b, f x p ≠ 0) :
    ∃ δ > (0:ℝ), ∃ W ∈ 𝓝 x, W ⊆ C.region ∧ ∀ y ∈ W, ∀ p ∈ strip a b, δ ≤ |f y p| := by
  obtain ⟨L,hL,hl⟩ := hf
  obtain ⟨δ,hδ,hd⟩ := scalar_margin C.lt (L x) (fun p hp => by
    rw [(hl x (mem_of_mem_nhds hx)).1 hp]; exact hn p hp)
  have hc : Continuous L := continuousOn_univ.mp (hL 0).tame.1
  have hh := (C.target.2.2.2.2.1.tendsto_nhds L (L x)).mp
    (hc.continuousAt (x := x)).tendsto 0 (δ/2) (half_pos hδ)
  refine ⟨δ/2,half_pos hδ,_,inter_mem hx hh,inter_subset_left,?_⟩
  intro y hy p hp
  rw [← (hl y hy.1).1 hp]
  have hle := (value_le_grade C.lt 0 (L y-L x) hp).trans_lt hy.2
  change ‖(L y).val p - (L x).val p‖ < δ/2 at hle
  rw [Real.norm_eq_abs] at hle
  linarith [hd p hp,abs_sub_abs_le_abs_sub ((L x).val p) ((L y).val p),
    abs_sub_comm ((L x).val p) ((L y).val p)]

def Margin (a b δ : ℝ) (F : Surface) : Prop :=
  ∀ p ∈ strip a b, δ ≤ |(frame F p).det| ∧ δ ≤ |denominator F p|

omit [UniformSpace ↥(scalars a b)] in
theorem Margin.good {F : Surface} {δ : ℝ} (h : Margin a b δ F) (hδ : 0 < δ) :
    ∀ p ∈ strip a b, (frame F p).det ≠ 0 ∧ denominator F p ≠ 0 :=
  fun p hp => ⟨abs_pos.mp (hδ.trans_le (h p hp).1),abs_pos.mp (hδ.trans_le (h p hp).2)⟩

theorem SurfaceRep.margins (h : SurfaceRep C J) (hj : ∀ x, ContDiff ℝ ∞ (J x)) {x : E}
    (hx : C.region ∈ 𝓝 x)
    (hn : ∀ p ∈ strip a b, (frame (J x) p).det ≠ 0 ∧ denominator (J x) p ≠ 0) :
    ∃ δ > (0:ℝ), ∃ W ∈ 𝓝 x, W ⊆ C.region ∧ ∀ y ∈ W, Margin a b δ (J y) := by
  obtain ⟨δ,hδ,V,hV,hs,hv⟩ := (h.frame_det hj).margin hx (fun p hp => (hn p hp).1)
  have hr := h.restrict hs
  obtain ⟨γ,hγ,W,hW,hs',hw⟩ := (hr.denom hj hδ hv).margin
    (x := x) hV (fun p hp => (hn p hp).2)
  refine ⟨min δ γ,lt_min hδ hγ,W,hW,hs'.trans hs,fun y hy p hp => ?_⟩
  exact ⟨(min_le_left _ _).trans (hv y (hs' hy) p hp),
    (min_le_right _ _).trans (hw y hy p hp)⟩

end Manuscript.Relative
