import HyperbolicSpace.Definitions
import Manuscript.Planar.Separation
import Manuscript.Planar.DefinedFrames
import Manuscript.Planar.FixedTwist

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Lemma 5.2 including definedness of the frame in angular coordinates. -/
noncomputable section
open Real Filter
namespace HyperbolicPlane.Profiles.Planar

theorem Separation.defined {F : Family} {δ : ℝ} (h : Separation F δ) (hδ : 0 < δ) :
    DefinedFrames F := by
  intro L hL
  obtain ⟨_,_,he⟩ := h L hL
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and he)
  refine ⟨n,(hn n le_rfl).1,?_⟩
  intro N hN c p hp
  have hi := (hn N hN).1
  have hd := abs_pos.mp (hδ.trans (((hn N hN).2 c p hp).1))
  rw [actual_det] at hd
  have hm := abs_pos.mpr (right_ne_zero_of_mul hd)
  apply abs_pos.mp
  rw [fastFrame_det_scale _ hi]
  have hk := frequency_pos hi c
  positivity

/-- The common jet order and bound are chosen after fixing Ω but before L. -/
theorem angularOrder : Lemma52 := by
  intro s c Ω hc hc1 hΩ ht
  have hg := admissible s hΩ hc hc1
  exact ⟨planar_finiteType (Data s c Ω) hg ht (fixed_twist_finite_type s c Ω hc hc1 hΩ ht),
    (planar_separation (Data s c Ω) hg ht).defined (half_pos (leadingMargin_pos _ hg))⟩

theorem chooseTwist (s : Seed) (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    ∃ Ω > (0 : ℝ), StrongTwist (Data s c Ω) := by
  obtain ⟨Ω,hΩ,_,_,_,h⟩ := exists_twist_finite_type s c hc hc1
  exact ⟨Ω,hΩ,fun cell p hp => (h cell p hp).1⟩

end HyperbolicPlane.Profiles.Planar
