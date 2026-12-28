import HyperbolicSpace.Definitions
import Manuscript.Ancillary.SharpObserve

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! §5. The actual inverse of the pointwise normalized frame, uniformly
bounded on active strips in every prescribed derivative order. -/

noncomputable section
open Filter Real
open scoped ContDiff Topology
namespace HyperbolicPlane.Profiles.Planar

open private frame_entry_smooth determinant_smooth from Manuscript.Planar.Stability
open private cutoffObservation cutoff_smooth cutoff_agrees jet_germ from Manuscript.Ancillary.SharpObserve

private theorem frameInverse_smoothAt (q : CramerInput) (hd : (observationFrame q).det ≠ 0) :
    ContDiffAt ℝ ∞ frameInverse q := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  have hadj : ContDiff ℝ ∞ (fun q => (observationFrame q).adjugate i j) := by
    simp only [Matrix.adjugate_apply]
    apply determinant_smooth
    intro k m
    by_cases hk : k = j
    · subst k; simp only [Matrix.updateRow_self]; exact contDiff_const
    · simpa [Matrix.updateRow_ne hk] using frame_entry_smooth k m
  simp only [frameInverse,Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact ((determinant_smooth _ frame_entry_smooth).contDiffAt.inv hd).mul hadj.contDiffAt

theorem paper_inverse_limit (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (ht : StrongTwist g) (L : ℕ) (hL : 1 ≤ L) :
    let F := (constructed g.seed g.speed g.c g.E).F L
    SharpLimit (fun n c => frameInverse ∘ paperDatum (F n) n c)
      (fun c => frameInverse ∘ paperModel g c) :=
  paper_observation g hg ht L hL frameInverse frameInverse_smoothAt

theorem paper_inverse_bound (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (ht : StrongTwist g) (L : ℕ) (hL : 1 ≤ L) (w : List (Fin 2)) :
    let F := (constructed g.seed g.speed g.c g.E).F L
    ∃ B > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ c (p : Plane), belongs c p.1 →
      (observationFrame (paperDatum (F n) n c p)).det ≠ 0 ∧
      ‖orderedJet w (frameInverse ∘ paperDatum (F n) n c) p‖ ≤ B := by
  let F := (constructed g.seed g.speed g.c g.E).F L
  have ha := leadingMargin_pos g hg
  have h := paperDatum_limit g hg L hL
  have hd := h.observe _ (determinant_smooth _ frame_entry_smooth)
  have hb := h.observe _ (cutoff_smooth ha frameInverse frameInverse_smoothAt)
  obtain ⟨C,hC⟩ := hb.bounded.jets w
  refine ⟨|C| + 1,by positivity,?_⟩
  filter_upwards [hd.close [] _ ha, (paper_inverse_limit g hg ht L hL) w 1 zero_lt_one]
    with n hn hnear
  intro c p hp
  have hm := paperModel_margin g hg ht c p hp
  have hu := hn c p hp
  simp only [orderedJet,Function.comp_apply,Real.dist_eq] at hu
  have hne : (observationFrame (paperDatum (F n) n c p)).det ≠ 0 := by
    apply abs_pos.mp
    have hz := abs_sub_abs_le_abs_sub (observationFrame (paperModel g c p)).det
      (observationFrame (paperDatum (F n) n c p)).det
    rw [abs_sub_comm] at hu
    unfold F at *
    linarith only [hm,hz,hu,ha]
  refine ⟨hne,?_⟩
  have hx := hC c p hp
  rw [jet_germ w (cutoff_agrees ha frameInverse (h.bounded.smooth c).continuous
    (p := p) (by linarith only [ha,hm]))] at hx
  have ht' := hnear c p hp
  rw [dist_eq_norm] at ht'
  exact (norm_le_norm_sub_add _ (orderedJet w (frameInverse ∘ paperModel g c) p)).trans
    (by linarith only [ht',hx,le_abs_self C])

end HyperbolicPlane.Profiles.Planar
