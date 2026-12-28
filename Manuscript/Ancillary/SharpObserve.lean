import HyperbolicSpace.Definitions
import Manuscript.Ancillary.SharpDatum

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! §5. Apply a smooth observation defined only where the frame is
invertible. The cutoff is identically one on a neighborhood of every
active point for all sufficiently large frequencies. -/

noncomputable section
open Filter Real
open scoped Topology ContDiff
namespace HyperbolicPlane.Profiles.Planar

open private frame_entry_smooth determinant_smooth from Manuscript.Planar.Stability

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem jet_germ {p : Plane} (w : List (Fin 2)) {f g : Plane → E}
    (h : f =ᶠ[𝓝 p] g) : orderedJet w f p = orderedJet w g p := by
  induction w generalizing f g with
  | nil => exact h.eq_of_nhds
  | cons i w ih =>
    apply ih (f := partialD i f) (g := partialD i g)
    filter_upwards [h.fderiv (𝕜 := ℝ)] with u hu
    rw [partialD,partialD,hu]

theorem SharpLimit.congr {f f' : ℕ → Cell → Plane → E} {b b' : Cell → Plane → E}
    (h : SharpLimit f b)
    (hf : ∀ᶠ n : ℕ in atTop, ∀ c (p : Plane), belongs c p.1 → f n c =ᶠ[𝓝 p] f' n c)
    (hb : ∀ c (p : Plane), belongs c p.1 → b c =ᶠ[𝓝 p] b' c) :
    SharpLimit f' b' := by
  intro w ε hε
  filter_upwards [h w ε hε,hf] with n hn hf'
  intro c p hp
  rw [← jet_germ w (hf' c p hp),← jet_germ w (hb c p hp)]
  exact hn c p hp

private def cutoffObservation (δ : ℝ) (O : CramerInput → E) (q : CramerInput) :=
  smoothTransition (((observationFrame q).det ^ 2 - δ ^ 2) / δ ^ 2) • O q

private theorem cutoff_smooth {δ : ℝ} (hδ : 0 < δ) (O : CramerInput → E)
    (hO : ∀ q, (observationFrame q).det ≠ 0 → ContDiffAt ℝ ∞ O q) :
    ContDiff ℝ ∞ (cutoffObservation δ O) := by
  have hd := determinant_smooth _ frame_entry_smooth
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq : (observationFrame q).det = 0
  · apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
    filter_upwards [((hd.pow 2).continuous.continuousAt (x := q)).eventually
      (gt_mem_nhds (show (observationFrame q).det^2 < δ^2 by rw [hq,zero_pow (by decide)]; positivity))] with v hv
    simp only [cutoffObservation,smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv.le) (sq_nonneg δ)),zero_smul]
  · exact (smoothTransition.contDiff.comp (((hd.pow 2).sub contDiff_const).div_const _)).contDiffAt.smul
      (hO q hq)

private theorem cutoff_agrees {δ : ℝ} (hδ : 0 < δ) (O : CramerInput → E)
    {p : Plane} {f : Plane → CramerInput} (hf : Continuous f)
    (hp : 2 * δ < |(observationFrame (f p)).det|) :
    cutoffObservation δ O ∘ f =ᶠ[𝓝 p] O ∘ f := by
  have hc := ((determinant_smooth _ frame_entry_smooth).continuous.comp hf).abs
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hp)] with u hu
  have hu' := pow_le_pow_left₀ (by positivity : 0 ≤ 2*δ) hu.le 2
  change (2*δ)^2 ≤ |(observationFrame (f u)).det|^2 at hu'
  rw [sq_abs] at hu'
  have hs : 1 ≤ ((observationFrame (f u)).det ^ 2 - δ ^ 2) / δ ^ 2 :=
    (one_le_div (by positivity)).mpr (by nlinarith)
  simp only [Function.comp_apply,cutoffObservation,smoothTransition.one_of_one_le hs,one_smul]

theorem paperModel_det (g : Geometry) (c : Cell) (p : Plane) :
    (observationFrame (paperModel g c p)).det = (referenceRows (inCell g c) p).det := by
  rw [paperModel,model_det _ (cosh_pos _),div_self (cosh_pos _).ne',one_mul]

theorem paperModel_margin (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (ht : StrongTwist g) (c : Cell) (p : Plane) (hp : belongs c p.1) :
    4 * leadingMargin g ≤ |(observationFrame (paperModel g c p)).det| := by
  rw [paperModel_det]
  convert referenceRows_det_lower (g := inCell g c) hg p (ht c p hp) using 1
  simp only [leadingMargin,inCell]
  ring

theorem paper_observation (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (ht : StrongTwist g) (L : ℕ) (hL : 1 ≤ L)
    (O : CramerInput → E) (hO : ∀ q, (observationFrame q).det ≠ 0 → ContDiffAt ℝ ∞ O q) :
    let F := (constructed g.seed g.speed g.c g.E).F L
    SharpLimit (fun n c => O ∘ paperDatum (F n) n c) (fun c => O ∘ paperModel g c) := by
  have h := paperDatum_limit g hg L hL
  have hd := h.observe _ (determinant_smooth _ frame_entry_smooth)
  have ha := leadingMargin_pos g hg
  apply SharpLimit.congr (h.observe _ (cutoff_smooth ha O hO)).close
  · filter_upwards [hd.close [] _ ha] with n hn
    intro c p hp
    apply cutoff_agrees ha O (h.regular n c).continuous
    have hi := hn c p hp
    simp only [orderedJet,Function.comp_apply,Real.dist_eq] at hi
    have hz := abs_sub_abs_le_abs_sub (observationFrame (paperModel g c p)).det
      (observationFrame (paperDatum ((constructed g.seed g.speed g.c g.E).F L n) n c p)).det
    rw [abs_sub_comm] at hi
    linarith only [hi,hz,paperModel_margin g hg ht c p hp,ha]
  · intro c p hp
    exact cutoff_agrees ha O (h.bounded.smooth c).continuous
      (by linarith only [ha,paperModel_margin g hg ht c p hp])

end HyperbolicPlane.Profiles.Planar
