import HyperbolicPlane.LeadingConnection
/-! Smoothness and uniform bounds for the time coefficients entering (5.10). -/
noncomputable section
open Real
open scoped ContDiff Matrix
namespace HyperbolicPlane.Profiles
open private model_gram from HyperbolicPlane.LeadingConnection
open private protectedRecip_smooth protectedRecip_eq from HyperbolicPlane.CramerObservation

private theorem conn_jet (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (c : Cell) :
    ContDiff ℝ ∞ (connectionK g c) ∧ ContDiff ℝ ∞ (connectionL g c) := by
  let Y := seedY g.seed g.c
  let U := fun u => modelTangent g c (u,0)
  have hY := seedY_smooth g.seed g.c
  have hU : ContDiff ℝ ∞ U := ((modelTangent_growth g hg).smooth c).comp (contDiff_id.prodMk contDiff_const)
  have hs (a b : ℝ → V 4) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
      ContDiff ℝ ∞ (fun t => dot (a t) (b t)) := by unfold dot; fun_prop
  have hyu : ContDiff ℝ ∞ (fun t => tangentGram (Y t) (U t)) :=
    ((hs _ _ hY hY).mul (hs _ _ hU hU)).sub ((hs _ _ hY hU).pow 2)
  have h (x : ℝ → V 4) (hx : ContDiff ℝ ∞ x) : ContDiff ℝ ∞ (fun t => tangentCoefficient (Y t) (U t) (x t)) :=
    (((hs _ _ hY hY).mul (hs _ _ hU hx)).sub ((hs _ _ hY hU).mul (hs _ _ hY hx))).div hyu
      (fun t => by rw [show tangentGram (Y t) (U t) = _ from model_gram g hg c t 0]; positivity)
  exact ⟨h (deriv Y) (contDiff_infty_iff_deriv.mp hY).2,h (deriv U) (contDiff_infty_iff_deriv.mp hU).2⟩

theorem connectionK_bound (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) :
    ∃ B > (0:ℝ), ∀ c t, belongs c t → |connectionK g c t| ≤ B := by
  let O := fun w : (V 4 × V 4) × V 4 =>
    (dot w.1.1 w.1.1 * dot w.1.2 w.2 - dot w.1.1 w.1.2 * dot w.1.1 w.2) * protectedRecip (1/16) (tangentGram w.1.1 w.1.2)
  have hrec := (protectedRecip_smooth (1/16)).continuous
  have hO : Continuous O := by unfold O tangentGram dot; fun_prop
  obtain ⟨B,hB,H⟩ := leadingFrame_bound g hg
  obtain ⟨K,HK⟩ := (isCompact_closedBall (0:(V 4 × V 4) × V 4) B).exists_bound_of_continuousOn hO.continuousOn
  refine ⟨max 1 K,zero_lt_one.trans_le (le_max_left ..),fun c t ht => ?_⟩
  let Y := seedY g.seed g.c t
  let U := modelTangent g c (t,0)
  let C := deriv (seedY g.seed g.c) t
  have hb := H c (t,0) ht
  have hr (i : Fin 4) := (norm_le_pi_norm (leadingRows g c (t,0)) i).trans hb
  have hm : ((Y,U),C) ∈ Metric.closedBall (0:(V 4 × V 4) × V 4) B := by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def]
    exact max_le (max_le (hr 0) (hr 2)) (hr 1)
  have hd : 1/16 ≤ |tangentGram Y U| := by
    rw [model_gram g hg,abs_of_nonneg (sq_nonneg _)]
    have hh := (centeredTarget_det_bounds g.seed g.c c (t,0) ht).1
    rw [Gauss.scaledShear_det _ (cosh_pos _).ne',← div_pow] at hh
    exact hh
  have he : connectionK g c t = O ((Y,U),C) := by
    change _ = _ * protectedRecip (1/16) (tangentGram Y U)
    rw [protectedRecip_eq (by norm_num) hd]
    rfl
  rw [he]
  exact (HK _ hm).trans (le_max_right ..)

end HyperbolicPlane.Profiles
