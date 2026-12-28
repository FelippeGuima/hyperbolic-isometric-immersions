import HyperbolicSpace.Definitions
import Manuscript.Planar.TangentLimits

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Convergence of the rescaled Cramer data with every fixed derivative. -/
noncomputable section
open Filter Real
open scoped ContDiff Topology
namespace HyperbolicPlane.Profiles.Planar
open private tangent_smooth from HyperbolicPlane.FrameConvergence
open private partial_const_smul from HyperbolicPlane.PhysicalScaling

def limitData (g : Geometry) (c : Cell) : Plane → CramerInput :=
  modelDatum (inCell g c) (cosh (cellMidpoint c))

theorem constant_limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Cell → Plane → E} (hb : ProfileGrowth 0 b) :
    ProfileJetLimit (fun _ => b) b :=
  ⟨fun _ => hb.smooth,BoundedJetsOn.of_profile hb (fun _ _ hp => hp),fun _ _ hε =>
    Filter.Eventually.of_forall fun _ _ _ _ => by simpa only [dist_self]⟩

theorem acceleration_limit (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L : ℕ) (hL : 1 ≤ L) :
    let F := (constructed g.seed g.speed g.c g.E).F L
    ProfileJetLimit (fun n c => cosh (cellMidpoint c) • dt (timeTangent (F n) n c))
      (modelC g) := by
  let F := (constructed g.seed g.speed g.c g.E).F L
  let Y := fun p : Plane => seedY g.seed g.c p.1
  have hY : ContDiff ℝ ∞ Y := (seedY_smooth g.seed hg.2.1 hg.2.2.1).comp contDiff_fst
  have h₁ := (scaledTimeError_limit g hg L hL).derivAxis 0
  have h₂ := constant_limit (modelC_growth g hg)
  have H := (h₁.pair h₂).observe (fun x : V 4 × V 4 => x.1 + x.2)
    (contDiff_fst.add contDiff_snd)
  have hder (p : Plane) : dt Y p = deriv (seedY g.seed g.c) p.1 :=
    ((hY.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv.symm
  convert H using 1
  · funext n c p
    have hT : ContDiff ℝ ∞ (timeTangent (F n) n c) :=
      (tangent_smooth (constructed_expansion _ _ _ _ hg L n).smooth n c).1
    change _ = partialD 0 (cosh (cellMidpoint c) • (timeTangent (F n) n c - Y)) p + modelC g c p
    have hd : partialD 0 (timeTangent (F n) n c - Y) p =
        dt (timeTangent (F n) n c) p - dt Y p := by
      simp only [partialD,dt,fderiv_sub (hT.differentiable (by simp) p)
        (hY.differentiable (by simp) p), ContinuousLinearMap.sub_apply]
    rw [partial_const_smul]
    simp only [Pi.smul_apply,hd,hder]
    simp only [smul_sub,modelC,sub_add_cancel]
    rfl
  · funext c p
    change modelC g c p = partialD 0 (fun _ : Plane => (0:V 4)) p + modelC g c p
    simp [partialD]

theorem datum_limit (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L : ℕ) (hL : 1 ≤ L) :
    let F := (constructed g.seed g.speed g.c g.E).F L
    ProfileJetLimit (fun n => actualDatum (F n) n) (limitData g) := by
  obtain ⟨hT,hU⟩ := tangent_jet_limits g hg L hL
  have hC := acceleration_limit g hg L hL
  have H := ((hT.pair hC).pair (hU.pair (hU.derivAxis 0))).pair (hU.derivAxis 1)
  convert H using 1
  funext c p
  change modelDatum (inCell g c) _ p =
    (((_,_),(modelTangent g c p,partialD 0 (modelTangent g c) p)),partialD 1 (modelTangent g c) p)
  unfold modelTangent
  rw [partial_const_smul,partial_const_smul]
  rfl

theorem protected_limit (δ : ℝ) (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L : ℕ) (hL : 1 ≤ L) :
    let F := (constructed g.seed g.speed g.c g.E).F L
    ProfileJetLimit (fun n c => observedCramer δ ∘ actualDatum (F n) n c)
      (fun c => observedCramer δ ∘ limitData g c) :=
  (datum_limit g hg L hL).observe (observedCramer δ) (observedCramer_smooth δ)

def scaledCurl (ε ε' : ℝ) (v : Plane → V 4) :=
  curlPolynomial (fun p => ε*v p 0) (fun p => v p 2) (fun p => ε'*v p 1) (fun p => v p 3/2)

open private ProfileJetLimit.curl ProfileJetLimit.mul' from HyperbolicPlane.CurlJetLimits

theorem curl_limit (δ : ℝ) (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L : ℕ) (hL : 1 ≤ L) :
    let F := (constructed g.seed g.speed g.c g.E).F L
    ProfileJetLimit (fun n c => scaledCurl (cosh (cellMidpoint c)/frequency n c)
      (cosh (cellMidpoint c)^2/frequency n c) (observedCramer δ ∘ actualDatum (F n) n c))
      (fun c => scaledCurl 0 0 (observedCramer δ ∘ limitData g c)) := by
  let F := (constructed g.seed g.speed g.c g.E).F L
  let a := fun n c => observedCramer δ ∘ actualDatum (F n) n c
  let b := fun c => observedCramer δ ∘ limitData g c
  have hv := protected_limit δ g hg L hL
  have hc (i : Fin 4) : ProfileJetLimit (fun n c p => a n c p i) (fun c p => b c p i) :=
    hv.observe (fun v => v i) ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff)
  have hh := (hc 3).observe (fun v : ℝ => v/2) (contDiff_id.div_const _)
  exact ProfileJetLimit.curl (ProfileJetLimit.mul' fast_scale_limit (hc 0)) (hc 2) (ProfileJetLimit.mul' fast_scale_sq_limit (hc 1)) hh

end HyperbolicPlane.Profiles.Planar
