import HyperbolicPlane.TubeProjection

/-! Proposition 4.1, including the immersion, properness and the unperturbed family. -/
noncomputable section
open Set
open scoped ContDiff
namespace HyperbolicPlane.Profiles

private theorem embedded_of_projection {g : Geometry} (hg : Admissible g.seed g.speed g.c g.E)
    {L N : ℕ} (hL : 2 ≤ L) (hN : 1 ≤ N) {δ B C ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (R : RegularTube g L N δ B C) (hc : ∀ p, tubeParameter g L N p ∈ tubeDomain (δ/4))
    {H : Surface} (hH : ContDiff ℝ 1 H) (ht : Tolerated ε H)
    (h : let Z := tubeBase g L N; let U := tubeError g L N H; let π := tubeProjection g L N δ
      let G := π ∘ (Z+U) - π ∘ Z
      ∀ p, DifferentiableAt ℝ π (Z p+U p) ∧ DifferentiableAt ℝ G p ∧ ‖fderiv ℝ G p‖ ≤ 1/2) :
    let F := (constructed g.seed g.speed g.c g.E).F L N + H
    ContDiff ℝ 1 F ∧ ProperEmbedding F := by
  let F := (constructed g.seed g.speed g.c g.E).F L N + H
  let Z := tubeBase g L N
  let U := tubeError g L N H
  let π := tubeProjection g L N δ
  let G := π ∘ (Z+U) - π ∘ Z
  let P := π ∘ ambientCoordinates
  have X := constructed_expansion g.seed g.speed g.c g.E hg L N
  have hF : ContDiff ℝ 1 F := (X.smooth.of_le (by simp)).add hH
  have he (p : Plane) : ambientCoordinates (F p) = Z p+U p := by
    change ambientCoordinates ((constructed g.seed g.speed g.c g.E).F L N p + H p) = _
    rw [map_add,tube_position_split g hg L N (by omega)]
    change (tubeChart g L N (tubeParameter g L N p)+oscillationTail g L N 2 p)+ambientCoordinates (H p) =
      Z p+(oscillationTail g L N 2 p+ambientCoordinates (H p))
    rw [← tubeBase_chart g hg,add_assoc]
  have hP (p : Plane) : DifferentiableAt ℝ P (F p) := by
    apply DifferentiableAt.comp (F p) _ ambientCoordinates.differentiableAt
    rw [he]
    exact (h p).1
  have hp (p : Plane) : π (Z p) = p := by
    have hsmall := hc p
    have hh : δ/4/(1+(tubeParameter g L N p 0)^2) ≤ δ/(1+(tubeParameter g L N p 0)^2) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hmem : tubeParameter g L N p ∈ tubeDomain δ := ⟨hsmall.1.trans_le hh,hsmall.2.trans_le hh⟩
    change tubePlane (tubeInverse g L N δ (tubeBase g L N p)) = p
    rw [tubeBase_chart g hg,R.left_inverse hmem]
    rfl
  have hcomp (p : Plane) : P (F p) = p+G p := by
    change π (ambientCoordinates (F p)) = p+(π (Z p+U p)-π (Z p))
    rw [he,hp]; abel
  have hsm (p : Plane) := (h p).2.2
  have hG : Differentiable ℝ G := fun p => (h p).2.1
  refine ⟨hF,embedding_of_tube_projection F P G hF.continuous ?_ hG hsm hcomp,?_,?_⟩
  · rintro _ ⟨p,rfl⟩; exact (hP p).continuousAt.continuousWithinAt
  · exact perturbed_proper_of_expansion hN hg.2.1 hε.le X (constructed_approximates _ _ _ _ hg L hL).2 hH ht
  · exact immersion_of_tube_projection F P G (hF.differentiable le_rfl) hP hG hsm (funext hcomp)

theorem constructed_tube (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) :
    TubeConclusion (constructed g.seed g.speed g.c g.E).F := by
  obtain ⟨δ,hδ,hδ',B,hB,C,hC,reg⟩ := regular_tube_exists g hg
  obtain ⟨D,hD,base⟩ := tubeBase_derivative_bound g hg
  let a := min (δ/16) (1/(2*B*C))
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have haC : 2*B*C*a ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 2*B*C)).mp (min_le_right ..)
  obtain ⟨η,hη,hwt⟩ := tube_weight_budget ha hB hC hD
  obtain ⟨ε,hε,herr⟩ := tubeError_bounds g hg hη
  obtain ⟨n₀,hn₀,core⟩ := tubeParameter_mem g hg hδ
  refine ⟨ε,hε,fun L hL => ?_⟩
  obtain ⟨n₁,hn₁,R⟩ := reg L hL
  obtain ⟨n₂,hn₂,hZ⟩ := base L hL
  obtain ⟨n₃,hn₃,hU⟩ := herr L
  refine ⟨max (max n₀ n₁) (max n₂ n₃),by omega,fun N hN => ?_⟩
  have r := R N (by omega)
  have hc := core N (by omega) L
  have hd := hZ N (by omega)
  have hu := hU N (by omega)
  have main (H : Surface) (hs : ContDiff ℝ 1 H) (ht : Tolerated ε H) :=
    embedded_of_projection hg hL (show 1 ≤ N by omega) hδ hε r hc hs ht (fun p =>
      r.control_projection hg hδ' hB hC ha (min_le_left ..) haC p (hc p) (tubeError g L N H)
        (tubeError_diff g hg L N hs p) hη hD (hu H hs ht p) (hd p) (hwt p.1).1 (hwt p.1).2)
  refine ⟨main,(constructed_expansion _ _ _ _ hg L N).smooth,?_⟩
  have ht : Tolerated ε (0 : Surface) := by
    intro p
    simp only [Pi.zero_apply,norm_zero,partialD,fderiv_zero,ContinuousLinearMap.zero_apply,zero_add]
    exact div_nonneg hε.le (sq_nonneg _)
  simpa only [add_zero] using (main 0 contDiff_const ht).2

end HyperbolicPlane.Profiles
namespace HyperbolicPlane
open Profiles

/-- Proposition 4.1. The reference family and all admitted C¹ perturbations embed properly. -/
theorem tube (s : Seed) (twist c : ℝ) (E : Frame) (h : Admissible s twist c E) :
    TubeConclusion (constructed s twist c E).F := constructed_tube ⟨s,twist,c,E,.center⟩ h

theorem main_of_inverse_correction (hinverse : InverseStatement) (hcorr : CorrectionStatement) : MainStatement :=
  main_of_tube_inverse_correction tube hinverse hcorr

end HyperbolicPlane
