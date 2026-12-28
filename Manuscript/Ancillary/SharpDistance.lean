import HyperbolicSpace.Definitions
import Manuscript.Ancillary.SharpSpan
import Manuscript.Ancillary.SharpDeterminant

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! §5. The distance of the last vector from the first three in
(iv-scaled), with convergence of every fixed profile derivative. -/

noncomputable section
open Filter Real
open scoped ContDiff Topology RealInnerProductSpace
namespace HyperbolicPlane.Profiles.Planar

open private row_smooth frame_entry_smooth determinant_smooth from Manuscript.Planar.Stability
open private cofactor_parallel model_pairings dot_toLp from Manuscript.Planar.Cofactor

theorem frameDistance_smoothAt (q : CramerInput) (hd : (observationFrame q).det ≠ 0) :
    ContDiffAt ℝ ∞ frameDistance q := by
  have hdet := determinant_smooth _ frame_entry_smooth
  have hs : ContDiff ℝ ∞ cofactorNormal := row_smooth
  have hz := cofactor_ne_zero hd
  have h := (hdet.contDiffAt.abs hd).div (hs.contDiffAt.norm ℝ hz) (norm_ne_zero_iff.mpr hz)
  apply h.congr_of_eventuallyEq
  filter_upwards [hdet.continuous.continuousAt.eventually_ne hd] with u hu
  exact frameDistance_eq hu

theorem paper_distance (F : Surface) {n : ℕ} (hn : 1 ≤ n) (c : Cell) (p : Plane) :
    frameDistance (paperDatum F n c p) = transverseDistance F (physicalPoint n c p) := by
  have he := paperDatum_physical F hn c (physicalPoint n c p)
  have hp : ((physicalPoint n c p).1,frequency n c * (physicalPoint n c p).2) = p := by
    simp [physicalPoint,(frequency_pos hn c).ne']
  dsimp only at he
  rw [hp] at he
  rw [he]
  simp only [frameDistance,firstSpan,transverseDistance,WithLp.toLp_smul, WithLp.toLp_ofLp]

theorem model_distance (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (p : Plane) (ht : 0 < dt (phase g) p)
    (hd : (observationFrame (modelDatum g (cosh p.1) p)).det ≠ 0) :
    frameDistance (modelDatum g (cosh p.1) p) =
      radius g p.1 / cosh p.1 * dt (phase g) p := by
  have hunit : ‖WithLp.toLp 2 (modelPerp g p)‖ = 1 := by
    have hu := modelPerp_unit g p
    rw [dot_toLp,real_inner_self_eq_norm_sq] at hu
    nlinarith [norm_nonneg (WithLp.toLp 2 (modelPerp g p))]
  have he := congrArg (fun v : V 4 => ‖WithLp.toLp 2 v‖)
    (cofactor_parallel _ _ _ (model_pairings g hg (cosh_pos p.1) p))
  have hpos := mul_pos (div_pos (radius_pos hg p.1) (cosh_pos p.1)) ht
  simp only [WithLp.toLp_smul,norm_smul,Real.norm_eq_abs,div_self (cosh_pos p.1).ne',
    one_mul,abs_of_pos hpos,hunit,mul_one] at he
  rw [frameDistance_eq hd,div_eq_iff (norm_ne_zero_iff.mpr (cofactor_ne_zero hd))]
  exact he.symm

theorem transverseDistance_limit (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (ht : StrongTwist g) (L : ℕ) (hL : 1 ≤ L) :
    let F := (constructed g.seed g.speed g.c g.E).F L
    SharpLimit (fun n c p => transverseDistance (F n) (physicalPoint n c p))
      (fun c p => radius (inCell g c) p.1 / cosh p.1 * dt (phase (inCell g c)) p) := by
  apply (paper_observation g hg ht L hL frameDistance frameDistance_smoothAt).congr
  · filter_upwards [eventually_ge_atTop 1] with n hn
    intro c p _
    exact Eventually.of_forall (fun u => paper_distance _ hn c u)
  · intro c p hp
    have hD : Continuous (fun u => (observationFrame (paperModel g c u)).det) :=
      (determinant_smooth _ frame_entry_smooth).continuous.comp
        ((paperDatum_limit g hg L hL).bounded.smooth c).continuous
    have hd := abs_pos.mp ((mul_pos (by norm_num : (0:ℝ)<4) (leadingMargin_pos g hg)).trans_le
      (paperModel_margin g hg ht c p hp))
    filter_upwards [positive_phase_nearby g hg ht c p hp,hD.continuousAt.eventually_ne hd]
      with u hu hd'
    exact model_distance (inCell g c) hg u hu hd'

end HyperbolicPlane.Profiles.Planar
