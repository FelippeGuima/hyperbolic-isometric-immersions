import HyperbolicSpace.Definitions
import Manuscript.Ancillary.SharpObserve
import Manuscript.Ancillary.FrameGeometry

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! §5, determinant expansion in the normalization |Δ|/a of the manuscript. -/
noncomputable section
open Filter Real
open scoped ContDiff Topology

namespace HyperbolicPlane.Profiles.Planar

open Preliminaries.FrameGeometry (Δ double_delta)
open IndependentApproximation (planeDet Y a)
open private frame_entry_smooth determinant_smooth from Manuscript.Planar.Stability

theorem paper_det (F : Surface) {n : ℕ} (hn : 1 ≤ n) (c : Cell) (p : Plane) :
    |(observationFrame (paperDatum F n c p)).det| =
      |Δ F (physicalPoint n c p)| / cosh p.1 := by
  let r := cosh p.1 / cosh (cellMidpoint c)
  let s := cosh (cellMidpoint c) / cosh p.1
  let u : V 4 := ![1,r,s,s]
  let M := observationFrame (actualDatum F n c p)
  have he : observationFrame (paperDatum F n c p) =
      Matrix.of (fun i j => u j * M i j) := by
    ext i j
    fin_cases j <;> simp [M,u,paperDatum,rescaleDatum,observationFrame,r,s]
  have hu : ∏ i, u i = s := by
    simp [u,Fin.prod_univ_four,r,s]
    field_simp [(cosh_pos _).ne']
  have hp := physical_det F hn c (physicalPoint n c p)
  have hq : physicalDatum F n c (physicalPoint n c p) = actualDatum F n c p := by
    simp [physicalDatum,physicalPoint,(frequency_pos hn c).ne']
  rw [hq,double_delta,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hp
  rw [he,Matrix.det_mul_row,hu,abs_mul,abs_of_pos (div_pos (cosh_pos _) (cosh_pos _))]
  unfold M
  field_simp [(cosh_pos _).ne']
  linarith only [hp]

theorem positive_phase_nearby (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (ht : StrongTwist g) (c : Cell) (p : Plane) (hp : belongs c p.1) :
    ∀ᶠ u in 𝓝 p, 0 < dt (phase (inCell g c)) u := by
  have hs : ContDiff ℝ ∞ (dt (phase (inCell g c))) :=
    ((phase_smooth _).fderiv_right (by simp)).clm_apply contDiff_const
  apply hs.continuous.continuousAt.eventually (lt_mem_nhds _)
  exact pos_of_mul_pos_right (lt_trans (by norm_num) (ht c p hp))
    (div_pos (radius_pos (g := inCell g c) hg _) (cosh_pos _)).le

theorem paper_determinant_limit (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (ht : StrongTwist g) (L : ℕ) (hL : 1 ≤ L) :
    let F := (constructed g.seed g.speed g.c g.E).F L
    SharpLimit (fun n c p => |Δ (F n) (physicalPoint n c p)| / cosh p.1)
      (modelDeterminant g) := by
  let O := fun q => |(observationFrame q).det|
  have hO : ∀ q, (observationFrame q).det ≠ 0 → ContDiffAt ℝ ∞ O q :=
    fun _ h => (determinant_smooth _ frame_entry_smooth).contDiffAt.abs h
  apply (paper_observation g hg ht L hL O hO).congr
  · filter_upwards [eventually_ge_atTop 1] with n hn
    intro c p _
    exact Eventually.of_forall (fun u => paper_det _ hn c u)
  · intro c p hp
    filter_upwards [positive_phase_nearby g hg ht c p hp] with u hu
    change |(observationFrame (paperModel g c u)).det| = _
    rw [paperModel_det,referenceRows_det (g := inCell g c) hg,abs_mul,abs_mul,abs_of_pos hu,
      abs_of_nonneg (sq_nonneg (radius (inCell g c) u.1 / cosh u.1))]
    rfl

end HyperbolicPlane.Profiles.Planar
