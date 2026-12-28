import HyperbolicPlane.PhysicalFrame
import HyperbolicPlane.Embeddedness

/-! The actual §5.1 determinant bounds reduce Proposition 5.1 to finite type on the same family. -/
noncomputable section
open Real
namespace HyperbolicPlane.Profiles

/-- On any constructed family satisfying the fast determinant bounds, the limiting
frame stays invertible at every angle, including across closed cell boundaries. -/
theorem leadingFrame_margin_of_fast (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (hdet : FastDeterminantBounds (constructed g.seed g.speed g.c g.E).F) :
    ∃ δ > (0:ℝ), ∀ cell (p : Plane), belongs cell p.1 → δ ≤ |(leadingFrame g cell p.1 p.2).det| := by
  obtain ⟨c,hc,m,hm⟩ := hdet 4 (by decide)
  obtain ⟨n,hn,H⟩ := normalizedFrame_det_close g hg 4 (by decide) (show 0 < c/4 by positivity)
  let N := max m n
  have hN := hn.trans (le_max_right m n)
  refine ⟨c/4,by positivity,fun cell p ht => ?_⟩
  let F := (constructed g.seed g.speed g.c g.E).F 4 N
  let ε := cosh (cellMidpoint cell)/frequency N cell
  have hε : 0 < ε := div_pos (cosh_pos _) (frequency_pos hN cell)
  have ha := (hm N (le_max_left ..) cell p ht).1
  have h : c*ε^2 ≤ |(frameMatrix (fastMap F N cell) p).det| := by simpa [ε,frequency,F] using ha
  rw [fastFrame_det_scale F hN cell p] at h
  let A := Matrix.det (normalizedFrame F N cell p)
  let B := (leadingFrame g cell p.1 p.2).det
  change c*ε^2 ≤ 2*ε^2*|A| at h
  have he : c ≤ 2*|A| := le_of_mul_le_mul_right (by nlinarith only [h] : c*ε^2 ≤ (2*|A|)*ε^2) (sq_pos_of_pos hε)
  have hab : |A-B| ≤ c/4 := H N (le_max_right ..) cell p ht
  change c/4 ≤ |B|
  linarith only [abs_sub_abs_le_abs_sub A B,hab,he]

/-- A finite-type proof for every admissible reference family with the proved
determinant margins supplies both manuscript targets with the same parameters. -/
theorem inverse_and_finiteType_of_stable_family
    (h : ∀ (g : Geometry), Admissible g.seed g.speed g.c g.E →
      FastDeterminantBounds (constructed g.seed g.speed g.c g.E).F →
      FiniteTypeConclusion (constructed g.seed g.speed g.c g.E).F) :
    InverseStatement ∧ FiniteTypeStatement := by
  have joint (s : Seed) (frames : FrameChoice s) : WithParameters s frames
      (fun F => HasUniformInverse F ∧ FiniteTypeConclusion F) := by
    obtain ⟨speed,c,hg,hd⟩ := constructed_fast_determinants s frames
    apply inverse_and_finiteType_of_geometry
    exact ⟨speed,c,hg,hd,h ⟨s,speed,c,frames.frameAt c,.center⟩ hg hd⟩
  constructor <;> intro s frames
  · obtain ⟨w,c,hg,h₁,_⟩ := joint s frames
    exact ⟨w,c,hg,h₁⟩
  · obtain ⟨w,c,hg,_,h₂⟩ := joint s frames
    exact ⟨w,c,hg,h₂⟩

end HyperbolicPlane.Profiles
