import HyperbolicSpace.Definitions
import Manuscript.Planar.Cofactor
import Manuscript.Planar.Stability
import Manuscript.Planar.CurlTransfer
import Manuscript.Planar.PhysicalMargins

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Strict separation and the angular jet estimate for the same family. -/
noncomputable section
open Real Filter
namespace HyperbolicPlane.Profiles.Planar

theorem planar_separation (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (ht : StrongTwist g) :
    Separation (constructed g.seed g.speed g.c g.E).F (leadingMargin g / 2) := by
  intro L hL
  obtain ⟨B,hB,h⟩ := stable_rows (datum_limit g hg L (by omega)) (leadingMargin_pos g hg)
    (fun c p hp => leadingMargin_le g hg c p hp (ht c p hp))
    (fun c p hp => model_cofactor_bound (inCell g c) hg (cosh_pos _) p (ht c p hp))
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with n hn
  intro c p hp
  obtain ⟨hd,hb,hr⟩ := hn c p hp
  refine ⟨hd,hb,fun x y z => ?_⟩
  let q := actualDatum ((constructed g.seed g.speed g.c g.E).F L n) n c p
  have hlt := hr.trans_le (cofactor_bound q x y z)
  rw [mul_comm] at hlt
  exact lt_of_mul_lt_mul_left hlt (norm_nonneg _)

theorem planar_finiteType (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (ht : StrongTwist g)
    (hj : ∃ J : ℕ, ∃ η > (0:ℝ), ∀ c (p : Plane), belongs c p.1 →
      η ≤ ∑ j ∈ Finset.range (J+1), iteratedDeriv j (limitingCurl (inCell g c) p.1) p.2 ^ 2) :
    FiniteTypeConclusion (constructed g.seed g.speed g.c g.E).F := by
  have ha := leadingMargin_pos g hg
  refine constructed_finiteType g hg ht hj (half_pos ha)
    (fun c p hp => (half_lt_self ha).trans_le (leadingMargin_le g hg c p hp (ht c p hp))) ?_
  intro L hL
  obtain ⟨B,_,h⟩ := planar_separation g hg ht L hL
  exact h.mono fun n hn c p hp => (hn c p hp).1

end HyperbolicPlane.Profiles.Planar
