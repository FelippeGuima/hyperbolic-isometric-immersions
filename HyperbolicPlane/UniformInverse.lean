import HyperbolicPlane.StableFiniteType

/-! Proposition 5.1 and Lemma 5.2 for the same constructed reference family. -/
namespace HyperbolicPlane
open Profiles

theorem differentialInverse (s : Seed) (frames : FrameChoice s) :
    WithParameters s frames HasUniformInverse :=
  (inverse_and_finiteType_of_stable_family constructed_finiteType).1 s frames

theorem finiteType (s : Seed) (frames : FrameChoice s) :
    WithParameters s frames FiniteTypeConclusion :=
  (inverse_and_finiteType_of_stable_family constructed_finiteType).2 s frames

/-- Proposition 5.1 and Lemma 5.2 hold for a single choice of twist and translation. -/
theorem inverse_and_finiteType (s : Seed) (frames : FrameChoice s) :
    ∃ twist c : ℝ, Admissible s twist c (frames.frameAt c) ∧
      HasUniformInverse (constructed s twist c (frames.frameAt c)).F ∧
      FiniteTypeConclusion (constructed s twist c (frames.frameAt c)).F := by
  obtain ⟨twist, c, hadm, hdet⟩ := constructed_fast_determinants s frames
  let g : Geometry := ⟨s, twist, c, frames.frameAt c, .center⟩
  exact inverse_and_finiteType_of_geometry s frames
    ⟨twist, c, hadm, hdet, constructed_finiteType g hadm hdet⟩

end HyperbolicPlane
