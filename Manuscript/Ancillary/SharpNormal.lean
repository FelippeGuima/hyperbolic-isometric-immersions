import Manuscript.Ancillary.FrameGeometry

/-! §5. The two metric entries available to a normal variation and
the dimensional obstruction to a free map. -/

noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Preliminaries.FrameGeometry
open Profiles (dt dx)

variable {F : Surface} {p : Plane}

theorem normal_xx_forced (hF : ContDiffAt ℝ ∞ F p) (hi : Function.Injective (fderiv ℝ F p))
    (hd : Δ F p ≠ 0) (ν : normal F p) :
    normalVariation F p ν 2 =
      -(Q F p 0 * normalVariation F p ν 0 + 2 * Q F p 1 * normalVariation F p ν 1) := by
  have hh := image_le_contract_ker (normalized_relation hF hi hd).1 (LinearMap.mem_range_self _ ν)
  rw [LinearMap.mem_ker] at hh
  change Q F p 0 * normalVariation F p ν 0 + 2 * Q F p 1 * normalVariation F p ν 1 +
    Q F p 2 * normalVariation F p ν 2 = 0 at hh
  rw [(q_normalized F p).1,one_mul] at hh
  exact eq_neg_of_add_eq_zero_right hh

/-- The tt and tx entries determine a unique normal vector. -/
theorem prescribe_normal_entries (hF : ContDiffAt ℝ ∞ F p)
    (hi : Function.Injective (fderiv ℝ F p)) (hd : Δ F p ≠ 0) (r s : ℝ) :
    ∃! ν : normal F p, normalVariation F p ν 0 = r ∧ normalVariation F p ν 1 = s := by
  let h : SymEntries ℝ := ![r,s,-(Q F p 0 * r + 2 * Q F p 1 * s)]
  have hn : Q F p ≠ 0 := by
    intro hz
    have h₂ := (q_normalized F p).1
    rw [hz] at h₂
    exact zero_ne_one h₂
  have hz : contract (Q F p) h = 0 := by simp [contract,h,(q_normalized F p).1]; ring
  obtain ⟨ν,hν,hunique⟩ := (normal_solve_iff hi (fullRank hi hd) hn
    (normalized_relation hF hi hd).1 h).mp hz
  refine ⟨ν, by dsimp only; rw [hν]; exact ⟨rfl,rfl⟩, ?_⟩
  rintro μ ⟨hr,hs⟩
  apply hunique
  ext i
  fin_cases i
  · exact hr
  · exact hs
  · simpa only [hr,hs] using normal_xx_forced hF hi hd μ

theorem five_dependent (F : Surface) (p : Plane) :
    ¬LinearIndependent ℝ ![dt F p,dx F p,dt (dt F) p,dt (dx F) p,dx (dx F) p] := by
  intro h
  have hh := h.fintype_card_le_finrank
  rw [finrank_euclideanSpace,Fintype.card_fin,Fintype.card_fin] at hh
  omega

end HyperbolicPlane.Preliminaries.FrameGeometry
