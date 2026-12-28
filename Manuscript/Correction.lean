import HyperbolicSpace.Definitions
import Manuscript.Analytic.TaylorInitialization
import HyperbolicPlane.AnalyticCorrection

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Proposition 6.1 with the selected index in the range of the estimates.
Only the given family on its eventual smooth range is used in the conclusion. -/
noncomputable section
open scoped ContDiff
open HyperbolicPlane
namespace Manuscript

/-- Reindex so every output index selects an admissible index of the original
family. Alterations at small N disappear before any bounds are used. -/
theorem analyticTail : Proposition61 := by
  intro g F L₀ hs hc he A ha
  classical
  let G : Family := fun L N =>
    if ContDiff ℝ ∞ (F (max L₀ L) N) then F (max L₀ L) N else 0
  have hg : ∀ L : ℕ, ∀ N ≥ 2, ContDiff ℝ ∞ (G L N) := by
    intro L N _
    dsimp [G]
    split
    · assumption
    · exact contDiff_const
  have eqG (L : ℕ) : ∃ n : ℕ, ∀ N ≥ n, G L N = F (max L₀ L) N := by
    obtain ⟨n, hn⟩ := hs _ (le_max_left L₀ L)
    exact ⟨n, fun N hN => if_pos (hn N hN)⟩
  have hc' : CorrectionData g G L₀ := by
    obtain ⟨ρ,hρ,T,hT,hg',c₀,D,hc₀,hD,q,j,hj,R,hR,Cg,hCg,H⟩ := hc
    refine ⟨ρ,hρ,T,hT,hg',c₀,D,hc₀,hD,q,j,hj,R,hR,Cg,hCg,?_⟩
    intro L hL
    obtain ⟨CF,hCF,c,hc,n,hn,HN⟩ := H L hL
    obtain ⟨m,hm⟩ := eqG L
    refine ⟨CF,hCF,c,hc,max n m,hn.trans (le_max_left ..),?_⟩
    intro N hN
    rw [hm N ((le_max_right ..).trans hN), max_eq_right hL]
    exact HN N ((le_max_left ..).trans hN)
  have he' : RealError g G L₀ := by
    intro r a ha'
    obtain ⟨L,hL,C,hC,n,hn,HN⟩ := he r a ha'
    obtain ⟨m,hm⟩ := eqG L
    refine ⟨L,hL,C,hC,max n m,hn.trans (le_max_left ..),?_⟩
    intro N hN
    rw [hm N ((le_max_right ..).trans hN), max_eq_right hL]
    exact HN N ((le_max_left ..).trans hN)
  obtain ⟨L,C,hC,n,hn,HN⟩ := HyperbolicPlane.taylor_correction g G hg L₀ hc' he' A ha
  obtain ⟨m,hm⟩ := eqG L
  refine ⟨max L₀ L,le_max_left ..,C,hC,max n m,hn.trans (le_max_left ..),?_⟩
  intro N hN
  rw [← hm N ((le_max_right ..).trans hN)]
  exact HN N ((le_max_left ..).trans hN)

end Manuscript
