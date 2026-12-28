import HyperbolicSpace.FiberSanity
import HyperbolicSpace.AnalyticitySanity
import HyperbolicSpace.Assembly
import HyperbolicSpace.AnnulusCore

/-! Extra checks from the closing remark of §11. The same first strip
and the same repetition used in the proof produce a smooth map with
unbounded fibers and obstruct global real analyticity. -/

open scoped ContDiff Topology
open Filter
namespace HyperbolicSpace

theorem period_check {r : ℕ} (hr : 1 ≤ r) :
    ∃ F : Point r → Target r, ContDiff ℝ ∞ F ∧ Isometric F ∧
      (∀ p R, ∃ q, F q = F p ∧ R < q.2 ⟨0,hr⟩) ∧
      ¬ IsProperMap F ∧ ¬ (∀ p, AnalyticAt ℝ F p) := by
  obtain ⟨L,T,G,v,hL,hT,hs,hi,hm,hper⟩ := Blocks.hasStrip_of_change hr
    (Blocks.canChange_of_transition (Blocks.canTransition_of_core Warp.canCore) r)
  obtain ⟨F,hF,hIso,he,hd⟩ := repeat_strip L hL G v hs hi hm
  have hp (z : Fin r → ℤ) (p : Point r) (ht : p.1 ∈ Set.Ico 0 L) :
      F (p.1, p.2 + fun i => (z i : ℝ)*T) = F p :=
    (he (p.1,p.2 + fun i => (z i : ℝ)*T) ht).self_of_nhds.trans
      ((hper z p ht).self_of_nhds.trans (he p ht).self_of_nhds.symm)
  exact ⟨F,hF,hIso,unbounded_fibers_of_strip_periods hr hL hT hd hp,
    not_proper_of_strip_periods hr hL hT hd hp,not_analytic_of_deck_period hr hL hT hIso hd hp⟩

end HyperbolicSpace
