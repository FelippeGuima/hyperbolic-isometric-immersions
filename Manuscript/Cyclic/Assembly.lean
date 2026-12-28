import Manuscript.Cyclic.Piece
import Manuscript.Annulus.Transition

/-! Theorem B from Proposition 10.3 by the one-turn cyclic strip. -/
noncomputable section
open scoped ContDiff Real Topology
open HyperbolicSpace HyperbolicSpace.Blocks Filter
namespace Manuscript
namespace Cyclic
open private pick from HyperbolicSpace.Change

theorem hasCycle_of_transition (n : ℕ) (H : CanTransition) : HasCycle (n+1) := by
  let L := width (n+1)
  have hL := width_pos n
  have hpos : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  obtain ⟨a,ha,F,v,w,hs,hm,hper,hb,hc⟩ :=
    (hpos.and (H (passive n) (passive_nonneg n) 0 L hL)).exists
  let J : Point (n+1) → Space (n+1) := piece a F
  let V := displacement n a + translation n w - turn n (translation n v)
  refine ⟨L,hL,periods a,fun i => mul_pos Real.two_pi_pos (mul_pos ha (scale_pos i)),
    blockMap _ ∘ J,Q n,blockMap _ V,?_,?_,?_,piece_periodic ha hper⟩
  · intro p hp
    exact (blockMap _).contDiff.contDiffAt.comp p
      (piece_smooth a (hs (pick 0 p) hp))
  · intro p hp i j
    have hd := (blockMap _).hasFDerivAt.comp p
      ((piece_smooth a (hs (pick 0 p) hp)).differentiableAt (by simp)).hasFDerivAt
    unfold velocity J
    rw [hd.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      blockMap_inner,piece_metric ha (hs (pick 0 p) hp) (hm (pick 0 p) hp),metric_basisVector]
  · intro p hp
    have ht : Tendsto (D (n+1) L) (𝓝 p) (𝓝 (D (n+1) L p)) :=
      (D_smooth _ _).continuous.continuousAt
    have htop : (D (n+1) L p).1 = L := by rw [D_fst,hp,zero_add]
    have hlow := ((pick (0 : Fin (n+1))).continuous.tendsto p).eventually (hb (pick 0 p) hp)
    have hhigh := ((pick (0 : Fin (n+1))).continuous.tendsto _).eventually (hc (pick 0 (D (n+1) L p)) htop)
    filter_upwards [hlow,ht.eventually hhigh] with q hq hq'
    rw [Function.comp_apply,Function.comp_apply,P_apply,Q_block,← map_add]
    apply congrArg (blockMap _)
    unfold J V L
    rw [piece_end hq,piece_end hq',shifted_boundary,map_add]
    abel

end Cyclic

/-- All horizontal dimensions r ≥ 1, including the single-circle case.
The gluing and the form estimates both use this one cyclic strip. -/
theorem theoremB_cyclic : Proposition103 → ImmersionStatement := by
  intro H r hr
  cases r with
  | zero => omega
  | succ n =>
    exact Cyclic.immersion_of_cycle
      (Cyclic.hasCycle_of_transition n (Annular.canTransition_of_warped H))

end Manuscript
