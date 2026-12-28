import HyperbolicSpace.Definitions
import HyperbolicPlane.CompactProfiles
import HyperbolicPlane.CurvatureJets

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/
/-! Convergence of all fixed profile jets on the unbounded collection of frequency
cells, including composition with a smooth finite-dimensional observation. -/
noncomputable section
open scoped ContDiff Topology
namespace HyperbolicPlane.Profiles
open Filter Set
open private ordered_pair from HyperbolicPlane.CompactProfiles

variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

namespace ProfileJetLimit

theorem derivAxis {f : ℕ → Cell → Plane → E} {b : Cell → Plane → E} (H : ProfileJetLimit f b) (i : Fin 2) :
    ProfileJetLimit (fun n c => partialD i (f n c)) (fun c => partialD i (b c)) :=
  ⟨fun n c => ((H.regular n c).fderiv_right (by simp)).clm_apply contDiff_const,H.bounded.derivAxis i,
   fun w => H.close (i::w)⟩

theorem pair {f : ℕ → Cell → Plane → E} {g : ℕ → Cell → Plane → D}
    {b : Cell → Plane → E} {d : Cell → Plane → D} (H : ProfileJetLimit f b) (K : ProfileJetLimit g d) :
    ProfileJetLimit (fun n c p => (f n c p,g n c p)) (fun c p => (b c p,d c p)) := by
  refine ⟨fun n c => (H.regular n c).prodMk (K.regular n c),H.bounded.prodMk K.bounded,fun w ε hε => ?_⟩
  filter_upwards [H.close w ε hε,K.close w ε hε] with n hn kn
  intro c p hp
  rw [ordered_pair w (H.regular n c) (K.regular n c),ordered_pair w (H.bounded.smooth c) (K.bounded.smooth c)]
  exact max_lt (hn c p hp) (kn c p hp)

private theorem observation_close (w : List (Fin 2)) :
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
      {f : ℕ → Cell → Plane → X} {b : Cell → Plane → X} (H : ProfileJetLimit f b)
      (O : X → E), ContDiff ℝ ∞ O → ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ c p, belongs c p.1 →
      dist (orderedJet w (O ∘ f n c) p) (orderedJet w (O ∘ b c) p) < ε := by
  induction w with
  | nil =>
    intro X _ _ _ f b H O hO ε hε
    obtain ⟨B,hB⟩ := H.bounded.jets []
    have hu := (isCompact_closedBall (0:X) (B+1)).uniformContinuousOn_of_continuous hO.continuous.continuousOn
    obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
    filter_upwards [H.close [] (min δ 1) (lt_min hδ zero_lt_one)] with n hn
    intro c p hp
    have hz : dist (f n c p) (b c p) < min δ 1 := hn c p hp
    have hb : ‖b c p‖ ≤ B := hB c p hp
    have hf := norm_sub_norm_le (f n c p) (b c p)
    rw [← dist_eq_norm] at hf
    apply h _ (Metric.mem_closedBall.mpr (by simpa using (show ‖f n c p‖ ≤ B+1 by linarith [hz.trans_le (min_le_right ..)])))
      _ (Metric.mem_closedBall.mpr (by simpa using (show ‖b c p‖ ≤ B+1 by linarith)))
      (hz.trans_le (min_le_left ..))
  | cons i w ih =>
    intro X _ _ _ f b H O hO
    let O' := fun q : X × X => fderiv ℝ O q.1 q.2
    have hO' : ContDiff ℝ ∞ O' := ((hO.fderiv_right (by simp)).comp contDiff_fst).clm_apply contDiff_snd
    have he (g : Plane → X) (hg : ContDiff ℝ ∞ g) : partialD i (O ∘ g) = O' ∘ fun p => (g p,partialD i g p) := by
      funext p
      exact congrArg (fun T : Plane →L[ℝ] E => T (if i=0 then (1,0) else (0,1)))
        (((hO.differentiable (by simp) _).hasFDerivAt.comp p (hg.differentiable (by simp) p).hasFDerivAt).fderiv)
    simpa only [orderedJet,he _ (H.regular _ _),he _ (H.bounded.smooth _)] using ih (H.pair (H.derivAxis i)) O' hO'

/-- Smooth observations preserve uniform convergence in every fixed profile order. -/
theorem observe [ProperSpace D] {f : ℕ → Cell → Plane → D} {b : Cell → Plane → D} (H : ProfileJetLimit f b)
    (O : D → E) (hO : ContDiff ℝ ∞ O) : ProfileJetLimit (fun n c => O ∘ f n c) (fun c => O ∘ b c) := by
  obtain ⟨B,hB⟩ := H.bounded.jets []
  have hmem (c : Cell) (p : Plane) (hp : p ∈ activeCell c) : b c p ∈ Metric.closedBall 0 B :=
    Metric.mem_closedBall.mpr (by simpa [orderedJet] using hB c p hp)
  exact ⟨fun n c => hO.comp (H.regular n c),H.bounded.compact_comp (isCompact_closedBall _ _) hmem
    (fun _ _ => hO.contDiffAt) (fun _ _ => hO.contDiffAt),fun w => observation_close w H O hO⟩

end ProfileJetLimit
end HyperbolicPlane.Profiles
