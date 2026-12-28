import Manuscript.Planar.Inverse
import Manuscript.Planar.Thin

/-! Theorem A and Corollary 7.1 by the planar argument, with one fixed L. -/
noncomputable section
namespace Manuscript
open HyperbolicPlane HyperbolicPlane.Profiles.Planar

/-- A single family supplies the graph, inverse and error estimates. -/
theorem inputs {c : ℝ} {χ : ℝ → ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hχ : IndependentApproximation.cutoff χ) :
    ∃ Ω > (0 : ℝ), StrongTwist (Data (makeSeed hχ) c Ω) ∧
      let A := constructed (makeSeed hχ) Ω c normalFrame
      Approximates (makeSeed hχ) Ω c normalFrame A ∧ IndependentGraph.Proposition4_1 A.F ∧
        HasUniformInverse A.F := by
  obtain ⟨Ω,hΩ,ht,ha,hi,_⟩ := joint (makeSeed hχ) c hc hc1
  exact ⟨Ω,hΩ,ht,ha,stable_constructed hc hc1 hχ hΩ,hi⟩

theorem fixedOrder {c : ℝ} {χ : ℝ → ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hχ : IndependentApproximation.cutoff χ) :
    ∃ Ω > (0 : ℝ), StrongTwist (Data (makeSeed hχ) c Ω) ∧
    ∃ L ≥ 4, ∃ C > (0 : ℝ), ∃ F : ℕ → Surface,
      ∀ E : AffineSubspace ℝ Ambient, Module.finrank ℝ E.direction = 2 →
        ∃ (Q : Ambient ≃ₗᵢ[ℝ] Ambient) (b : Ambient), (∀ z, Q (horizontal z) + b ∈ E) ∧
        ∀ ε : ℝ, 0 < ε → ∃ φ : ℕ → ℕ, StrictMono φ ∧
          (∀ n, CorrectedGraph (makeSeed hχ) c (constructed (makeSeed hχ) Ω c normalFrame)
              L (φ n) C (F (φ n)) ∧
            RealizesPlane (relocated c Q b (F (φ n))) ∧ InTube E ε (relocated c Q b (F (φ n)))) ∧
          Pairwise (fun i j => ∀ R : Ambient ≃ᵢ Ambient,
            R '' Set.range (relocated c Q b (F (φ i))) ≠ Set.range (relocated c Q b (F (φ j)))) := by
  obtain ⟨Ω,hΩ,ht,ha,hg,hi⟩ := inputs hc hc1 hχ
  exact ⟨Ω,hΩ,ht,fixed_index_noncongruent hc hc1 ha hg hi⟩

theorem theoremA : MainStatement := by
  obtain ⟨χ,hχ⟩ := IndependentApproximation.exists_cutoff
  have hc : 0 < (1:ℝ)/2 := by norm_num
  have hc1 : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨_,_,_,ha,hg,hi⟩ := inputs hc hc1 hχ
  exact main_of_planar_estimates hc hc1 ha hg hi

theorem corollary71 :
    ∀ E : AffineSubspace ℝ Ambient, Module.finrank ℝ E.direction = 2 →
    ∀ ε : ℝ, 0 < ε → ∃ F : ℕ → Surface,
      (∀ n, (∀ p, AnalyticAt ℝ (F n) p) ∧ Topology.IsEmbedding (F n) ∧
        IsProperMap (F n) ∧ Induces (F n) fermiMetric ∧
        ∀ p, ∃ y ∈ E, dist (F n p) y < ε) ∧
      Pairwise (fun i j => ∀ Q : Ambient ≃ᵢ Ambient,
        Q '' Set.range (F i) ≠ Set.range (F j)) := by
  obtain ⟨χ,hχ⟩ := IndependentApproximation.exists_cutoff
  intro E hd ε hε
  obtain ⟨_,_,_,_,_,_,_,F,h⟩ := fixedOrder (c := 1/2) (by norm_num) (by norm_num) hχ
  obtain ⟨Q,b,_,hs⟩ := h E hd
  obtain ⟨φ,_,hr,hpair⟩ := hs ε hε
  refine ⟨fun n => relocated (1/2) Q b (F (φ n)),fun n => ?_,hpair⟩
  obtain ⟨_,⟨ha,he,hp,hg⟩,ht⟩ := hr n
  exact ⟨ha,he,hp,hg,ht⟩

end Manuscript
