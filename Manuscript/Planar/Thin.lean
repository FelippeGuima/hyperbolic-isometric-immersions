import HyperbolicSpace.Definitions
import Manuscript.Planar.FixedIndex
import HyperbolicPlane.Separation

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The fixed-index family in §7 and the corollary on noncongruent embeddings.
A single rigid motion takes the initial plane to the prescribed affine plane.
The compactness argument is the one in HyperbolicPlane.positive_width. -/

noncomputable section
open Filter
namespace HyperbolicPlane.Profiles.Planar
open IndependentApproximation (β)

variable {s : Seed} {Ω c : ℝ} {A : Approximation}

theorem CorrectedGraph.relocated_realizes {L N : ℕ} {C : ℝ} {F : Surface}
    (h : CorrectedGraph s c A L N C F) (Q : Ambient ≃ₗᵢ[ℝ] Ambient) (b : Ambient) :
    RealizesPlane (relocated c Q b F) :=
  h.realization.move Q b

theorem CorrectedGraph.relocated_inTube {L N : ℕ} {C : ℝ} {F : Surface}
    (h : CorrectedGraph s c A L N C F) {E : AffineSubspace ℝ Ambient}
    {Q : Ambient ≃ₗᵢ[ℝ] Ambient} {b : Ambient} (hQ : ∀ z, Q (horizontal z) + b ∈ E)
    {δ : ℝ} (hδ : C / N < δ / 2) : InTube E δ (relocated c Q b F) := by
  intro p
  let x := F (unshear (β c) p)
  refine ⟨_, hQ (x 0, x 1), ?_⟩
  change dist (Q x + b) (Q (horizontal (x 0, x 1)) + b) < δ
  rw [dist_add_right, Q.isometry.dist_eq]
  exact horizontal_dist x ((h.transverse _ 2 (.inl rfl)).trans_lt hδ)
    ((h.transverse _ 3 (.inr rfl)).trans_lt hδ)

/-- For any choice of embeddings that eventually fit in every tube about E,
every rigid congruence class occurs only finitely many times. The comparison
surface need not itself be one of the embeddings. -/
theorem finite_rigid_copies (E : AffineSubspace ℝ Ambient)
    (hd : Module.finrank ℝ E.direction = 2) {G : ℕ → Surface}
    (hg : ∀ᶠ N in atTop, RealizesPlane (G N))
    (ht : ∀ δ : ℝ, 0 < δ → ∀ᶠ N in atTop, InTube E δ (G N)) (H : Surface) :
    {N | ∃ R : Ambient ≃ᵢ Ambient, R '' Set.range H = Set.range (G N)}.Finite := by
  have he : ∀ᶠ N in atTop, ∀ R : Ambient ≃ᵢ Ambient, R '' Set.range H ≠ Set.range (G N) := by
    by_cases h : ∃ n, RealizesPlane (G n) ∧
        ∃ P : Ambient ≃ᵢ Ambient, P '' Set.range H = Set.range (G n)
    · obtain ⟨n,hn,P,hP⟩ := h
      obtain ⟨δ,hδ,havoid⟩ := positive_width hn E hd
      filter_upwards [ht δ hδ] with N hN
      intro R hR
      apply havoid (P.symm.trans R)
      intro p
      have hx : P.symm (G n p) ∈ Set.range H := by
        have hp : G n p ∈ P '' Set.range H := hP.symm ▸ Set.mem_range_self p
        obtain ⟨y,hy,he⟩ := hp
        rwa [← he, P.symm_apply_apply]
      have hy : R (P.symm (G n p)) ∈ Set.range (G N) :=
        hR ▸ Set.mem_image_of_mem R hx
      obtain ⟨q,hq⟩ := hy
      change ∃ y ∈ E, dist (R (P.symm (G n p))) y < δ
      rw [← hq]
      exact hN q
    · filter_upwards [hg] with N hN
      exact fun R hR => h ⟨N,hN,R,hR⟩
  obtain ⟨m,hm⟩ := eventually_atTop.mp he
  refine (Set.finite_Iio m).subset ?_
  rintro N ⟨R,hR⟩
  exact lt_of_not_ge fun hn => hm N hn R hR

/-- Choose a strictly increasing sequence of good frequencies, each
avoiding every congruence class selected earlier. -/
private theorem choose_frequencies {G : ℕ → Surface} {P : ℕ → Prop}
    (hp : ∀ᶠ N in atTop, P N)
    (hf : ∀ H : Surface,
      {N | ∃ R : Ambient ≃ᵢ Ambient, R '' Set.range H = Set.range (G N)}.Finite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n, P (φ n)) ∧
      Pairwise (fun i j => ∀ R : Ambient ≃ᵢ Ambient,
        R '' Set.range (G (φ i)) ≠ Set.range (G (φ j))) := by
  let r (i j : ℕ) := i < j ∧ ∀ R : Ambient ≃ᵢ Ambient,
    R '' Set.range (G i) ≠ Set.range (G j)
  have hex (I : Finset ℕ) (_ : ∀ i ∈ I, P i) : ∃ j, P j ∧ ∀ i ∈ I, r i j := by
    apply (hp.and _).exists
    apply (eventually_all_finset I).mpr
    intro i _
    obtain ⟨m,hm⟩ := (hf (G i)).bddAbove
    filter_upwards [eventually_gt_atTop i, eventually_gt_atTop m] with j hi hj
    exact ⟨hi, fun R hR => hj.not_ge (hm (show j ∈ _ from ⟨R,hR⟩))⟩
  obtain ⟨φ,hφ,hr⟩ := exists_seq_of_forall_finset_exists P r hex
  refine ⟨φ,fun i j hij => (hr i j hij).1,hφ,?_⟩
  intro i j hij R he
  rcases lt_or_gt_of_ne hij with h | h
  · exact (hr i j h).2 R he
  · apply (hr j i h).2 R.symm
    rw [← he]
    exact R.toEquiv.symm_image_image _

/-- Fix L and the corrected sequence before choosing a plane or tube width.
One ambient motion works for every N and every width for the chosen plane. -/
theorem fixed_index_family (hc : 0 < c) (hc1 : c < 1)
    (ha : Approximates s Ω c normalFrame A) (hg : IndependentGraph.Proposition4_1 A.F)
    (hi : HasUniformInverse A.F) :
    ∃ L ≥ 4, ∃ C > (0 : ℝ), ∃ F : ℕ → Surface,
      (∀ᶠ N in atTop, CorrectedGraph s c A L N C (F N)) ∧
      ∀ E : AffineSubspace ℝ Ambient, Module.finrank ℝ E.direction = 2 →
        ∃ (Q : Ambient ≃ₗᵢ[ℝ] Ambient) (b : Ambient), (∀ z, Q (horizontal z) + b ∈ E) ∧
          (∀ δ : ℝ, 0 < δ → ∀ᶠ N in atTop, InTube E δ (relocated c Q b (F N))) ∧
          (∀ H : Surface, {N | ∃ R : Ambient ≃ᵢ Ambient,
            R '' Set.range H = Set.range (relocated c Q b (F N))}.Finite) := by
  classical
  obtain ⟨L,hL,C,hC,h⟩ := fixed_index_realizations hc hc1 ha hg hi
  let F (N : ℕ) := if h : ∃ f, CorrectedGraph s c A L N C f then h.choose else (0 : Surface)
  have hF : ∀ᶠ N in atTop, CorrectedGraph s c A L N C (F N) := by
    filter_upwards [h] with N hN
    rw [show F N = hN.choose from dif_pos hN]
    exact hN.choose_spec
  refine ⟨L,hL,C,hC,F,hF,?_⟩
  intro E hd
  obtain ⟨Q,b,hQ⟩ := affine_plane_motion E hd
  have ht (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ N in atTop, InTube E δ (relocated c Q b (F N)) := by
    obtain ⟨m,hm⟩ := exists_nat_gt (C / (δ / 2))
    filter_upwards [hF,eventually_ge_atTop m] with N hN hNm
    apply hN.relocated_inTube hQ
    have hn : 0 < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hN.frequency
    rw [div_lt_iff₀ hn, mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < δ / 2)).mp (hm.trans_le (by exact_mod_cast hNm))
  have hr : ∀ᶠ N in atTop, RealizesPlane (relocated c Q b (F N)) :=
    hF.mono fun _ hN => hN.relocated_realizes Q b
  exact ⟨Q,b,hQ,ht,finite_rigid_copies E hd hr ht⟩

/-- Corollary 7.1 in its fixed-truncation form. Every surface is obtained
from a graph satisfying the weighted correction estimate, with one strictly
increasing sequence of frequencies and one common ambient motion. -/
theorem fixed_index_noncongruent (hc : 0 < c) (hc1 : c < 1)
    (ha : Approximates s Ω c normalFrame A) (hg : IndependentGraph.Proposition4_1 A.F)
    (hi : HasUniformInverse A.F) :
    ∃ L ≥ 4, ∃ C > (0 : ℝ), ∃ F : ℕ → Surface,
      ∀ E : AffineSubspace ℝ Ambient, Module.finrank ℝ E.direction = 2 →
        ∃ (Q : Ambient ≃ₗᵢ[ℝ] Ambient) (b : Ambient), (∀ z, Q (horizontal z) + b ∈ E) ∧
        ∀ ε : ℝ, 0 < ε → ∃ φ : ℕ → ℕ, StrictMono φ ∧
          (∀ n, CorrectedGraph s c A L (φ n) C (F (φ n)) ∧
            RealizesPlane (relocated c Q b (F (φ n))) ∧ InTube E ε (relocated c Q b (F (φ n)))) ∧
          Pairwise (fun i j => ∀ R : Ambient ≃ᵢ Ambient,
            R '' Set.range (relocated c Q b (F (φ i))) ≠ Set.range (relocated c Q b (F (φ j)))) := by
  obtain ⟨L,hL,C,hC,F,hF,h⟩ := fixed_index_family hc hc1 ha hg hi
  refine ⟨L,hL,C,hC,F,?_⟩
  intro E hd
  obtain ⟨Q,b,hQ,ht,hfin⟩ := h E hd
  refine ⟨Q,b,hQ,?_⟩
  intro ε hε
  refine choose_frequencies (P := fun N => CorrectedGraph s c A L N C (F N) ∧
    RealizesPlane (relocated c Q b (F N)) ∧ InTube E ε (relocated c Q b (F N))) ?_ hfin
  filter_upwards [hF,ht ε hε] with N hN hthin
  exact ⟨hN,hN.relocated_realizes Q b,hthin⟩

/-- The statement of Corollary 7.1, forgetting the frequency labels. -/
theorem noncongruent_embeddings (hc : 0 < c) (hc1 : c < 1)
    (ha : Approximates s Ω c normalFrame A) (hg : IndependentGraph.Proposition4_1 A.F)
    (hi : HasUniformInverse A.F)
    (E : AffineSubspace ℝ Ambient) (hd : Module.finrank ℝ E.direction = 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ G : ℕ → Surface, (∀ n, RealizesPlane (G n) ∧ InTube E ε (G n)) ∧
      Pairwise (fun i j => ∀ R : Ambient ≃ᵢ Ambient,
        R '' Set.range (G i) ≠ Set.range (G j)) := by
  obtain ⟨_,_,_,_,F,h⟩ := fixed_index_noncongruent hc hc1 ha hg hi
  obtain ⟨Q,b,_,hseq⟩ := h E hd
  obtain ⟨φ,_,hr,hpair⟩ := hseq ε hε
  exact ⟨fun n => relocated c Q b (F (φ n)),fun n => (hr n).2,hpair⟩

end HyperbolicPlane.Profiles.Planar
