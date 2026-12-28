import HyperbolicPlane.PlaneMotion
import HyperbolicPlane.Nonplanar

/-! Compactness of the orthogonal parts of rigid motions, followed by finite avoidance. -/
noncomputable section
open Filter Topology
namespace HyperbolicPlane

/-- Remove the translations. Compactness of the closed operator unit ball
gives one subsequence working simultaneously for all differences. -/
theorem rigid_subsequence (R : ℕ → Ambient ≃ᵢ Ambient) :
    ∃ (Q : Ambient ≃ₗᵢ[ℝ] Ambient) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ x y, Tendsto (fun n => R (φ n) x - R (φ n) y) atTop (𝓝 (Q x - Q y)) := by
  let A (n : ℕ) := (R n).toRealLinearIsometryEquiv.toLinearIsometry.toContinuousLinearMap
  have hn (n : ℕ) (x : Ambient) : ‖A n x‖ = ‖x‖ := (R n).toRealLinearIsometryEquiv.norm_map x
  have hb (n : ℕ) : A n ∈ Metric.closedBall (0 : Ambient →L[ℝ] Ambient) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (A n).opNorm_le_bound zero_le_one (fun x => by rw [hn, one_mul])
  obtain ⟨B, _, φ, hφ, hB⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  have heval (x : Ambient) : Tendsto (fun n => A (φ n) x) atTop (𝓝 (B x)) :=
    (show Continuous (fun L : Ambient →L[ℝ] Ambient => L x) by fun_prop).continuousAt.tendsto.comp hB
  have hiso (x : Ambient) : ‖B x‖ = ‖x‖ := by
    have h := (heval x).norm
    simp only [hn] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  let L : Ambient →ₗᵢ[ℝ] Ambient := ⟨B.toLinearMap, hiso⟩
  refine ⟨L.toLinearIsometryEquiv rfl, φ, hφ, fun x y => ?_⟩
  apply ((heval x).sub (heval y)).congr
  intro n
  change (R (φ n)).toRealLinearIsometryEquiv x - (R (φ n)).toRealLinearIsometryEquiv y = _
  rw [IsometryEquiv.toRealLinearIsometryEquiv_apply, IsometryEquiv.toRealLinearIsometryEquiv_apply]
  abel

/-- For each fixed realization, no rigid copy fits in a sufficiently thin tube.
The lower bound need not be uniform over all realizations. -/
theorem positive_width {F : Surface} (hf : RealizesPlane F)
    (E : AffineSubspace ℝ Ambient) (hd : Module.finrank ℝ E.direction = 2) :
    ∃ δ > (0 : ℝ), ∀ R : Ambient ≃ᵢ Ambient, ¬ InTube E δ (R ∘ F) := by
  by_contra! h
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose R hR using fun n => h (r n) (by unfold r; positivity)
  obtain ⟨Q, φ, hφ, hQ⟩ := rigid_subsequence R
  have hmove := hf.move Q 0
  apply nonplanar hmove.1 hmove.2.2.2 E.direction hd
  intro p q
  simp only [add_zero]
  choose u hu du using fun n => hR (φ n) p
  choose v hv dv using fun n => hR (φ n) q
  have hdif : Tendsto (fun n => u n - v n) atTop (𝓝 (Q (F p) - Q (F q))) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hs := (hr.comp hφ.tendsto_atTop).eventually (gt_mem_nhds (show (0 : ℝ) < ε/4 by positivity))
    filter_upwards [hs, Metric.tendsto_nhds.mp (hQ (F p) (F q)) (ε/2) (by positivity)] with n hn hx
    change r (φ n) < ε/4 at hn
    have hx' := dist_sub_sub_le (R (φ n) (F p)) (R (φ n) (F q)) (u n) (v n)
    have hu' : dist (R (φ n) (F p)) (u n) < ε/4 := (du n).trans hn
    have hv' : dist (R (φ n) (F q)) (v n) < ε/4 := (dv n).trans hn
    apply lt_of_le_of_lt (dist_triangle _ (R (φ n) (F p) - R (φ n) (F q)) _)
    rw [dist_comm (u n - v n)]
    linarith
  exact E.direction.closed_of_finiteDimensional.mem_of_tendsto hdif
    (.of_forall fun n => AffineSubspace.vsub_mem_direction (hu n) (hv n))

/-- Each finite list excludes only finitely many positive thresholds.
Choose a new realization below all of them and the prescribed tolerance. -/
theorem separated_sequence (E : AffineSubspace ℝ Ambient)
    (hd : Module.finrank ℝ E.direction = 2)
    (thin : ∀ δ : ℝ, 0 < δ → ∃ F, RealizesPlane F ∧ InTube E δ F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : ℕ → Surface, (∀ n, RealizesPlane (F n) ∧ InTube E ε (F n)) ∧
      Pairwise (fun i j => ∀ Q : Ambient ≃ᵢ Ambient,
        Q '' Set.range (F i) ≠ Set.range (F j)) := by
  let S (F G : Surface) := ∀ Q : Ambient ≃ᵢ Ambient, Q '' Set.range F ≠ Set.range G
  have : IsSymm Surface S := by
    refine ⟨fun F G h Q he => h Q.symm ?_⟩
    rw [← he]
    exact Q.toEquiv.symm_image_image _
  apply exists_seq_of_forall_finset_exists' (fun F => RealizesPlane F ∧ InTube E ε F) S
  intro s hs
  have havoid : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ F ∈ s, ∀ R : Ambient ≃ᵢ Ambient, ¬ InTube E δ (R ∘ F) := by
    apply (eventually_all_finset s).mpr
    intro F hF
    obtain ⟨d, hd', h⟩ := positive_width (hs F hF).1 E hd
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd')] with δ hδ
    intro R hr
    apply h R
    intro p
    obtain ⟨y, hy, hdist⟩ := hr p
    exact ⟨y, hy, hdist.trans hδ⟩
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < ε :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)
  obtain ⟨δ, ha, hδ, hδε⟩ := (havoid.and (hpos.and hsmall)).exists
  obtain ⟨G, hG, ht⟩ := thin δ hδ
  refine ⟨G, ⟨hG, fun p => ?_⟩, fun F hF Q he => ha F hF Q ?_⟩
  · obtain ⟨y, hy, hdist⟩ := ht p
    exact ⟨y, hy, hdist.trans hδε⟩
  · intro p
    have hm : Q (F p) ∈ Set.range G := he ▸ Set.mem_image_of_mem Q (Set.mem_range_self p)
    obtain ⟨q, hq⟩ := hm
    change ∃ y ∈ E, dist (Q (F p)) y < δ
    rw [← hq]
    exact ht q

end HyperbolicPlane
