import HyperbolicPlane.TubeVariation

/-! Global injectivity of the tube on a thickness chosen independently of L, §4. -/
noncomputable section
open Set Metric
namespace HyperbolicPlane.Profiles

theorem tubeDomain_mono {δ δ' : ℝ} (h : δ ≤ δ') : tubeDomain δ ⊆ tubeDomain δ' := by
  intro p hp
  have he := div_le_div_of_nonneg_right h (show 0 ≤ 1+(p 0)^2 by positivity)
  exact ⟨hp.1.trans_le he,hp.2.trans_le he⟩

theorem isOpen_tubeDomain (δ : ℝ) : IsOpen (tubeDomain δ) := by
  have hf : Continuous (fun p : V 4 => δ/(1+(p 0)^2)) := continuous_const.div
    (continuous_const.add ((continuous_apply 0).pow 2)) (fun _ => by positivity)
  exact (isOpen_lt (continuous_abs.comp (continuous_apply 2)) hf).inter
    (isOpen_lt (continuous_abs.comp (continuous_apply 3)) hf)

structure RegularTube (g : Geometry) (L N : ℕ) (δ B C : ℝ) : Prop where
  injective : Set.InjOn (tubeChart g L N) (tubeDomain δ)
  lower : ∀ p ∈ tubeDomain δ, ∀ v : V 4, ‖v‖ ≤ B*(1+(p 0)^2)*‖fderiv ℝ (tubeChart g L N) p v‖
  variation : ∀ p q : V 4, |p 2| ≤ 1 → |p 3| ≤ 1 →
    ‖fderiv ℝ (tubeChart g L N) p - fderiv ℝ (tubeChart g L N) q‖ ≤ C*‖p-q‖

/-- If a collision is confined to a sufficiently small ball, the linear lower bound
and the variation along the intervening segment force the parameters to coincide. -/
private theorem local_tube_inj {Ψ : V 4 → V 4} (hΨ : Differentiable ℝ Ψ) {p q : V 4} {B C : ℝ}
    (hB : 0 < B) (hC : 0 ≤ C) (hL : ∀ v, ‖v‖ ≤ B*‖fderiv ℝ Ψ p v‖)
    (hvar : ∀ r, ‖fderiv ℝ Ψ r-fderiv ℝ Ψ p‖ ≤ C*‖r-p‖) (hs : B*C*‖q-p‖ ≤ 1/2)
    (hc : Ψ p=Ψ q) : p=q := by
  have hsub : segment ℝ p q ⊆ closedBall p ‖q-p‖ :=
    (convex_closedBall p _).segment_subset (mem_closedBall_self (norm_nonneg _))
      (mem_closedBall.mpr (by rw [dist_eq_norm]))
  have h := (convex_segment p q).norm_image_sub_le_of_norm_fderiv_le' (fun r _ => hΨ r)
    (fun r hr => (hvar r).trans (mul_le_mul_of_nonneg_left
      (by simpa only [dist_eq_norm] using mem_closedBall.mp (hsub hr)) hC))
    (left_mem_segment ..) (right_mem_segment ..)
  rw [hc,sub_self,zero_sub,norm_neg] at h
  have hh := (hL (q-p)).trans (mul_le_mul_of_nonneg_left h hB.le)
  have hs' := mul_le_mul_of_nonneg_right hs (norm_nonneg (q-p))
  have hz : ‖q-p‖ = 0 := by linarith only [hh,hs',norm_nonneg (q-p)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

theorem regular_tube_exists (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) :
    ∃ δ > (0:ℝ), δ ≤ 1 ∧ ∃ B > (0:ℝ), ∃ C > (0:ℝ), ∀ L ≥ 2, ∃ N₀ ≥ 1, ∀ N ≥ N₀,
      RegularTube g L N δ B C := by
  obtain ⟨ρ,hρ,B,hB,hL⟩ := tubeChart_conorm g hg
  obtain ⟨C,hC,hvar⟩ := tubeChart_derivative_variation g hg
  obtain ⟨A,hA,hslope⟩ := tube_slow_slopes g hg
  let b := g.seed.b/2
  have hb : 0 < b := half_pos g.seed.b_range.1
  let K := max (8/b) (max ((8+8*A/b)/g.c) 4)
  have hK : 0 < K := (by positivity : (0:ℝ)<8/b).trans_le (le_max_left ..)
  let δ := min ρ (min 1 (min (b/4) (1/(2*B*C*K))))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hdρ : δ ≤ ρ := min_le_left ..
  have hd := min_le_right ρ (min 1 (min (b/4) (1/(2*B*C*K))))
  have hd₁ : δ ≤ 1 := hd.trans (min_le_left ..)
  have hdb : δ ≤ b/4 := (hd.trans (min_le_right ..)).trans (min_le_left ..)
  have hds : δ ≤ 1/(2*B*C*K) := (hd.trans (min_le_right ..)).trans (min_le_right ..)
  refine ⟨δ,hδ,hd₁,B,hB,C,hC,fun L hOrd => ?_⟩
  obtain ⟨n,hn,HL⟩ := hL L hOrd
  obtain ⟨m,hm,HV⟩ := hvar L hOrd
  obtain ⟨j,hj,HS⟩ := hslope L hOrd
  refine ⟨max n (max m j),hn.trans (le_max_left ..),fun N hN => ?_⟩
  have hn' := (le_max_left ..).trans hN
  have hm' := ((le_max_left ..).trans (le_max_right ..)).trans hN
  have hj' := ((le_max_right ..).trans (le_max_right ..)).trans hN
  refine ⟨?_,fun p hp => HL N hn' p (tubeDomain_mono hdρ hp),HV N hm'⟩
  intro p hp q hq he
  let w := 1+(p 0)^2
  have hw : 0 < w := by dsimp [w]; positivity
  have hδw : δ/w ≤ 1 := (div_le_self hδ.le (by dsimp [w]; nlinarith [sq_nonneg (p 0)])).trans hd₁
  have hr : ‖q-p‖ ≤ K*(δ/w) := by
    rw [norm_sub_rev]
    exact tube_collision_local g hg L N hA.le hb (fun t u => (HS N hj' t u).1) (fun t u => (HS N hj' t u).2)
      hδ.le (by linarith) hp hq he
  have hvariation (r : V 4) : ‖fderiv ℝ (tubeChart g L N) r - fderiv ℝ (tubeChart g L N) p‖ ≤ C*‖r-p‖ := by
    rw [norm_sub_rev (fderiv ℝ _ r),norm_sub_rev r]
    exact HV N hm' p r (hp.1.le.trans hδw) (hp.2.le.trans hδw)
  have hsmall : B*w*C*‖q-p‖ ≤ 1/2 := by
    have hs := (le_div_iff₀ (show 0 < 2*B*C*K by positivity)).mp hds
    calc
      _ ≤ B*w*C*(K*(δ/w)) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = B*C*K*δ := by field_simp [hw.ne']
      _ ≤ _ := by linarith only [hs]
  exact local_tube_inj ((tubeChart_smooth g hg L N).differentiable (by simp)) (mul_pos hB hw) hC.le
    (HL N hn' p (tubeDomain_mono hdρ hp)) hvariation hsmall he

end HyperbolicPlane.Profiles
