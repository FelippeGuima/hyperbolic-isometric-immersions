import Manuscript.Ancillary.Distance

/-! Completeness of the horospherical Riemannian length metric in §11.
Control the height of the tail of a Cauchy sequence from a single
base point. This gives a uniform comparison to the coordinate metric
on that tail. Straight segments give convergence in the reverse direction. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
open HyperbolicSpace
namespace Manuscript.Intrinsic

variable {r : ℕ}

theorem coord_lt {p q : Model r} {C ε : ℝ}
    (hε : 0 < ε) (hc : 0 < C) (hs : Real.exp (dist p q - p.coord.1) ≤ C)
    (h : dist p q < min ε (ε/C)) : dist p.coord q.coord < ε := by
  obtain ⟨hd,ht,hx⟩ := distance_bounds p.coord q.coord
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  rw [dist_comm,Prod.dist_eq,max_lt_iff,Real.dist_eq,dist_pi_lt_iff hε]
  refine ⟨ht.trans_lt h₁,fun i => ?_⟩
  rw [Real.dist_eq]
  exact ((hx i).trans (mul_le_mul_of_nonneg_right hs hd)).trans_lt
    ((lt_div_iff₀' hc).mp h₂)

theorem coord_cauchy {f : ℕ → Model r} (h : CauchySeq f) :
    CauchySeq (fun n => (f n).coord) := by
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp h 1 zero_lt_one
  let C := Real.exp (2-(f N).coord.1)
  have hc : 0 < C := Real.exp_pos _
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp h (min ε (ε/C)) (lt_min hε (div_pos hε hc))
  refine ⟨max M N,fun m hm n hn => ?_⟩
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hm
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  refine coord_lt hε hc (Real.exp_monotone ?_) (hM _ hm₁ _ hn₁)
  have ht : |(f m).coord.1 - (f N).coord.1| < 1 :=
    (distance_bounds (f N).coord (f m).coord).2.1.trans_lt (hN N le_rfl m hm₂)
  linarith [(abs_lt.mp ht).1,hN m hm₂ n hn₂]

theorem coord_continuous : Continuous (Model.coord (r := r)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  refine Metric.continuousAt_iff.mpr (fun ε hε => ?_)
  let C := Real.exp (1-p.coord.1)
  have hc : 0 < C := Real.exp_pos _
  refine ⟨min 1 (min ε (ε/C)),lt_min zero_lt_one (lt_min hε (div_pos hε hc)),?_⟩
  intro q hq
  rw [dist_comm] at hq ⊢
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hq
  exact coord_lt hε hc (Real.exp_monotone (by linarith)) h₂

theorem model_continuous : Continuous (Model.mk (r := r)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  filter_upwards [segment_small p hε] with q hq
  rw [dist_comm]
  exact hq

/-- The two topologies agree, even though the metrics differ. -/
def coordinates (r : ℕ) : Model r ≃ₜ Point r where
  toFun := Model.coord
  invFun := Model.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := coord_continuous
  continuous_invFun := model_continuous

instance completeModel (r : ℕ) : CompleteSpace (Model r) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete (coord_cauchy hf)
  exact ⟨⟨p⟩,model_continuous.continuousAt.tendsto.comp hp⟩

/-- An isometric immersion computes the same intrinsic lengths in the target.
No claim of equality with the ambient chord distance is used. -/
theorem immersed_length {F : Point r → Target r} (h : Isometric F)
    (hF : Differentiable ℝ F) {γ : ℝ → Point r} (hγ : ContDiff ℝ 1 γ) :
    (∫ s in (0:ℝ)..1, ‖deriv (F ∘ γ) s‖) = length γ := by
  have he : (fun s => ‖deriv (F ∘ γ) s‖) = speed γ := by
    funext s
    change ‖deriv (F ∘ γ) s‖ = Real.sqrt (metric (γ s) (deriv γ s) (deriv γ s))
    rw [((hF (γ s)).hasFDerivAt.comp_hasDerivAt s
      (((contDiff_one_iff_deriv.mp hγ).1 s).hasDerivAt)).deriv,
      ← (isometric_iff F).mp h,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  exact congrArg (fun g : ℝ → ℝ => ∫ s in (0:ℝ)..1, g s) he

end Manuscript.Intrinsic
