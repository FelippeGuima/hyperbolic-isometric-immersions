import HyperbolicSpace.CorrectionStep
import HyperbolicSpace.LimitMetric

/-! Relative metric correction for smooth data with controlled derivatives.
All variations vanish identically on the prescribed open collars. -/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace HyperbolicSpace.Annulus

theorem allowed_zero (O : Set ℝ) : Allowed O 0 := by
  exact ⟨fun p i => by simp, fun u θ => rfl, fun u hu θ => rfl⟩

structure Scheme (M a K δ : ℝ) (O : Set ℝ) (J : Surface) (G : Tensor) where
  schedule : Schedule a K δ
  openSet : IsOpen O
  scale_one : 1 ≤ a
  nonneg : 0 ≤ K
  small : δ ≤ M
  initial : SurfaceControl a M J
  equivariant : IsEquivariant J
  periodic : IsPeriodic J
  stable : ∀ B V, SurfaceControl B δ V → Guard (2*M) (J+V)
  estimate : StepBound (2*M) a K
  error : TensorControl a (schedule.error 0) (G - metric J)
  compatible : Compatible O (G - metric J)

namespace Scheme

variable {M a K δ : ℝ} {O : Set ℝ} {J : Surface} {G : Tensor}
    (S : Scheme M a K δ O J G)

/-- At stage n the perturbation is bounded by the partial sum of sizes
and the residual is bounded by the n-th error budget. -/
structure Valid (n : ℕ) (W : Surface) : Prop where
  allowed : Allowed O W
  control : SurfaceControl (S.schedule.scale n) (∑ k ∈ Finset.range n, S.schedule.size k) W
  error : TensorControl (S.schedule.scale n) (S.schedule.error n) (G - metric (J+W))
  compatible : Compatible O (G - metric (J+W))

theorem start : S.Valid 0 0 := by
  refine ⟨allowed_zero O, ?_, ?_, ?_⟩
  · simp only [Finset.range_zero, Finset.sum_empty]
    exact surfaceControl_zero _
  · simpa only [S.schedule.start, add_zero] using S.error
  · simpa only [add_zero] using S.compatible

theorem step {n : ℕ} {W : Surface} (hw : S.Valid n W) :
    ∃ V : Surface, S.Valid (n+1) (W+V) ∧ Allowed O V ∧
      SurfaceControl (S.schedule.scale (n+1)) (S.schedule.size n) V := by
  have hw₀ := hw.control.mono
    ((S.schedule.summable.sum_le_tsum _ (fun i _ => S.schedule.nonneg i)).trans S.schedule.small)
  have hj := ((S.initial.raise (S.schedule.lower n)).add hw₀).mono
    (show M + δ ≤ 2*M by linarith [S.small])
  have hs := S.schedule.step n
  obtain ⟨V,hv,hv₀,he⟩ := correction_step S.openSet S.estimate S.scale_one
    (S.schedule.lower n) (sub_pos.mpr hs) (by
      rw [add_sub_cancel]
      exact S.schedule.upper (n+1)) (S.schedule.pos n) hj (S.stable _ _ hw₀)
    (S.equivariant.add hw.allowed.equivariant) (S.periodic.add hw.allowed.periodic)
    hw.error hw.compatible
  rw [add_sub_cancel] at hv₀
  have hv₁ := hv₀.mono (S.schedule.cost n)
  have e : G - metric (J+(W+V)) = -metric V := by
    rw [← add_assoc, metric_add hj.smooth hv₁.smooth, he]
    abel
  refine ⟨V, ⟨hw.allowed.add hv, ?_, ?_, ?_⟩, hv, hv₁⟩
  · rw [Finset.sum_range_succ]
    exact (hw.control.raise hs.le).add hv₁
  · rw [e]
    exact (metric_control (S.scale_one.trans (S.schedule.lower _)) hv₁).neg.mono
      (S.schedule.quadratic n)
  · rw [e]
    exact hv.metric_neg S.openSet hv₁.smooth

theorem corrections :
    ∃ V : ℕ → Surface, (∀ n, S.Valid n (∑ k ∈ Finset.range n, V k)) ∧
      (∀ n, Allowed O (V n)) ∧ (∀ n, SurfaceControl (a+1) (S.schedule.size n) (V n)) := by
  let T (n : ℕ) := {W : Surface // S.Valid n W}
  let inc (n : ℕ) (w : T n) := (S.step w.property).choose
  let advance (n : ℕ) (w : T n) : T (n+1) :=
    ⟨w.val + inc n w, (S.step w.property).choose_spec.1⟩
  let W : ∀ n, T n := Nat.rec (motive := T) ⟨0, S.start⟩ advance
  let V := fun n => inc n (W n)
  have he (n) : ∑ k ∈ Finset.range n, V k = (W n).val := by
    induction n with
    | zero => rw [Finset.range_zero, Finset.sum_empty]; rfl
    | succ n ih => rw [Finset.sum_range_succ, ih]
  refine ⟨V, fun n => ?_, fun n => (S.step (W n).property).choose_spec.2.1,
    fun n => (S.step (W n).property).choose_spec.2.2.raise (S.schedule.upper _)⟩
  rw [he]
  exact (W n).property

include S in
theorem solve :
    ∃ V : Surface, ContDiff ℝ ∞ V ∧ Allowed O V ∧ metric (J+V) = G := by
  obtain ⟨V,hv,hv₀,hv₁⟩ := S.corrections
  have hs := S.schedule.summable
  refine ⟨_, smooth_series hs hv₁, ⟨?_,?_,?_⟩, metric_limit S.initial.smooth hs hv₁ ?_⟩
  · intro p i
    dsimp only
    simp_rw [fun n => (hv₀ n).equivariant p i]
    rw [tsum_mul_left]
  · intro u θ
    funext i
    exact tsum_congr fun n => congrFun ((hv₀ n).periodic u θ) i
  · intro u hu θ
    funext i
    simp only [fun n => (hv₀ n).fixed u hu θ, Pi.zero_apply, tsum_zero]
  · intro i p
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hs.tendsto_atTop_zero
    rw [dist_comm, Real.dist_eq]
    have h := ((hv n).error i).val p
    have hg := sub_pos.mpr (S.schedule.step n)
    exact h.trans ((le_mul_of_one_le_left (S.schedule.pos n).le
      (Real.one_le_exp_iff.mpr (div_nonneg S.nonneg hg.le))).trans (S.schedule.cost n))

end Scheme

/-- Relative correction on the entire coordinate cover. Only the
restriction to an annulus is used. The initial scale is arbitrary and
the threshold is independent of the particular immersion and collars. -/
theorem relative_correction (A M : ℝ) (hM : 1 ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (J : Surface) (G : Tensor) (O : Set ℝ), IsOpen O →
      SurfaceControl A M J → Guard M J → IsEquivariant J → IsPeriodic J →
      TensorControl A ε (G - metric J) → Compatible O (G - metric J) →
      ∃ V : Surface, ContDiff ℝ ∞ V ∧ Allowed O V ∧ metric (J+V) = G := by
  obtain ⟨δ,hδ,hstable⟩ := guard_stable M hM
  obtain ⟨a,K,ha,hA,hK,hstep⟩ := inverse_estimate (2*M) (by linarith) A
  obtain ⟨s⟩ := schedule_exists a K (min δ M) hK (lt_min hδ (by linarith))
  refine ⟨s.error 0,s.pos 0,?_⟩
  intro J G O hO hJ hg he hp hH hc
  let S : Scheme M a K (min δ M) O J G :=
    ⟨s,hO,ha,hK,min_le_right _ _,hJ.raise hA,he,hp,
      fun B V hv => hstable A B J V hJ hg (hv.mono (min_le_left _ _)),
      hstep,fun i => (hH i).raise hA,hc⟩
  exact S.solve

end HyperbolicSpace.Annulus
