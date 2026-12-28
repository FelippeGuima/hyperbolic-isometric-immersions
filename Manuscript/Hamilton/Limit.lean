import Manuscript.Hamilton.Decay

/-! Summable differences in every seminorm and the limit equation. -/
noncomputable section
open Filter Set Real
open scoped Topology
namespace Manuscript.Hamilton

universe u v w z
variable {E : Type u} [AddCommGroup E] [Module ℝ E]
  {F : Type v} [AddCommGroup F] [Module ℝ F]
  {e : ℕ → Seminorm ℝ E} {f : ℕ → Seminorm ℝ F} {Φ : E → F} {p : E}
  {k m d : ℕ} {r : ℝ} {H : ℝ → E → F → E}

variable {T : ℝ} {y : F}

private theorem telescope {X : ℕ → E} (s : Seminorm ℝ E) {b : ℕ → ℝ} {N : ℕ}
    (h : ∀ i ≥ N, s (X (i+1) - X i) ≤ b i - b (i+1)) {i j : ℕ}
    (hi : N ≤ i) (hj : i ≤ j) : s (X j - X i) ≤ b i - b j := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have ha := map_add_le_add s (X (j+1)-X j) (X j-X i)
    rw [sub_add_sub_cancel] at ha
    exact ha.trans ((add_le_add (h j (hi.trans hj)) ih).trans (by linarith))

theorem NewtonControl.limit [UniformSpace E] (hc : NewtonControl e f Φ p k m d r H)
    (he : tameSpace.{u,w} e)
    (ho : AdmissibleOrbit e f Φ p k m r T H y)
    (hr : Rapid f Φ p k d T H y) :
    ∃ x : E, Tendsto (orbit H p T y) atTop (𝓝 x) ∧ e m (x-p) ≤ r := by
  letI : IsUniformAddGroup E := he.2.1
  letI : CompleteSpace E := he.2.2.1
  let X := orbit H p T y
  let b (i : ℕ) := exp (-scale T i)
  have hb : Tendsto b atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (scale_top ho.1))
  have htop := he.2.2.2.2.1
  have hmono := he.2.2.2.2.2.1
  have hC : CauchySeq X := by
    rw [cauchySeq_iff_tendsto,uniformity_eq_comap_nhds_zero,tendsto_comap_iff,htop.tendsto_nhds]
    intro n ε hε
    let j := max n d
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((hc.step_bound ho hr j (le_max_right ..)).and (hb.eventually (gt_mem_nhds hε)))
    have hlt (i l : ℕ) (hi : N ≤ i) (hl : i ≤ l) : e n (X l-X i) < ε := by
      have ht : e j (X l-X i) ≤ b i - b l :=
        telescope (X := X) (b := b) (e j) (fun t h => (hN t h).1) hi hl
      exact ((hmono _ (show n ≤ j from le_max_left ..)).trans
        (ht.trans (sub_le_self _ (exp_pos _).le))).trans_lt (hN i hi).2
    filter_upwards [eventually_ge_atTop (N,N)] with q hq
    change e n (X q.2 - X q.1 - 0) < ε
    rw [sub_zero]
    rcases le_total q.1 q.2 with h|h
    · exact hlt _ _ hq.1 h
    · rw [map_sub_rev]
      exact hlt _ _ hq.2 h
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨x,hx,?_⟩
  have hlim := (htop.continuous_seminorm m).continuousAt.tendsto.comp
    (hx.sub (tendsto_const_nhds (x := p)))
  exact le_of_tendsto hlim (Eventually.of_forall fun i => (ho.2 i).1)

theorem NewtonControl.solve [UniformSpace E] [UniformSpace F]
    (hc : NewtonControl e f Φ p k m d r H)
    (he : tameSpace.{u,w} e) (hf : tameSpace.{v,z} f) (hsep : ∀ z, f k z = 0 → z = 0)
    (hcont : ∀ x, e m (x-p) ≤ r → ContinuousAt Φ x)
    (ho : AdmissibleOrbit e f Φ p k m r T H y)
    (hr : ∀ i, f k (y-Φ (orbit H p T y i)) ≤ exp (-(8*(d:ℝ)+12)*scale T i)) :
    ∃ x : E, e m (x-p) ≤ r ∧ Φ x = y := by
  letI : IsUniformAddGroup F := hf.2.1
  obtain ⟨x,hx,hb⟩ := hc.limit he ho (hc.rapid ho hr)
  refine ⟨x,hb,Eq.symm (sub_eq_zero.mp (hsep _ ?_))⟩
  have ht := (hf.2.2.2.2.1.continuous_seminorm k).continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := y)).sub ((hcont x hb).tendsto.comp hx))
  have hzero : Tendsto (fun i => exp (-scale T i)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (scale_top ho.1))
  apply le_antisymm _ (apply_nonneg _ _)
  refine le_of_tendsto_of_tendsto ht hzero (Eventually.of_forall fun i => (hr i).trans ?_)
  exact (exp_residual_le (by linarith [Nat.cast_nonneg (α := ℝ) d]) le_rfl
    (ho.1.trans (scale_ge ho.1 i))).1

end Manuscript.Hamilton
