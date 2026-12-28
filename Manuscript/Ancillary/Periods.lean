import Manuscript.Ancillary.Limits

/-! The obstruction to real analyticity at the start of §6.
Analyticity would extend each local angular period in t, then the
accumulation of those periods would force constancy in x. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff Real RealInnerProductSpace
open IndependentApproximation

namespace Manuscript.ApproximationLimits

variable {c Ω : ℝ} {χ lam : ℝ → ℝ} {P : ℕ → Expansion} {N L : ℕ} {A : Expansion}

def oscillation (c : ℝ) (F : Plane → Space) (t x : ℝ) := F (t,x) - (c*x) • basis 0

theorem strip_period (hN : 1 ≤ N) (ha : ansatz c Ω χ lam L N A)
    {b : Strip} {t : ℝ} (ht : onStrip b t) :
    Function.Periodic (oscillation c A.F t) (2*π / k N b) := by
  obtain ⟨hF,_,hU,_⟩ := ha.2.2.2 b t ht
  intro x
  have he : k N b * (x + 2*π / k N b) = k N b * x + 2*π := by
    rw [mul_add,mul_div_cancel₀ _ (positive_k hN b).ne']
  simp only [oscillation,hF,add_sub_right_comm,sub_add_cancel,he]
  apply congrArg (A.curve t + ·)
  refine Finset.sum_congr rfl (fun i hi => ?_)
  exact congrArg ((z N b ^ i) • ·) ((hU i hi).2.2.2.1 _)

/-- Every strip contains an open t interval. On a two-sided strip we
can use just its positive component to propagate the identity. -/
theorem strip_open (b : Strip) : ∃ r : ℝ, ∀ᶠ t in 𝓝 r, onStrip b t := by
  have hw : 0 < h₀ := HyperbolicPlane.Profiles.width_pos
  cases b with
  | none =>
    refine ⟨0,?_⟩
    filter_upwards [(continuous_abs.continuousAt (x := (0:ℝ))).eventually
      (gt_mem_nhds (by simpa using hw : |(0:ℝ)| < h₀))] with t ht using le_of_lt ht
  | some j =>
    let r := ((j:ℝ)+3/2)*h₀
    have hr : 0 < r := by unfold r; positivity
    have hlo : ((j:ℝ)+1)*h₀ < r := by unfold r; linarith
    have hhi : r < ((j:ℝ)+2)*h₀ := by unfold r; linarith
    refine ⟨r,?_⟩
    filter_upwards [lt_mem_nhds hr,lt_mem_nhds hlo,gt_mem_nhds hhi] with t ht h₁ h₂
    rw [onStrip,abs_of_pos ht]
    exact ⟨h₁.le,h₂.le⟩

theorem analytic_period (hN : 1 ≤ N) (ha : ansatz c Ω χ lam L N A)
    (hF : ∀ p, AnalyticAt ℝ A.F p) (b : Strip) (t : ℝ) :
    Function.Periodic (oscillation c A.F t) (2*π / k N b) := by
  have hs (x : ℝ) : AnalyticOnNhd ℝ (fun r => oscillation c A.F r x) univ := by
    intro r _
    exact ((hF (r,x)).comp (f := fun u : ℝ => (u,x))
      (analyticAt_id.prod analyticAt_const)).fun_sub analyticAt_const
  obtain ⟨r,hr⟩ := strip_open b
  intro x
  exact congrFun ((hs (x+2*π/k N b)).eq_of_eventuallyEq (hs x)
    (hr.mono fun _ hu => strip_period hN ha hu x)) t

theorem periods_shrink (hN : 1 ≤ N) :
    Tendsto (fun j : ℕ => 2*π / k N (some j)) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · exact tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_mul_atTop
        (by positivity : 0 < (N:ℝ)))
  · exact Eventually.of_forall fun j => (div_pos (by positivity) (positive_k hN (some j))).ne'

theorem analytic_constant (hN : 1 ≤ N) (ha : ansatz c Ω χ lam L N A)
    (hF : ∀ p, AnalyticAt ℝ A.F p) (t : ℝ) :
    oscillation c A.F t = fun _ => A.F (t,0) := by
  have hs : AnalyticOnNhd ℝ (oscillation c A.F t) univ := by
    intro x _
    exact ((hF (t,x)).comp (f := fun u : ℝ => (t,u))
      (analyticAt_const.prod analyticAt_id)).fun_sub
      ((analyticAt_const.fun_mul analyticAt_id).fun_smul analyticAt_const)
  apply hs.eq_of_frequently_eq (fun _ _ => analyticAt_const) (z₀ := 0)
  apply (periods_shrink hN).frequently
  apply Eventually.frequently
  exact Eventually.of_forall fun j => by
    simpa [oscillation] using analytic_period hN ha hF (some j) t 0

theorem analytic_dx (hN : 1 ≤ N) (ha : ansatz c Ω χ lam L N A)
    (hF : ∀ p, AnalyticAt ℝ A.F p) (p : Plane) :
    partialCoord 1 A.F p = c • basis 0 := by
  have he : (fun x => A.F (p.1,x)) = fun x => A.F (p.1,0) + (c*x) • basis 0 :=
    funext fun x => sub_eq_iff_eq_add.mp (congrFun (analytic_constant hN ha hF p.1) x)
  have h := (((hasDerivAt_id' p.2).const_mul c).smul_const (basis 0)).const_add (A.F (p.1,0))
  rw [mul_one] at h
  change deriv (fun x => A.F (p.1,x)) p.2 = _
  rw [he]
  exact h.deriv

theorem analytic_speed (hc : 0 < c) (hN : 1 ≤ N) (ha : ansatz c Ω χ lam L N A)
    (hF : ∀ p, AnalyticAt ℝ A.F p) (p : Plane) : ‖partialCoord 1 A.F p‖ = c := by
  rw [analytic_dx hN ha hF,norm_smul,Real.norm_of_nonneg hc.le]
  simp [basis]

theorem eventually_nonanalytic (hc : 0 < c) (hc1 : c < 1) (hL : 2 ≤ L)
    (ha : ∀ N ≥ 1, ansatz c Ω χ lam L N (P N)) (hd : defectBounds c L P) :
    ∀ᶠ N in atTop, ¬ (∀ p, AnalyticAt ℝ (P N).F p) := by
  obtain ⟨C,hC⟩ := metric_bound hL hd
  filter_upwards [eventually_ge_atTop 1,(tendsto_const_div_atTop_nhds_zero_nat C).eventually
    (gt_mem_nhds (seed_defect_pos hc hc1 0))] with N hN h
  intro hF
  have he : |error c (P N).F 1 1 (0,0)| < a 0 ^ 2 - c ^ 2 :=
    (hC N hN (0,0) 1 1).trans_lt h
  rw [error,real_inner_self_eq_norm_sq,analytic_speed hc hN (ha N hN) hF] at he
  have : |c ^ 2 - a 0 ^ 2| < a 0 ^ 2 - c ^ 2 := by simpa [target] using he
  linarith [neg_le_abs (c^2 - a 0^2)]

theorem opening {B : ℕ → ℕ → Expansion} (hc : 0 < c) (hc1 : c < 1)
    (hb : MeetsEstimates c Ω χ lam B) (hL : 2 ≤ L) :
    TendstoUniformly (fun N => (B L N).F) (seedMap c) atTop ∧
    TendstoUniformly (fun N => gram (B L N).F) (desired c) atTop ∧
    ∀ᶠ N in atTop, ¬ (∀ p, AnalyticAt ℝ (B L N).F p) := by
  obtain ⟨ha,hp,hd,_,hs⟩ := hb L hL
  obtain ⟨hf,hg⟩ := uniform_limits hL ha hp hs hd
  exact ⟨hf,hg,eventually_nonanalytic hc hc1 hL ha hd⟩

end Manuscript.ApproximationLimits
