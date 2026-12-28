import HyperbolicSpace.Strip
import HyperbolicSpace.Metric

/-! An analyticity obstruction for the repeated strip in Section 11. -/

noncomputable section
open scoped Topology
open Filter

namespace HyperbolicSpace

/-- Analytic continuation would extend a strip period to every height.
Conjugating by the deck transformations would then give arbitrarily small
periods along a nonzero horizontal direction, contradicting immersion. -/
theorem not_analytic_of_deck_period {r : ℕ} (hr : 1 ≤ r)
    {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {F : Point r → Target r} {v : Target r}
    (hF : Isometric F) (hd : ∀ p, F (deck L p) = F p + v)
    (hper : ∀ (z : Fin r → ℤ) (p : Point r), p.1 ∈ Set.Ico 0 L →
      F (p.1, p.2 + fun i => (z i : ℝ) * T) = F p) :
    ¬ ∀ p, AnalyticAt ℝ F p := by
  intro ha
  let w : Point r := (0, fun _ => T)
  have hwa : AnalyticOnNhd ℝ (fun p => F (p + w)) Set.univ := by
    intro p _
    exact (ha (p + w)).comp (f := fun q => q + w) (analyticAt_id.add analyticAt_const)
  have hw : (fun p => F (p + w)) = F := by
    let p₀ : Point r := (L / 2, 0)
    apply hwa.eq_of_eventuallyEq (fun p _ => ha p) (z₀ := p₀)
    have hp₀ : p₀.1 ∈ Set.Ioo 0 L := ⟨half_pos hL, half_lt_self hL⟩
    filter_upwards [continuous_fst.continuousAt (x := p₀) (isOpen_Ioo.mem_nhds hp₀)]
      with p hp
    have hp' : p.1 ∈ Set.Ioo 0 L := hp
    obtain ⟨a,b⟩ := p
    simpa [w, Prod.mk_add_mk] using hper (fun _ => 1) (a,b) ⟨hp'.1.le, hp'.2⟩
  have hzero (k : ℤ) : F (Real.exp (-(k * L)) • w) = F 0 := by
    let p : Point r := (-(k * L), 0)
    have heq : F (deck (k * L) (p + w)) = F (deck (k * L) p) := by
      rw [deck_zsmul hd, deck_zsmul hd, show F (p + w) = F p from congrFun hw p]
    simpa [deck, p, w, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_zero_zero] using heq
  have ht : Tendsto (fun k : ℤ => Real.exp (-(k * L))) atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => (Real.exp_pos _).ne'⟩
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_intCast_atTop_atTop.atTop_mul_const hL)
  let line : ℝ → Point r := fun t => t • w
  have hline : AnalyticOnNhd ℝ (F ∘ line) Set.univ := by
    intro t _
    exact (ha (line t)).comp (f := line) (analyticAt_id.smul analyticAt_const)
  have heq : F ∘ line = fun _ => F 0 :=
    hline.eq_of_frequently_eq (fun _ _ => analyticAt_const)
      (ht.frequently (Frequently.of_forall hzero))
  have dline : HasDerivAt line w 0 := by
    simpa [line] using (hasDerivAt_id' (0 : ℝ)).smul_const w
  have d := (ha (line 0)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 dline
  rw [heq] at d
  have hw0 : w = 0 := injective_derivative hF (line 0) (by simpa using d.deriv.symm)
  exact hT.ne' (congrArg (fun q : Point r => q.2 ⟨0, hr⟩) hw0)

end HyperbolicSpace
