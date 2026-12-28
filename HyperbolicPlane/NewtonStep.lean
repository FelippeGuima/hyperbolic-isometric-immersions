import HyperbolicSpace.Definitions
import HyperbolicPlane.WeightedCauchy
import HyperbolicPlane.ComplexOperator

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Quantitative estimates for the rational Newton update on the weighted complex tubes. -/

noncomputable section
open Set
open scoped BigOperators ContDiff

namespace HyperbolicPlane
open JetStability
open private weight_one_le from HyperbolicPlane.WeightedCauchy

private def midWidth (n : ℕ) : ℝ := 1/2 + (2 : ℝ)⁻¹ ^ n * (3/8)

private theorem widths (n : ℕ) :
    1/2 ≤ newtonWidth (n+1) ∧ newtonWidth (n+1) < midWidth n ∧
    midWidth n < newtonWidth n ∧ newtonWidth n ≤ 1 ∧
    newtonWidth n - midWidth n = (8 * (2:ℝ)^n)⁻¹ ∧
    midWidth n - newtonWidth (n+1) = (8 * (2:ℝ)^n)⁻¹ := by
  have hp : 0 < (2:ℝ)⁻¹ ^ n := by positivity
  have hb : (2:ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  simp only [newtonWidth, midWidth, pow_succ, mul_inv_rev, ← inv_pow]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by ring, by ring⟩

theorem weightedDomain_mono {N : ℕ} (hN : 1 ≤ N) {b s t : ℝ} (h : s ≤ t) :
    weightedDomain N b s ⊆ weightedDomain N b t := by
  intro z hz
  exact lt_of_lt_of_le hz (mul_le_mul_of_nonneg_right h
    (Real.rpow_nonneg (zero_le_one.trans (weight_one_le hN _)) _))

/-- Cauchy's estimate with a dyadic half-step. The bound can be raised to any
order `k` between the derivative order and the fixed maximum order `m`. -/
private theorem cauchy_dyadic (m : ℕ) (E b : ℝ) (hb : 0 ≤ b) :
    ∃ C > (0:ℝ), ∀ {N n : ℕ}, 1 ≤ N → ∀ {s' s : ℝ}, 1/2 ≤ s' → s' < s → s ≤ 1 →
    s-s' = (8 * (2:ℝ)^n)⁻¹ → ∀ (u : ℂ × ℂ → ℂ), AnalyticOnNhd ℂ u (weightedDomain N b s) →
    ∀ {M : ℝ}, 0 ≤ M → (∀ z ∈ weightedDomain N b s, weight N z.1.re ^ E * ‖u z‖ ≤ M) →
    ∀ t x k : ℕ, t+x ≤ k → k ≤ m → ∀ z ∈ weightedDomain N b s',
      ‖mixedD t x u z‖ ≤ C * (2:ℝ)^(n*k) * weight N z.1.re ^ (-E+b*k) * M := by
  choose c hc h using fun r : ℕ => weighted_cauchy r E b hb
  let C := ∑ r ∈ Finset.range (m+1), c r * 8^r
  have hpos (r : ℕ) : 0 < c r * (8:ℝ)^r := mul_pos (hc r) (by positivity)
  have hdom (r : ℕ) (hr : r ≤ m) : c r * (8:ℝ)^r ≤ C :=
    Finset.single_le_sum (fun i _ => (hpos i).le) (Finset.mem_range.mpr (by omega))
  refine ⟨C,(hpos 0).trans_le (hdom 0 (Nat.zero_le _)),?_⟩
  intro N n hN s' s hs' hgap hs he u hu M hM hbound t x k hr hk z hz
  have hC : 0 < C := (hpos 0).trans_le (hdom 0 (Nat.zero_le _))
  let r := t+x
  have hd := h r hN hs' hgap hs u hu hM hbound t x rfl z hz
  rw [he, inv_pow, div_inv_eq_mul, mul_pow, ← pow_mul] at hd
  have hW := weight_one_le hN z.1.re
  have hweight : weight N z.1.re ^ (-E+b*r) ≤ weight N z.1.re ^ (-E+b*k) :=
    Real.rpow_le_rpow_of_exponent_le hW (add_le_add_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hr) hb) _)
  refine hd.trans (mul_le_mul_of_nonneg_right ?_ hM)
  rw [← mul_assoc]
  apply mul_le_mul _ hweight (Real.rpow_nonneg (zero_le_one.trans hW) _) (by positivity)
  apply mul_le_mul (hdom r (hr.trans hk)) _ (by positivity) ((hpos 0).le.trans (hdom 0 (by omega)))
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left n hr)

/-- (6.10) for every component and every mixed derivative of the actual rational
operator. The same constant works for every frequency, iterate and order ≤ `m`. -/
theorem RationalOperator.newton_step_bound {q j : ℕ} (R : RationalOperator q j)
    (m : ℕ) (b E P K : ℝ) (hb : 0 ≤ b) (hK : 0 < K) :
    ∃ C > (0:ℝ), ∀ {N n : ℕ}, 1 ≤ N →
    ∀ (f : ℂ × ℂ → Fin 4 → ℂ) (e : ℂ × ℂ → SymEntries ℂ),
    AnalyticOnNhd ℂ f (weightedDomain N b (newtonWidth n)) →
    AnalyticOnNhd ℂ e (weightedDomain N b (newtonWidth n)) →
    NewtonCoefficientBounds R N b (newtonWidth n) P K f →
    ∀ {η : ℝ}, 0 ≤ η → (∀ z ∈ weightedDomain N b (newtonWidth n), ∀ k, weight N z.1.re ^ E * ‖e z k‖ ≤ η) →
    ∀ t x : ℕ, t+x ≤ m → ∀ z ∈ weightedDomain N b (newtonWidth (n+1)), ∀ i,
      ‖mixedD t x (fun u => R.complexRun f e u i) z‖ ≤
        C * (2:ℝ)^(n*(q+(t+x))) * weight N z.1.re ^ (-E+P+b*(q+(t+x:ℕ))) * η := by
  classical
  let E' := E-P-b*q
  obtain ⟨A,hA,ha⟩ := cauchy_dyadic q E b hb
  obtain ⟨B,hB,hb'⟩ := cauchy_dyadic m E' b hb
  let D := ((Fintype.card (Multi q) : ℝ)*3+1)*K*A
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨B*D,mul_pos hB hD,?_⟩
  intro N n hN f e hf he hcoef η hη hbound t x hr z hz i
  obtain ⟨hs₁,hs₂,hs₃,hs₄,hgap₁,hgap₂⟩ := widths n
  have hsub := weightedDomain_mono (b := b) hN hs₃.le
  let M := D * (2:ℝ)^(n*q) * η
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hD.le (by positivity)) hη
  have hm (w : ℂ × ℂ) (hw : w ∈ weightedDomain N b (midWidth n)) :
      weight N w.1.re ^ E' * ‖R.complexRun f e w i‖ ≤ M := by
    let W := weight N w.1.re
    have hW : 0 < W := zero_lt_one.trans_le (weight_one_le hN _)
    let Z := K * W^P * (A * (2:ℝ)^(n*q) * W^(-E+b*q) * η)
    have hZ : 0 ≤ Z := by dsimp [Z]; positivity
    have hterm (a : Multi q) (k : Fin 3) :=
      mul_le_mul (hcoef.bound w (hsub hw) a k i)
        (ha hN (hs₁.trans hs₂.le) hs₃ hs₄ hgap₁ (fun u => e u k)
          (fun u hu => analyticAt_pi_iff.mp (he u hu) k) hη (fun u hu => hbound u hu k)
          _ _ q a.property le_rfl w hw) (norm_nonneg _) (mul_nonneg hK.le (Real.rpow_pos_of_pos hW P).le)
    have hh : ‖R.complexRun f e w i‖ ≤ ((Fintype.card (Multi q):ℝ)*3+1)*Z := by
      unfold RationalOperator.complexRun
      calc
        _ ≤ ∑ a : Multi q, ∑ k : Fin 3, Z := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by rw [norm_mul]; exact hterm a k)
        _ ≤ _ := by simp; nlinarith only [hZ]
    apply (mul_le_mul_of_nonneg_left hh (Real.rpow_pos_of_pos hW E').le).trans_eq
    change W^E' * (((Fintype.card (Multi q):ℝ)*3+1) * (K * W^P * (A * (2:ℝ)^(n*q) * W^(-E+b*q) * η))) = _
    have hp : W^E' * W^P * W^(-E+b*q) = 1 := by
      rw [← Real.rpow_add hW, ← Real.rpow_add hW, show E'+P+(-E+b*q)=0 by dsimp [E']; ring, Real.rpow_zero]
    dsimp only [M,D]
    linear_combination ((Fintype.card (Multi q):ℝ)*3+1)*K*A*(2:ℝ)^(n*q)*η * hp
  have hh := hb' hN hs₁ hs₂ (hs₃.le.trans hs₄) hgap₂ (fun u => R.complexRun f e u i)
    (fun w hw => analyticAt_pi_iff.mp (R.complexRun_analytic (hf w (hsub hw)) (he w (hsub hw)) (hcoef.nonzero w (hsub hw))) i)
    hM hm t x (t+x) le_rfl hr z hz
  apply hh.trans_eq
  dsimp only [M,E']
  push_cast
  rw [show -(E-P-b*q)+b*((t:ℝ)+x) = -E+P+b*(q+((t:ℝ)+x)) by ring, Nat.mul_add n q (t+x), pow_add]
  ring

theorem complexMetricEntries_slot (f : ℂ × ℂ → Fin 4 → ℂ) (z : ℂ × ℂ) (i k : Fin 2) :
    complexMetricEntries f z (metricSlot i k) = complexMetricEntry f z i k := by
  fin_cases i <;> fin_cases k <;> simp [metricSlot, complexMetricEntries, complexMetricEntry, mul_comm]

private theorem width_continuous {N : ℕ} (hN : 1 ≤ N) (b s : ℝ) :
    Continuous (fun t => s * weight N t ^ (-b)) := by
  have h : Continuous (weight N) := by unfold weight; fun_prop
  exact continuous_const.mul (h.rpow_const fun t => Or.inl (zero_lt_one.trans_le (weight_one_le hN t)).ne')

private theorem domain_eq_tube (N : ℕ) (b s : ℝ) :
    weightedDomain N b s = {z : ℂ × ℂ | |z.1.im| < s*weight N z.1.re ^ (-b) ∧
      |z.2.im| < s*weight N z.1.re ^ (-b)} := by ext z; change max |z.1.im| |z.2.im| < _ ↔ _; exact max_lt_iff

theorem newtonWidth_pos (n : ℕ) : 0 < newtonWidth n := by unfold newtonWidth; positivity

private theorem partialD_apply {f : ℂ × ℂ → Fin 4 → ℂ} {z : ℂ × ℂ}
    (hf : AnalyticAt ℂ f z) (i : Fin 2) (a : Fin 4) :
    partialD i f z a = partialD i (fun u => f u a) z := by
  unfold partialD
  rw [fderiv_pi (fun k => (analyticAt_pi_iff.mp hf k).differentiableAt)]
  rfl

/-- (6.11) for the metric defect of the actual next iterate, with a finite
pointwise majorant for the previous weighted norm. It applies in particular
with that norm as majorant. -/
theorem RationalOperator.newton_quadratic_bound {q j : ℕ} (R : RationalOperator q j)
    (hR : R.RightInverse) (b E P K : ℝ) (hb : 0 ≤ b) (hK : 0 < K)
    (hE : 2*(P+b*(q+1)) ≤ E) :
    ∃ C > (0:ℝ), ∀ {N n : ℕ}, 1 ≤ N →
    ∀ (G : ℂ × ℂ → SymEntries ℂ) (f : ℂ × ℂ → Fin 4 → ℂ),
    let e := G-complexMetricEntries f
    AnalyticOnNhd ℂ f (weightedDomain N b (newtonWidth n)) →
    AnalyticOnNhd ℂ e (weightedDomain N b (newtonWidth n)) →
    NewtonCoefficientBounds R N b (newtonWidth n) P K f →
    ∀ (F : Surface) (H : Tensor), ContDiff ℝ ∞ F → ContDiff ℝ ∞ H →
    (∀ p i, (F p i : ℂ) = f (realPlaneInclusion p) i) →
    (∀ p k, (H p k : ℂ) = e (realPlaneInclusion p) k) →
    ∀ {η : ℝ}, 0 ≤ η → (∀ z ∈ weightedDomain N b (newtonWidth n), ∀ k, weight N z.1.re ^ E * ‖e z k‖ ≤ η) →
    ∀ z ∈ weightedDomain N b (newtonWidth (n+1)), ∀ k,
      weight N z.1.re ^ E * ‖(G-complexMetricEntries (f+R.complexRun f e)) z k‖ ≤
        C * ((2:ℝ)^(2*(q+1)))^n * η^2 := by
  obtain ⟨A,hA,step⟩ := R.newton_step_bound 1 b E P K hb hK
  refine ⟨4*A^2, by positivity, ?_⟩
  intro N n hN G f e hf he hcoef F H hF hH ef ee η hη hbound z hz k
  obtain ⟨hs₁,hs₂,hs₃,_,_,_⟩ := widths n
  have hsub := weightedDomain_mono (b := b) hN (hs₂.trans hs₃).le
  have hz' := hsub hz
  let W := weight N z.1.re
  have hW1 := weight_one_le hN z.1.re
  have hW : 0 < W := zero_lt_one.trans_le hW1
  let v := R.complexRun f e
  have hv : AnalyticAt ℂ v z := R.complexRun_analytic (hf z hz') (he z hz') (hcoef.nonzero z hz')
  let T := A*(2:ℝ)^(n*(q+1))*W^(-E+P+b*(q+1))*η
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hd (i : Fin 2) (a : Fin 4) : ‖partialD i v z a‖ ≤ T := by
    rw [partialD_apply hv]
    fin_cases i
    · simpa [v, mixedD, T, W] using step hN f e hf he hcoef hη hbound 1 0 (by decide) z hz a
    · simpa [v, mixedD, T, W] using step hN f e hf he hcoef hη hbound 0 1 (by decide) z hz a
  have hpair (i k : Fin 2) : ‖complexMetricEntry v z i k‖ ≤ 4*T^2 := by
    unfold complexMetricEntry
    calc
      _ ≤ ∑ _a : Fin 4, T*T := (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => by
        rw [norm_mul]; exact mul_le_mul (hd i a) (hd k a) (norm_nonneg _) hT)
      _ = _ := by simp; ring
  have hinv (i l : Fin 2) : complexVariationEntry f v z i l = e z (metricSlot i l) := by
    let s := newtonWidth n
    let w (t : ℝ) := s*weight N t ^ (-b)
    have D := domain_eq_tube N b s
    exact R.rightInverse_on_tube hR w (width_continuous hN b s)
      (fun t => mul_pos (newtonWidth_pos n) (Real.rpow_pos_of_pos (zero_lt_one.trans_le (weight_one_le hN t)) _))
      hF hH (D ▸ hf) (D ▸ he) ef ee (fun u hu => hcoef.nonzero u (max_lt_iff.mpr hu)) z (max_lt_iff.mp hz') i l
  have hslot (i l : Fin 2) :
      (G-complexMetricEntries (f+v)) z (metricSlot i l) = -complexMetricEntry v z i l := by
    change G z (metricSlot i l) - complexMetricEntries _ z _ = _
    rw [complexMetricEntries_slot]
    apply newton_complex_metric_residual _ f v z i l (hf z hz').differentiableAt hv.differentiableAt
    rw [hinv]
    change G z (metricSlot i l) - complexMetricEntries _ z _ = _
    rw [complexMetricEntries_slot]
  obtain ⟨i,l,hkl⟩ : ∃ i l : Fin 2, k = metricSlot i l := by
    fin_cases k
    · exact ⟨0,0,rfl⟩
    · exact ⟨0,1,rfl⟩
    · exact ⟨1,1,rfl⟩
  change W^E * ‖(G-complexMetricEntries (f+v)) z k‖ ≤ _
  rw [hkl, hslot, norm_neg]
  apply (mul_le_mul_of_nonneg_left (hpair i l) (Real.rpow_pos_of_pos hW E).le).trans
  have hp : W^E * (W ^ (-E+P+b*(q+1)))^2 ≤ 1 := by
    rw [← Real.rpow_natCast (x := W^_) 2, ← Real.rpow_mul hW.le, ← Real.rpow_add hW]
    apply Real.rpow_le_one_of_one_le_of_nonpos hW1
    push_cast
    linarith
  have hpowers : ((2:ℝ)^(n*(q+1)))^2 = ((2:ℝ)^(2*(q+1)))^n := by
    rw [← pow_mul, ← pow_mul, show n*(q+1)*2=2*(q+1)*n by ring]
  calc W^E * (4*T^2) = (4*A^2 * ((2:ℝ)^(2*(q+1)))^n * η^2) * (W^E*(W^(-E+P+b*(q+1)))^2) := by
         dsimp only [T]; rw [← hpowers]; ring
       _ ≤ _ := mul_le_of_le_one_right (by positivity) hp

/-- The set whose supremum is the weighted norm of a complex metric defect. -/
def newtonDefectValues (N : ℕ) (b s E : ℝ) (e : ℂ × ℂ → SymEntries ℂ) : Set ℝ :=
  {v | ∃ z ∈ weightedDomain N b s, ∃ k, v = weight N z.1.re ^ E * ‖e z k‖}

theorem realPlaneInclusion_mem_weightedDomain {N : ℕ} (hN : 1 ≤ N) (b : ℝ) {s : ℝ}
    (hs : 0 < s) (p : Plane) : realPlaneInclusion p ∈ weightedDomain N b s := by
  change max |(p.1 : ℂ).im| |(p.2 : ℂ).im| < s * weight N (p.1 : ℂ).re ^ (-b)
  simpa using mul_pos hs (Real.rpow_pos_of_pos (zero_lt_one.trans_le (weight_one_le hN p.1)) (-b))

/-- The supremum formulation of (6.11). In particular the next weighted defect
norm is finite whenever the previous one is finite. -/
theorem RationalOperator.newton_quadratic_sup {q j : ℕ} (R : RationalOperator q j)
    (hR : R.RightInverse) (b E P K : ℝ) (hb : 0 ≤ b) (hK : 0 < K)
    (hE : 2*(P+b*(q+1)) ≤ E) :
    ∃ C > (0:ℝ), ∀ {N n : ℕ}, 1 ≤ N →
    ∀ (G : ℂ × ℂ → SymEntries ℂ) (f : ℂ × ℂ → Fin 4 → ℂ),
    let e := G-complexMetricEntries f
    let prev := newtonDefectValues N b (newtonWidth n) E e
    let next := newtonDefectValues N b (newtonWidth (n+1)) E (G-complexMetricEntries (f+R.complexRun f e))
    AnalyticOnNhd ℂ f (weightedDomain N b (newtonWidth n)) →
    AnalyticOnNhd ℂ e (weightedDomain N b (newtonWidth n)) →
    NewtonCoefficientBounds R N b (newtonWidth n) P K f →
    ∀ (F : Surface) (H : Tensor), ContDiff ℝ ∞ F → ContDiff ℝ ∞ H →
    (∀ p i, (F p i : ℂ) = f (realPlaneInclusion p) i) →
    (∀ p k, (H p k : ℂ) = e (realPlaneInclusion p) k) →
    BddAbove prev → BddAbove next ∧ sSup next ≤ C * ((2:ℝ)^(2*(q+1)))^n * (sSup prev)^2 := by
  obtain ⟨C,hC,h⟩ := R.newton_quadratic_bound hR b E P K hb hK hE
  refine ⟨C,hC,?_⟩
  intro N n hN G f e prev next hf he hcoef F H hF hH ef ee hprev
  have hmem (n : ℕ) := realPlaneInclusion_mem_weightedDomain hN b (newtonWidth_pos n) (0 : Plane)
  have hold (z : ℂ × ℂ) (hz : z ∈ weightedDomain N b (newtonWidth n)) (k : Fin 3) :
      weight N z.1.re ^ E * ‖e z k‖ ≤ sSup prev := le_csSup hprev ⟨z,hz,k,rfl⟩
  have hη : 0 ≤ sSup prev :=
    (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (weight_one_le hN _)) _) (norm_nonneg _)).trans
      (hold _ (hmem n) 0)
  have hnew := h hN G f hf he hcoef F H hF hH ef ee hη hold
  have hupper : C * ((2:ℝ)^(2*(q+1)))^n * (sSup prev)^2 ∈ upperBounds next := by
    rintro _ ⟨z,hz,k,rfl⟩
    exact hnew z hz k
  exact ⟨⟨_, hupper⟩,csSup_le ⟨_,_,hmem (n+1),0,rfl⟩ hupper⟩

end HyperbolicPlane
