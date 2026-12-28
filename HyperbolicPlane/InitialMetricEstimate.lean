import HyperbolicPlane.InitialMetric

/-! The initial metric defect, obtained from the disk and real-axis first-jet
bounds for the common Gaussian smoothing kernel in (6.6). -/

noncomputable section
open Metric Set Complex
open scoped ContDiff
namespace HyperbolicPlane
open private weight_one_le from HyperbolicPlane.WeightedCauchy
open private disk_weight from HyperbolicPlane.InitialMetric
open private partialD_apply from HyperbolicPlane.NewtonStep

private theorem metricSlot_surj (k : Fin 3) : ∃ i j : Fin 2, k = metricSlot i j := by
  fin_cases k
  · exact ⟨0,0,rfl⟩
  · exact ⟨0,1,rfl⟩
  · exact ⟨1,1,rfl⟩

private theorem real_metric_slot (F : Surface) (p : Plane) (a b : Fin 2) :
    ((metricEntries F p (metricSlot a b) : ℝ) : ℂ) =
      ∑ i, (partialD a F p i : ℂ) * (partialD b F p i : ℂ) := by
  fin_cases a <;> fin_cases b <;> simp [metricEntries,metricSlot,EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_four] <;> ring

private theorem metric_analytic_at {f : ℂ × ℂ → Fin 4 → ℂ} {z : ℂ × ℂ}
    (hf : AnalyticAt ℂ f z) (a b : Fin 2) : AnalyticAt ℂ (fun w => complexMetricEntry f w a b) z := by
  have h (i : Fin 2) (k : Fin 4) : AnalyticAt ℂ (fun w => partialD i f w k) z := by
    have hh : AnalyticAt ℂ (partialD i f) z :=
      (hf.fderiv.contDiffAt (n := ω) |>.clm_apply contDiffAt_const).analyticAt
    exact analyticAt_pi_iff.mp hh k
  exact Finset.univ.analyticAt_fun_sum (fun i _ => (h a i).mul (h b i))

private theorem product_jet_difference {x y X Y : ℂ} {A B : ℝ}
    (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A) (hX : ‖x-X‖ ≤ B) (hY : ‖y-Y‖ ≤ B) :
    ‖x*y-X*Y‖ ≤ B*(2*A+B) := by
  have hY' : ‖Y‖ ≤ A+B := by
    have hh := norm_add_le (Y-y) y
    rw [sub_add_cancel,norm_sub_rev Y y] at hh
    linarith
  rw [show x*y-X*Y = x*(y-Y)+(x-X)*Y by ring]
  calc
    _ ≤ ‖x*(y-Y)‖ + ‖(x-X)*Y‖ := norm_add_le _ _
    _ ≤ A*B + B*(A+B) := by
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul hx hY (norm_nonneg _) ((norm_nonneg _).trans hx))
        (mul_le_mul hX hY' (norm_nonneg _) ((norm_nonneg _).trans hX))
    _ = _ := by ring

/-- Quantitative form of (6.7). The requested decay exponent is `T` (equal to
`E+1` in the manuscript). The exponents `U` and `U+β` are fixed before
the truncation index L. The constant on the right is independent of the
frequency, the real center and the metric component. -/
theorem initial_metric_defect {N b : ℕ} (hN : 1 ≤ N) {c₀ T ρ : ℝ}
    (hc : 0 ≤ c₀) (hT : 0 ≤ T)
    (hr : ∀ p : Plane, 2/weight N p.1^b < ρ)
    {g : Tensor} {G : ℂ × ℂ → SymEntries ℂ} {F : Surface} {f : ℂ × ℂ → Fin 4 → ℂ}
    (hGa : AnalyticOnNhd ℂ G (complexStrip ρ))
    (hGr : ∀ (p : Plane) k, G (realPlaneInclusion p) k = (g p k : ℂ))
    {Cg Cf Cj Cr : ℝ} (hg0 : 0 ≤ Cg) (hf0 : 0 ≤ Cf) (hj0 : 0 ≤ Cj) (hr0 : 0 ≤ Cr)
    (hG : ∀ w ∈ complexStrip ρ, ∀ k, ‖G w k‖ ≤ Cg * weight N w.1.re ^ c₀) :
    let β := 1+c₀
    let D := 2*β
    let U := 4*T+3*D
    (∀ p : Plane, AnalyticOnNhd ℂ f (closedBall (realPlaneInclusion p) (2/weight N p.1^b))) →
    (∀ (p : Plane) w, w ∈ closedBall (realPlaneInclusion p) (2/weight N p.1^b) →
      ∀ a i, ‖partialD a (fun z => f z i) w‖ ≤ Cf * weight N p.1 ^ β) →
    (∀ (p : Plane) a i, ‖partialD a (fun z => f z i) (realPlaneInclusion p) -
      (partialD a F p i : ℂ)‖ ≤ Cj * weight N p.1 ^ (-(U+β))) →
    (∀ (p : Plane) k, |g p k - metricEntries F p k| ≤ Cr * weight N p.1 ^ (-U)) →
    ∀ z ∈ weightedDomain N b 1, ∀ k,
      ‖G z k - complexMetricEntries f z k‖ ≤
        (Cg*Real.exp (16*|c₀|)+4*Cf^2 +
          (Cr+4*Cj*(2*Cf+Cj))*Real.exp (16*|-U|)) * weight N z.1.re ^ (-T) := by
  intro β D U ha hcoarse hjet he z hz k
  obtain ⟨a,a',rfl⟩ := metricSlot_surj k
  rw [complexMetricEntries_slot]
  let f₀ := fun w => G w (metricSlot a a') - complexMetricEntry f w a a'
  let B := Cg*Real.exp (16*|c₀|)+4*Cf^2
  let K := Cr+4*Cj*(2*Cf+Cj)
  have hD : 0 ≤ D := by dsimp [D,β]; positivity
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have strip (p : Plane) (w : ℂ × ℂ) (hw : w ∈ closedBall (realPlaneInclusion p) (2/weight N p.1^b)) :
      w ∈ complexStrip ρ := by
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp (mem_closedBall.mp hw :
      max (dist w.1 (p.1:ℂ)) (dist w.2 (p.2:ℂ)) ≤ _)
    have h (u : ℂ) (x : ℝ) (hu : dist u (x:ℂ) ≤ 2/weight N p.1^b) : |u.im| < ρ := by
      simpa using (Complex.abs_im_le_norm (u-(x:ℂ))).trans_lt (hu.trans_lt (hr p))
    exact ⟨h _ _ h₁,h _ _ h₂⟩
  apply weighted_axis_propagation (f := f₀) (B := B) (K := K) hN hD hT
    (by dsimp [B]; positivity) (by dsimp [K]; positivity) _ _ _ hz
  · intro p w hw
    exact (analyticAt_pi_iff.mp (hGa w (strip p w hw)) _).sub (metric_analytic_at (ha p w hw) _ _)
  · intro p w hw
    let W := weight N p.1
    have hW : 1 ≤ W := weight_one_le hN _
    have hp : 0 < W := by linarith
    have h₁ := (hG w (strip p w hw) (metricSlot a a')).trans
      (mul_le_mul_of_nonneg_left (disk_weight hN hw c₀) hg0)
    have hwle : W^c₀ ≤ W^D := Real.rpow_le_rpow_of_exponent_le hW (by dsimp [D,β]; linarith)
    have hgg : ‖G w (metricSlot a a')‖ ≤ (Cg*Real.exp (16*|c₀|))*W^D := by
      apply h₁.trans
      exact (show Cg*(W^c₀*Real.exp (16*|c₀|)) = (Cg*Real.exp (16*|c₀|))*W^c₀ by ring).le.trans
        (mul_le_mul_of_nonneg_left hwle (by positivity))
    have hmul (i : Fin 4) : ‖partialD a f w i * partialD a' f w i‖ ≤ (Cf*W^β)^2 := by
      rw [norm_mul,partialD_apply (ha p w hw),partialD_apply (ha p w hw),pow_two]
      exact mul_le_mul (hcoarse p w hw _ _) (hcoarse p w hw _ _) (norm_nonneg _) (by positivity)
    have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hmul i))
    change ‖G w _ - complexMetricEntry f w a a'‖ ≤ _
    apply (norm_sub_le ..).trans ((add_le_add hgg hsum).trans_eq ?_)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    rw [show D=β+β by dsimp [D]; ring,Real.rpow_add hp]
    dsimp [B]; ring
  · intro p
    let W := weight N p.1
    have hW : 1 ≤ W := weight_one_le hN _
    have hp : 0 < W := by linarith
    have hcenter : realPlaneInclusion p ∈ closedBall (realPlaneInclusion p) (2/W^b) :=
      mem_closedBall_self (by positivity)
    let P := realPlaneInclusion p
    let A := Cf*W^β
    let J := Cj*W^(-(U+β))
    have hAA (a : Fin 2) (i : Fin 4) : ‖partialD a f P i‖ ≤ A := by
      rw [partialD_apply (ha p _ hcenter)]
      exact hcoarse p _ hcenter _ _
    have hJJ (a : Fin 2) (i : Fin 4) : ‖partialD a f P i-(partialD a F p i:ℂ)‖ ≤ J := by
      rw [partialD_apply (ha p _ hcenter)]
      exact hjet p _ _
    have hprod (i : Fin 4) := product_jet_difference (hAA a i) (hAA a' i) (hJJ a i) (hJJ a' i)
    have hsum : ‖complexMetricEntry f P a a' - ((metricEntries F p (metricSlot a a') : ℝ):ℂ)‖ ≤
        4*(J*(2*A+J)) := by
      rw [real_metric_slot,complexMetricEntry,← Finset.sum_sub_distrib]
      simpa using (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hprod i))
    have hsmall : J ≤ Cj*W^β := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hW (by linarith)) hj0
    have hmix : J*(2*A+J) ≤ Cj*(2*Cf+Cj)*W^(-U) := by
      calc
        _ ≤ J*((2*Cf+Cj)*W^β) := mul_le_mul_of_nonneg_left (by dsimp [A]; linarith) (by dsimp [J]; positivity)
        _ = Cj*(2*Cf+Cj)*(W^(-(U+β))*W^β) := by dsimp only [J]; ring
        _ = _ := by rw [← Real.rpow_add hp,show -(U+β)+β = -U by ring]
    have hreal : ‖G P (metricSlot a a') - ((metricEntries F p (metricSlot a a') : ℝ) : ℂ)‖ ≤ Cr*W^(-U) := by
      rw [hGr,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact he p _
    change ‖G P _ - complexMetricEntry f P a a'‖ ≤ K*W^(-U)
    apply (norm_sub_le_norm_sub_add_norm_sub _ ((metricEntries F p (metricSlot a a') : ℝ) : ℂ) _).trans
    rw [norm_sub_rev _ (complexMetricEntry f P a a')]
    dsimp only [K]
    linarith only [hreal,hsum,hmix]

end HyperbolicPlane

