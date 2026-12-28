import Manuscript.Analytic.TaylorMetric
import Manuscript.Analytic.TaylorRemainder
import HyperbolicPlane.InitialMetricEstimate

/-! §6. Scale estimates for the Taylor metric and the holomorphic target. -/

noncomputable section
open Metric Set Complex
open scoped ContDiff
namespace HyperbolicPlane.Gaussian
open JetRealization
open private powerJet_norm exponent_scale from HyperbolicPlane.TaylorJetBounds
open private metricSlot_surj product_jet_difference from HyperbolicPlane.InitialMetricEstimate
open private partialD_apply from HyperbolicPlane.NewtonStep
open private complexMetricEntries_analytic from HyperbolicPlane.NewtonInduction
open private cauchyOrderFactor_pos weight_one_le from HyperbolicPlane.WeightedCauchy
open private disk_weight from HyperbolicPlane.InitialMetric

/-- One monomial of degree j of the differentiated Taylor polynomial is
bounded by a constant times W^β (W^(1-b))^j. Here r+s is its original degree. -/
theorem taylor_monomial_bound {W c₀ C : ℝ} (hW : 0 < W)
    (b r s t x j : ℕ) (ht : t ≤ r) (hx : x ≤ s) (h1 : t+x = 1)
    (hj : r+s = 1+j) {c : ℝ} (hc : ‖c‖ ≤ C * W^((r+s:ℕ)+c₀))
    (v : ℂ × ℂ) (hv : ‖v‖ ≤ 2/W^b) :
    ‖(powerJet r t v.1 * powerJet s x v.2) • (c:ℂ)‖ ≤
      C*2^j * W^(1+c₀) * (W^(1-(b:ℝ)))^j := by
  have h₁ := (powerJet_norm (z := v.1) ht).trans
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le v).trans hv) _)
  have h₂ := (powerJet_norm (z := v.2) hx).trans
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le v).trans hv) _)
  have hh := mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)
  rw [← pow_add,show r-t+(s-x) = j by omega] at hh
  rw [norm_smul,norm_mul,Complex.norm_real]
  apply (mul_le_mul hh hc (norm_nonneg _) (by positivity)).trans_eq
  rw [div_eq_mul_inv,mul_pow,
    show 2^j*(W^b)⁻¹^j * (C*W^((r+s:ℕ)+c₀)) =
      C*2^j*((W^b)⁻¹^j*W^((r+s:ℕ)+c₀)) by ring, exponent_scale _ hW,
    ← Real.rpow_mul_natCast hW.le, mul_assoc (C*2^j), ← Real.rpow_add hW,hj]
  push_cast
  ring_nf

/-- Bound all first derivatives on a larger bidisk, of radius 2/W. -/
theorem taylor_first_bound (m : ℕ) (hm : 1 ≤ m) (CF : ℕ → ℝ)
    (hCF : ∀ r, 0 < CF r) (c₀ : ℝ) :
    ∃ C > (0:ℝ), ∀ W : ℝ, 1 ≤ W → ∀ F : Surface, ContDiff ℝ ∞ F → ∀ p : Plane,
      (∀ t x : ℕ, 0 < t+x → ‖mixedD t x F p‖ ≤ CF (t+x)*W^((t+x:ℕ)+c₀)) →
      ∀ z ∈ closedBall (realPlaneInclusion p) (2/W), ∀ k i,
        ‖partialD k (complexTaylorSurface m p F) z i‖ ≤ C*W^(1+c₀) := by
  obtain ⟨V,hV,HV⟩ := taylor_positive_jet_variation m 1 le_rfl CF (fun r => (hCF r).le) c₀
  refine ⟨V+CF 1,add_pos hV (hCF 1),fun W hW F hF p hjet z hz k i => ?_⟩
  let c := taylorCoefficients m (fun u => F u i) p
  have bounds (t x : ℕ) (ht : 0 < t+x) :
      ‖mixedD t x (fun u => F u i) p‖ ≤ CF (t+x)*W^((t+x:ℕ)+c₀) := by
    rw [real_projection_mixed hF]
    exact (PiLp.norm_apply_le _ _).trans (hjet t x ht)
  have h (t x : ℕ) (htx : t+x = 1) :
      ‖mixedD t x (fun w => complexTaylorSurface m p F w i) z‖ ≤ (V+CF 1)*W^(1+c₀) := by
    have hdiff := HV W hW c (fun a hh => bounds _ _ hh) t x (z-realPlaneInclusion p)
      (by simpa only [pow_one] using (mem_closedBall.mp hz : ‖z-realPlaneInclusion p‖ ≤ 2/W))
    have he := taylorPoly_complex_center m p (fun u => F u i) t x (by omega)
    rw [taylorPoly_complex_mixed,sub_self] at he
    change ‖mixedD t x (atComplexPoint (taylorPoly m p c)) z‖ ≤ _
    rw [taylorPoly_complex_mixed,add_mul]
    apply (norm_le_norm_sub_add _ (series (K := ℂ) m (fun a => (c a:ℂ)) t x 0)).trans
    apply add_le_add
    · simpa [htx] using hdiff
    · rw [show series (K := ℂ) m (fun a => (c a:ℂ)) t x 0 = _ from he, Complex.norm_real]
      simpa [htx] using bounds t x (by omega)
  rw [partialD_apply (complexTaylorSurface_analytic m p F z)]
  fin_cases k
  · exact h 1 0 rfl
  · exact h 0 1 rfl

theorem taylor_radius_le {W : ℝ} (hW : 2 ≤ W) {b : ℕ} (hb : 2 ≤ b) : 2/W^b ≤ 1/W := by
  have hW' : 1 ≤ W := by linarith
  have hw : 0 < W := by linarith
  rw [div_le_div_iff₀ (by positivity) hw,one_mul]
  exact (mul_le_mul_of_nonneg_right hW hw.le).trans (by
    simpa only [sq] using pow_le_pow_right₀ hW' hb)

/-- The powers from the m-th derivative and from the radius combine
to give the factor W^(D - m(b-1)). -/
theorem taylor_scale {W : ℝ} (hw : 0 < W) (C D : ℝ) (m b : ℕ) :
    C * W^(D+(m:ℝ)) * (2*(2/W^b))^m =
    (C*4^m) * W^(D-(m:ℝ)*(b-1)) := by
  rw [show 2*(2/W^b) = 4/W^b by ring,div_pow,Real.rpow_add hw,
    show D-(m:ℝ)*(b-1) = (D+m)-b*m by ring,Real.rpow_sub hw,
    Real.rpow_mul hw.le,Real.rpow_add hw,Real.rpow_natCast,Real.rpow_natCast,Real.rpow_natCast]
  ring

/-- All terms of degree ≥ m in the metric of the Taylor surface, on twice the
smoothing radius. Cauchy on radius 1/W bounds its m-th jets before Taylor's estimate. -/
theorem taylor_metric_tail {W β C : ℝ} (hW : 2 ≤ W) (hC : 0 ≤ C)
    {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) (p : Plane) (F : Surface)
    (hfirst : ∀ z ∈ closedBall (realPlaneInclusion p) (2/W), ∀ k i,
      ‖partialD k (complexTaylorSurface m p F) z i‖ ≤ C*W^β)
    (k : Fin 3) (z : ℂ × ℂ) (hz : z ∈ closedBall (realPlaneInclusion p) (2/W^b)) :
    ‖complexMetricEntries (complexTaylorSurface m p F) z k -
      atComplexPoint (taylorPoly (m-1) p (taylorCoefficients (m-1)
        (fun u => metricEntries (taylorSurface m p F) u k) p)) z‖ ≤
      (cauchyOrderFactor m*(4*C^2)*4^m) * W^(2*β-(m:ℝ)*(b-1)) := by
  let P := complexTaylorSurface m p F
  let f := fun w => complexMetricEntries P w k
  have h (w : ℂ × ℂ) : AnalyticAt ℂ f w := analyticAt_pi_iff.mp
    (complexMetricEntries_analytic (complexTaylorSurface_analytic m p F w)) k
  have hw : 0 < W := by linarith
  have hval (w : ℂ × ℂ) (hw' : w ∈ closedBall (realPlaneInclusion p) (2/W)) :
      ‖f w‖ ≤ 4*C^2*W^(2*β) := by
    unfold f
    obtain ⟨a,a',rfl⟩ := metricSlot_surj k
    rw [complexMetricEntries_slot]
    have hmul (i : Fin 4) : ‖partialD a P w i * partialD a' P w i‖ ≤ (C*W^β)^2 := by
      rw [norm_mul,sq]
      exact mul_le_mul (hfirst w hw' _ _) (hfirst w hw' _ _) (norm_nonneg _) (by positivity)
    apply ((norm_sum_le _ _).trans (Finset.sum_le_sum
      (fun i (_ : i ∈ Finset.univ) => hmul i))).trans_eq
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    rw [two_mul,Real.rpow_add hw]
    ring
  have hc := cauchyOrderFactor_pos m
  rw [← taylor_scale hw]
  refine complex_taylor_remainder (f := f) m hm p (by positivity) (by positivity)
    (fun w _ => h w) (fun _ => h _) (fun u => complexTaylor_metric_trace m p F u k) ?_ z hz
  intro t x htx w hw'
  have hsub : closedBall w (1/W) ⊆ closedBall (realPlaneInclusion p) (2/W) := by
    apply closedBall_subset_closedBall'
    have hle := (mem_closedBall.mp hw').trans (taylor_radius_le hW hb)
    rw [show (2:ℝ)/W = 1/W + 1/W by ring]
    exact add_le_add le_rfl hle
  apply (mixedD_closedBall_bound t x (show 0 < 1/W by positivity)
    (fun y _ => h y) (fun y hy => hval y (hsub hy))).trans_eq
  rw [htx,Real.rpow_add hw,Real.rpow_natCast,one_div,inv_pow,div_inv_eq_mul]
  ring

end HyperbolicPlane.Gaussian
