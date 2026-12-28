import HyperbolicSpace.Definitions
import Manuscript.Analytic.TaylorBounds

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! §6. Decomposition of the initial error into the Taylor polynomial of the
real defect and the remainder estimated on twice the smoothing radius. -/

noncomputable section
open Metric Set Complex
open scoped ContDiff
namespace HyperbolicPlane.Gaussian
open private metricSlot_surj product_jet_difference from HyperbolicPlane.InitialMetricEstimate
open private partialD_apply from HyperbolicPlane.NewtonStep
open private weight_one_le from HyperbolicPlane.WeightedCauchy
open private disk_weight from HyperbolicPlane.InitialMetric
open private real_trace_analytic from HyperbolicPlane.RealRestriction

theorem weight_two_le {N : ℕ} (hN : 2 ≤ N) (x : ℝ) : 2 ≤ weight N x :=
  (show (2:ℝ) ≤ N by exact_mod_cast hN).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg N)
      (one_le_pow₀ (by linarith [Real.cosh_pos x] : 1 ≤ 2+Real.cosh x)))

theorem strip_of_disk {ρ : ℝ} {p : Plane} {R : ℝ} (hR : R < ρ)
    {w : ℂ × ℂ} (hw : w ∈ closedBall (realPlaneInclusion p) R) : w ∈ complexStrip ρ := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (mem_closedBall.mp hw :
    max (dist w.1 (p.1:ℂ)) (dist w.2 (p.2:ℂ)) ≤ _)
  have h (u : ℂ) (x : ℝ) (hu : dist u (x:ℂ) ≤ R) : |u.im| < ρ := by
    simpa using (Complex.abs_im_le_norm (u-(x:ℂ))).trans_lt (hu.trans_lt hR)
  exact ⟨h _ _ h₁,h _ _ h₂⟩

/-- Taylor remainder of the target, using its m-th derivatives on the strip. -/
theorem taylor_target_tail {N m b : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (p : Plane)
    {ρ C c₀ : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C) (hc : 0 ≤ c₀)
    (hr : 2/weight N p.1^b < ρ)
    {g : Plane → ℝ} {G : ℂ × ℂ → ℂ} (hGa : AnalyticOnNhd ℂ G (complexStrip ρ))
    (hGr : ∀ v, G (realPlaneInclusion v) = (g v : ℂ))
    (hG : ∀ t x : ℕ, t+x = m → ∀ w ∈ complexStrip ρ,
      ‖mixedD t x G w‖ ≤ C * weight N w.1.re ^ ((m:ℝ)+c₀))
    (z : ℂ × ℂ) (hz : z ∈ closedBall (realPlaneInclusion p) (2/weight N p.1^b)) :
    ‖G z - atComplexPoint (taylorPoly (m-1) p (taylorCoefficients (m-1) g p)) z‖ ≤
      (C * Real.exp (16*|(m:ℝ)+c₀|)*4^m) *
        weight N p.1 ^ (2*(1+c₀)-(m:ℝ)*(b-1)) := by
  have hw := weight_one_le hN p.1
  have hw' := zero_lt_one.trans_le hw
  rw [← taylor_scale hw']
  refine complex_taylor_remainder m hm p (by positivity) (by positivity)
    (fun w h => hGa w (strip_of_disk hr h))
    (fun v => hGa _ (show realPlaneInclusion v ∈ complexStrip ρ by
      change |(v.1:ℂ).im| < ρ ∧ |(v.2:ℂ).im| < ρ
      simpa using hρ)) (fun v => (hGr v).symm) ?_ z hz
  intro t x htx w hwz
  apply (hG t x htx w (strip_of_disk hr hwz)).trans
  apply (mul_le_mul_of_nonneg_left (disk_weight hN hwz _) hC).trans
  rw [mul_assoc, mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hw (by linarith)) (Real.exp_pos _).le) hC

/-- A first derivative approximation at scale W^(β-m(b-1)) gives the
quadratic metric bound at scale W^(2β-m(b-1)). -/
theorem smoothed_metric_distance {f P : ℂ × ℂ → Fin 4 → ℂ}
    {W β A B d : ℝ} (hW : 1 ≤ W) (hB : 0 ≤ B) (hd : 0 ≤ d)
    (z : ℂ × ℂ) (k : Fin 3) (hP : ∀ a i, ‖partialD a P z i‖ ≤ A*W^β)
    (hJ : ∀ a i, ‖partialD a f z i - partialD a P z i‖ ≤ B*W^(β-d)) :
    ‖complexMetricEntries f z k - complexMetricEntries P z k‖ ≤
      (4*B*(2*A+B)) * W^(2*β-d) := by
  have hw := zero_lt_one.trans_le hW
  obtain ⟨a,b,rfl⟩ := metricSlot_surj k
  rw [complexMetricEntries_slot,complexMetricEntries_slot,complexMetricEntry,complexMetricEntry,
    ← Finset.sum_sub_distrib]
  have term (i : Fin 4) : ‖partialD a f z i * partialD b f z i - partialD a P z i * partialD b P z i‖ ≤
      B*W^(β-d)*(2*(A*W^β)+B*W^β) := by
    rw [norm_sub_rev]
    have hdif (u : Fin 2) : ‖partialD u P z i - partialD u f z i‖ ≤ B*W^(β-d) := by
      rw [norm_sub_rev]; exact hJ u i
    apply (product_jet_difference (hP a i) (hP b i) (hdif a) (hdif b)).trans
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hW (by linarith)) hB)) (by positivity)
  apply ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => term i))).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  rw [show 2*β-d = (β-d)+β by ring, Real.rpow_add hw]
  ring

private theorem polynomial_sub (m : ℕ) (p : Plane) {g H : Plane → ℝ}
    (hg : ContDiff ℝ ∞ g) (hH : ContDiff ℝ ∞ H) (z : ℂ × ℂ) :
    atComplexPoint (taylorPoly m p (taylorCoefficients m (fun v => g v - H v) p)) z =
      atComplexPoint (taylorPoly m p (taylorCoefficients m g p)) z -
      atComplexPoint (taylorPoly m p (taylorCoefficients m H p)) z := by
  simp only [taylorPoly,taylorCoefficients,real_mixed_sub hg hH,sub_div,
    map_sub,sub_mul,Finset.sum_sub_distrib]
  simp [atComplexPoint,JetStability.ceval]

/-- The initial error equals the Taylor polynomial of the *real* defect
up to O(W^(2β-m(b-1))) on every closed bidisk of twice the smoothing radius. -/
theorem taylor_initial_error {N m b : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) (hb : 2 ≤ b)
    (p : Plane) {ρ Cg Cp Cf c₀ : ℝ} (hρ : 0 < ρ) (hg : 0 ≤ Cg) (hp : 0 ≤ Cp)
    (hf : 0 ≤ Cf) (hc : 0 ≤ c₀) (hr : 2/weight N p.1^b < ρ)
    {g : Tensor} {G : ℂ × ℂ → SymEntries ℂ} (hGa : AnalyticOnNhd ℂ G (complexStrip ρ))
    (hGr : ∀ v k, G (realPlaneInclusion v) k = (g v k : ℂ))
    (hG : ∀ t x : ℕ, t+x = m → ∀ w ∈ complexStrip ρ, ∀ k,
      ‖mixedD t x (fun y => G y k) w‖ ≤ Cg * weight N w.1.re ^ ((m:ℝ)+c₀))
    {F : Surface} (hF : ContDiff ℝ ∞ F) {f : ℂ × ℂ → Fin 4 → ℂ}
    (hP : ∀ w ∈ closedBall (realPlaneInclusion p) (2/weight N p.1), ∀ a i,
      ‖partialD a (complexTaylorSurface m p F) w i‖ ≤ Cp*weight N p.1^(1+c₀))
    (z : ℂ × ℂ) (hz : z ∈ closedBall (realPlaneInclusion p) (2/weight N p.1^b))
    (hJ : ∀ a i, ‖partialD a f z i - partialD a (complexTaylorSurface m p F) z i‖ ≤
      Cf*weight N p.1^(1+c₀-(m:ℝ)*(b-1))) (k : Fin 3) :
    ‖G z k - complexMetricEntries f z k -
      atComplexPoint (taylorPoly (m-1) p (taylorCoefficients (m-1)
        (fun u => g u k - metricEntries F u k) p)) z‖ ≤
      taylorDefectConstant m c₀ Cg Cp Cf * weight N p.1 ^ (2*(1+c₀)-(m:ℝ)*(b-1)) := by
  have hN' : 1 ≤ N := by omega
  have hw := weight_two_le hN p.1
  have hw' := weight_one_le hN' p.1
  have hGa' : AnalyticOnNhd ℂ (fun w => G w k) (complexStrip ρ) :=
    fun w h => analyticAt_pi_iff.mp (hGa w h) k
  have hg' : ContDiff ℝ ∞ (fun u => g u k) :=
    contDiff_iff_contDiffAt.mpr fun u => (real_trace_analytic (fun v => (hGr v k).symm)
      (hGa' _ (show realPlaneInclusion u ∈ complexStrip ρ by
        change |(u.1:ℂ).im| < ρ ∧ |(u.2:ℂ).im| < ρ
        simpa using hρ))).contDiffAt
  have bg := taylor_target_tail hN' hm p hρ hg hc hr hGa' (fun v => hGr v k)
    (fun t x ht w h => hG t x ht w h k) z hz
  have bp := taylor_metric_tail hw hp hb hm p F hP k z hz
  have hsub : closedBall (realPlaneInclusion p) (2/weight N p.1^b) ⊆
      closedBall (realPlaneInclusion p) (2/weight N p.1) :=
    closedBall_subset_closedBall ((taylor_radius_le hw hb).trans
      (div_le_div_of_nonneg_right (by norm_num) (zero_le_one.trans hw')))
  have hd : 0 ≤ (m:ℝ)*(b-1) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ b by omega)))
  have bf := smoothed_metric_distance hw' hf hd z k (hP z (hsub hz)) hJ
  rw [← taylor_metric_eq hF hg' m hm p k,
    polynomial_sub (m-1) p hg' (metricComponent_smooth (taylorSurface_smooth m p F) k)]
  unfold taylorDefectConstant
  rw [add_mul, add_mul]
  apply le_trans _ (add_le_add (add_le_add bg bp) bf)
  have triangle (u v w a b : ℂ) :
      ‖u-v-(a-b)‖ ≤ ‖u-a‖ + ‖w-b‖ + ‖v-w‖ := by
    rw [show u-v-(a-b) = (u-a-(w-b))-(v-w) by ring]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  exact triangle _ _ _ _ _

end HyperbolicPlane.Gaussian
