import HyperbolicPlane.SmoothingValue

/-! The differentiated Taylor estimate (6.6) for the actual Gaussian
approximation. All constants and the frequency threshold precede the real
center, the frequency and the choice of input. -/
noncomputable section
open Metric Set MeasureTheory Complex
open scoped ContDiff
namespace HyperbolicPlane.Gaussian

private theorem strip_of_disk {p : Plane} {z : ℂ × ℂ} {R ρ : ℝ}
    (hz : z ∈ closedBall (realPlaneInclusion p) R) (hR : R < ρ) : |z.1.im| < ρ := by
  have hh := (le_max_left _ _).trans (mem_closedBall.mp hz :
    max (dist z.1 (p.1:ℂ)) (dist z.2 (p.2:ℂ)) ≤ R)
  have hi := (Complex.abs_im_le_norm (z.1-(p.1:ℂ))).trans_lt (hh.trans_lt hR)
  simpa using hi

private theorem weight_scale_power (W : ℝ) (hW : 0 < W) (b m r : ℕ) (e : ℝ) :
    W^e * (W^b)⁻¹^m / ((W^b)⁻¹)^r = W^(e-(b:ℝ)*m+(b:ℝ)*r) := by
  conv_rhs => rw [Real.rpow_add hW, Real.rpow_sub hW,Real.rpow_mul hW.le,Real.rpow_mul hW.le]
  simp only [Real.rpow_natCast,inv_pow,div_inv_eq_mul]
  ring

/-- (6.6), for every mixed derivative, with the Cauchy order factor shown.
The scalar version applies to each coordinate of the reference map. -/
theorem smoothing_mixed_estimate (m b : ℕ) (hb : 1 ≤ b) (e : ℝ) :
    ∃ H : Bivariate, H.totalDegree ≤ m ∧ ∃ C > (0:ℝ), ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ N ≥ N₀, ∀ (F : Plane → ℝ), ContDiff ℝ ∞ F →
      (∃ D ≥ (0:ℝ), ∃ k ≥ (0:ℝ), ∀ u, ‖F u‖ ≤ D*Real.exp (k*‖u‖)) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ t x, t+x=m+1 → ∀ u : Plane, ‖mixedD t x F u‖ ≤ M * weight N u.1 ^ e) →
      ∀ p : Plane, let A := weight N p.1 ^ b
      let T := taylorPoly m p (taylorCoefficients m F p)
      AnalyticOnNhd ℂ (gaussianSmoothing N b H F) (closedBall (realPlaneInclusion p) (4/A)) ∧
      ∀ z ∈ closedBall (realPlaneInclusion p) (2/A), ∀ t x : ℕ,
        ‖mixedD t x (fun w => gaussianSmoothing N b H F w - atComplexPoint T w) z‖ ≤
          cauchyOrderFactor (t+x) * C * M *
            weight N p.1 ^ (e-(b:ℝ)*(m+1)+(b:ℝ)*(t+x)) := by
  obtain ⟨H,hH,ρ₁,hρ₁,hrep⟩ := smoothing_reproduces_complex m b
  obtain ⟨ρ₂,hρ₂,hana⟩ := gaussianSmoothing_analytic b H
  obtain ⟨ρ₃,hρ₃,hker⟩ := smoothingKernel_bound b H
  obtain ⟨K,hK,n,HB⟩ := hker 4 (by norm_num)
  obtain ⟨N₀,hN₀,hdisk⟩ := frequency_disk_radius b hb (lt_min (lt_min hρ₁ hρ₂) hρ₃)
  let k := 8*|e|
  let I := ∫ v, tailWeight (n+(m+1)) k v
  let C := K*(1+|I|)*2^(m+1)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨H,hH,C,hC,N₀,hN₀,fun N hN F hf hgrowth M hM HM p => ?_⟩
  let W := weight N p.1
  let A := W^b
  let T := taylorPoly m p (taylorCoefficients m F p)
  have hN' : 1 ≤ N := hN₀.trans hN
  obtain ⟨hA,hr⟩ := hdisk N hN p
  change 1 ≤ A at hA
  have hA' : 0 < A := zero_lt_one.trans_le hA
  have hW : 0 < W := by dsimp [W,weight]; positivity
  have hr₁ : 4/A < ρ₁ := hr.trans_le ((min_le_left ..).trans (min_le_left ..))
  have hr₂ : 4/A < ρ₂ := hr.trans_le ((min_le_left ..).trans (min_le_right ..))
  have hr₃ : 4/A < ρ₃ := hr.trans_le (min_le_right ..)
  let ball := closedBall (realPlaneInclusion p) (4/A)
  have han := hana N hN' F hf.continuous hgrowth
  have hT := hana N hN' (atPoint T) (atPoint_continuous _) (atPoint_exp_growth _)
  have ha : AnalyticOnNhd ℂ (gaussianSmoothing N b H F) ball :=
    fun z hz => han.1 z (strip_of_disk hz hr₂)
  refine ⟨ha,?_⟩
  let B := C*M*W^e*A⁻¹^(m+1)
  have hval (z : ℂ × ℂ) (hz : z ∈ ball) :
      ‖gaussianSmoothing N b H F z - atComplexPoint T z‖ ≤ B := by
    have hdist := max_le_iff.mp (mem_closedBall.mp hz :
      max (dist z.1 (p.1:ℂ)) (dist z.2 (p.2:ℂ)) ≤ 4/A)
    have hscale (x : ℝ) (h : x ≤ 4/A) : A*x ≤ 4 := by
      rw [le_div_iff₀ hA'] at h; linarith
    have hv := smoothing_value_bound (T := T) (m := m+1) hA hK.le
      (show 0 ≤ M*2^(m+1)*W^e by positivity) (show 0 ≤ k by dsimp [k]; positivity)
      (fun u => HB N hN' p u z (hdist.1.trans_lt hr₃) (hscale _ hdist.1) (hscale _ hdist.2))
      (real_taylor_weighted hf m hN' hM HM p) (han.2 z (strip_of_disk hz hr₂))
      (hT.2 z (strip_of_disk hz hr₂))
      (hrep N hN' T (taylorPoly_degree ..) (strip_of_disk hz hr₁))
    apply hv.trans
    change (K*I)*(M*2^(m+1)*W^e)*A⁻¹^(m+1) ≤ B
    have hcomp := mul_le_mul_of_nonneg_right (show I ≤ 1+|I| by linarith [le_abs_self I])
      (show 0 ≤ K*M*2^(m+1)*W^e*A⁻¹^(m+1) by positivity)
    dsimp only [B,C]; linarith only [hcomp]
  intro z hz t x
  have hsub : closedBall z A⁻¹ ⊆ ball := by
    apply closedBall_subset_closedBall'
    have h := mem_closedBall.mp hz
    change dist z (realPlaneInclusion p) ≤ 2/A at h
    dsimp only [A,W] at *
    rw [div_eq_mul_inv] at h ⊢
    linarith [inv_pos.mpr hA']
  have hh := mixedD_closedBall_bound t x (inv_pos.mpr hA')
    (fun w hw => (ha w (hsub hw)).sub (atComplexPoint_analytic T w)) (fun w hw => hval w (hsub hw))
  apply hh.trans_eq
  change cauchyOrderFactor (t+x) * B / A⁻¹^(t+x) = _
  rw [show (t:ℝ)+x = ((t+x:ℕ):ℝ) by simp,show (m:ℝ)+1 = ((m+1:ℕ):ℝ) by simp,
    ← weight_scale_power W hW b (m+1) (t+x) e]
  dsimp only [A,B,W]
  ring

end HyperbolicPlane.Gaussian
