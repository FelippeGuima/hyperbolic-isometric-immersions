import Manuscript.Analytic.TaylorMetric

/-! §6. A single Gaussian kernel for a prescribed Taylor degree, including
the first derivative estimate relative to the Taylor surface at each center. -/

noncomputable section
open Metric Set Complex
open scoped ContDiff
namespace HyperbolicPlane.Gaussian
open private weight_one_le from HyperbolicPlane.WeightedCauchy
open private partialD_apply from HyperbolicPlane.NewtonStep
open private complex_mixed_difference from HyperbolicPlane.InitialJets

/-- Version of the initial jet construction with the degree and both scales
explicit. In particular the first derivative remainder retains its full order. -/
theorem gaussian_taylor_jets (j b m : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m)
    (c₀ d T : ℝ) (hc : 0 ≤ c₀) (hd : 0 ≤ d) (hT : d+1 ≤ T)
    (hb : (j:ℝ)+c₀+d+3 < b)
    (hm : ((m+1:ℕ):ℝ)+c₀-(b:ℝ)*(m+1)+(b:ℝ)*j ≤ -T) :
    ∃ H : Bivariate, ∃ n ≥ 2, ∀ CF : ℕ → ℝ, (∀ r, 0 < CF r) → ∃ C > (0:ℝ),
    ∀ N ≥ n, ∀ F : Surface, ContDiff ℝ ∞ F →
      (∀ t x : ℕ, 0 < t+x → ∀ p : Plane, ‖mixedD t x F p‖ ≤ CF (t+x)*weight N p.1 ^ ((t+x:ℕ)+c₀)) →
      let f := smoothed N b H F
      (∀ p : Plane, AnalyticOnNhd ℂ f (closedBall (realPlaneInclusion p) (2 / weight N p.1^b))) ∧
      (∀ (p : Plane) z, z ∈ closedBall (realPlaneInclusion p) (2 / weight N p.1^b) → ∀ t x : ℕ,
        0 < t+x → t+x ≤ j → ∀ i,
        ‖mixedD t x (fun w => f w i) z - (mixedD t x F p i : ℂ)‖ ≤ C * weight N p.1 ^ (-d-1)) ∧
      (∀ (p : Plane) z, z ∈ closedBall (realPlaneInclusion p) (2 / weight N p.1^b) → ∀ k i,
        ‖partialD k f z i - partialD k (complexTaylorSurface m p F) z i‖ ≤
          C * weight N p.1 ^ (1+c₀-(m:ℝ)*(b-1))) ∧
      (∀ (p : Plane) t x, t+x ≤ j → ∀ i, ‖mixedD t x (fun w => f w i) (realPlaneInclusion p) -
        (mixedD t x F p i : ℂ)‖ ≤ C * weight N p.1 ^ (-T)) := by
  have hb' : 2 ≤ b := by exact_mod_cast (show (2:ℝ) ≤ b by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hdeg {t x : ℕ} (h : t+x ≤ j) :
      (((m+1:ℕ):ℝ)+c₀)-(b:ℝ)*(m+1)+(b:ℝ)*(t+x) ≤ -T := by
    have ht : (t:ℝ)+x ≤ j := by exact_mod_cast h
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg b))) hm
  obtain ⟨H,_,K,hK,n,hn,HS⟩ := smoothing_mixed_estimate m b (by omega) (((m+1:ℕ):ℝ)+c₀)
  refine ⟨H,max 2 n,le_max_left ..,fun CF hCF => ?_⟩
  obtain ⟨V,hV,HV⟩ := taylor_positive_jet_variation m b (by omega) CF (fun r => (hCF r).le) c₀
  let Q := fun r => cauchyOrderFactor r*K*CF (m+1)
  let Z := ∑ r ∈ Finset.range (j+1), |Q r|
  have hZ : 0 ≤ Z := Finset.sum_nonneg (fun r _ => abs_nonneg _)
  have hQ (r : ℕ) (hr : r ≤ j) : Q r ≤ Z := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |Q i|) (fun i _ => abs_nonneg (Q i)) (Finset.mem_range.mpr (show r < j+1 by omega)))
  let C := Z+V+CF 1
  have hCF₁ := hCF 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,fun N hN F hf hF => ?_⟩
  let f := smoothed N b H F
  have hN' : 1 ≤ N := hn.trans ((le_max_right ..).trans hN)
  have wpos (p : Plane) : 0 < weight N p.1 := zero_lt_one.trans_le (weight_one_le hN' _)
  have bounds (i : Fin 4) (t x : ℕ) (hh : 0 < t+x) (p : Plane) :
      ‖mixedD t x (fun u => F u i) p‖ ≤ CF (t+x)*weight N p.1 ^ ((t+x:ℕ)+c₀) := by
    rw [real_projection_mixed hf]
    exact (PiLp.norm_apply_le _ _).trans (hF t x hh p)
  have hcoord (i : Fin 4) : ContDiff ℝ ∞ (fun u => F u i) := ((PiLp.proj 2 _ i : Ambient →L[ℝ] ℝ).contDiff.comp hf)
  have growth (i : Fin 4) := exp_growth_of_first_jet (hcoord i) hN' (hCF 1).le
    (e := 1+c₀) (fun t x ht p => by simpa [ht] using bounds i t x (by omega) p)
  let P := fun p i => taylorPoly m p (taylorCoefficients m (fun u => F u i) p)
  have base (p : Plane) (i : Fin 4) := HS N ((le_max_right ..).trans hN) _ (hcoord i)
    (growth i) (CF (m+1)) (hCF _).le (fun t x ht u => by simpa [ht] using bounds i t x (by omega) u) p
  have hA (p : Plane) := one_le_pow₀ (weight_one_le hN' p.1) (n := b)
  have incl (p : Plane) : closedBall (realPlaneInclusion p) (2 / weight N p.1^b) ⊆
      closedBall (realPlaneInclusion p) (4 / weight N p.1^b) :=
    closedBall_subset_closedBall (div_le_div_of_nonneg_right (by norm_num) (zero_le_one.trans (hA p)))
  have hana (p : Plane) : AnalyticOnNhd ℂ f (closedBall (realPlaneInclusion p) (2/weight N p.1^b)) :=
    fun w hw => AnalyticAt.pi (fun i => (base p i).1 w (incl p hw))
  have remainder (p : Plane) (i : Fin 4) {z : ℂ × ℂ} (hz : z ∈ closedBall (realPlaneInclusion p) (2/weight N p.1^b))
      (t x : ℕ) (hr : t+x≤j) :
      ‖mixedD t x (fun w => f w i) z - mixedD t x (atComplexPoint (P p i)) z‖ ≤ Z * weight N p.1 ^ (-T) := by
    rw [← complex_mixed_difference (analyticAt_pi_iff.mp (hana p _ hz) i) (atComplexPoint_analytic _ _) t x]
    exact ((base p i).2 z hz t x).trans (mul_le_mul (hQ _ hr)
      (Real.rpow_le_rpow_of_exponent_le (weight_one_le hN' _) (hdeg hr)) (Real.rpow_pos_of_pos (wpos p) _).le hZ)
  have hcenter (p : Plane) (t x : ℕ) (hr : t+x ≤ j) (i : Fin 4) :
      ‖mixedD t x (fun w => f w i) (realPlaneInclusion p) - (mixedD t x F p i : ℂ)‖ ≤ Z * weight N p.1 ^ (-T) := by
    have hh := remainder p i (mem_closedBall_self (div_nonneg (by norm_num) (pow_nonneg (wpos p).le _))) t x hr
    simpa only [P,taylorPoly_complex_center m p _ t x (hr.trans hjm),real_projection_mixed hf] using hh
  have vary (p : Plane) {z : ℂ × ℂ} (hz : z ∈ closedBall (realPlaneInclusion p) (2/weight N p.1^b))
      (t x : ℕ) (hr : t+x ≤ j) (i : Fin 4) :
      ‖mixedD t x (fun w => f w i) z - (mixedD t x F p i : ℂ)‖ ≤ (Z+V)*weight N p.1 ^ (-d-1) := by
    let v := z-realPlaneInclusion p
    let W := weight N p.1
    let c := taylorCoefficients m (fun u => F u i) p
    have hV' := HV W (weight_one_le hN' _) c (fun a hh => bounds i _ _ hh p) t x v (mem_closedBall.mp hz)
    have hmid : ‖mixedD t x (atComplexPoint (P p i)) z -
        (mixedD t x F p i:ℂ)‖ ≤ V*W^((t+x:ℕ)+c₀+1-b) := by
      have he := taylorPoly_complex_center m p (fun u => F u i) t x (hr.trans hjm)
      rw [real_projection_mixed hf,taylorPoly_complex_mixed,sub_self] at he
      rw [taylorPoly_complex_mixed,← he]
      exact hV'
    have ht : (t:ℝ)+x ≤ j := by exact_mod_cast hr
    have hw := weight_one_le hN' p.1
    have hmid' := hmid.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw
      (show ((t+x:ℕ):ℝ)+c₀+1-b ≤ -d-1 by push_cast; linarith)) hV.le)
    have hr' := (remainder p i hz t x hr).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw
      (show -T ≤ -d-1 by linarith)) hZ)
    have hh := dist_triangle (mixedD t x (fun w => f w i) z) (mixedD t x (atComplexPoint (P p i)) z) (mixedD t x F p i : ℂ)
    simp only [dist_eq_norm] at hh
    rw [add_mul]; linarith
  refine ⟨hana,fun p z hz t x _ hr i => (vary p hz t x hr i).trans ?_,?_,fun p t x hr i => (hcenter p t x hr i).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.rpow_pos_of_pos (wpos p) _).le
  · intro p z hz k i
    have first (t x : ℕ) (ht : t+x = 1) :
        ‖mixedD t x (fun w => f w i) z - mixedD t x (atComplexPoint (P p i)) z‖ ≤
          C * weight N p.1 ^ (1+c₀-(m:ℝ)*(b-1)) := by
      rw [← complex_mixed_difference (analyticAt_pi_iff.mp (hana p _ hz) i) (atComplexPoint_analytic _ _) t x]
      have hq : Q (t+x) ≤ C := (hQ _ (by omega)).trans (by dsimp [C]; linarith)
      apply ((base p i).2 z hz t x).trans
      refine mul_le_mul hq ?_ (Real.rpow_pos_of_pos (wpos p) _).le hC.le
      have ht' : (t:ℝ)+x = 1 := by exact_mod_cast ht
      rw [ht']
      push_cast
      exact le_of_eq (congrArg (fun r : ℝ => weight N p.1 ^ r) (by ring))
    rw [partialD_apply (hana p z hz),partialD_apply (complexTaylorSurface_analytic m p F z)]
    fin_cases k
    · exact first 1 0 rfl
    · exact first 0 1 rfl
  · exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.rpow_pos_of_pos (wpos p) _).le

end HyperbolicPlane.Gaussian
