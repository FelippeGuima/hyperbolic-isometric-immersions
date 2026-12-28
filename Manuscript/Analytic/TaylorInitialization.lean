import Manuscript.Analytic.TaylorJets
import Manuscript.Analytic.TaylorDefect
import HyperbolicPlane.GaussianInitialization

/-! §6. Initialization by the real defect jets through order m − 1.
Only the real first-jet norm comparison is reused from GaussianInitialization. -/

noncomputable section
open Metric Set Complex
open scoped ContDiff
namespace HyperbolicPlane
open Gaussian
open private weightedDomain_mem_disk from HyperbolicPlane.InitialJets
open private real_initial_bound from HyperbolicPlane.GaussianInitialization
open private weight_one_le cauchyOrderFactor_pos from HyperbolicPlane.WeightedCauchy

/-- The Taylor degree depends only on the exponents and orders, before the
truncation and before any of the constants depending on it. -/
theorem taylor_degree (b j : ℕ) (hb : 2 ≤ b) (E c₀ T : ℝ) :
    ∃ m : ℕ, j+1 < m ∧ 2*(1+c₀)-(m:ℝ)*(b-1) ≤ -(E+1) ∧
      ((m+1:ℕ):ℝ)+c₀-(b:ℝ)*(m+1)+(b:ℝ)*j ≤ -T := by
  obtain ⟨u,hu⟩ := exists_nat_gt (max (2*(1+c₀)+E+1) (c₀+(b:ℝ)*j+T))
  let m := max (j+2) u
  have hu' : (u:ℝ) ≤ m := by exact_mod_cast le_max_right (j+2) u
  have h1 := (le_max_left _ _).trans_lt hu
  have h2 := (le_max_right _ _).trans_lt hu
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hmul := mul_nonneg (sub_nonneg.mpr hb') (Nat.cast_nonneg (α := ℝ) m)
  refine ⟨m,by dsimp [m]; omega,by linarith,?_⟩
  push_cast
  linarith

/-- The Taylor proof of (6.7)–(6.8), using the same smoothing kernel and
surface for both estimates and the real C¹ error. -/
theorem taylor_initialization : CorrectionInitialization := by
  intro g F L₀ ρ hρ G hG hGr smooth c₀ hc₀ Cg hCg stock real j b hj d E a hd hE _ hb
  let T := max (d+1) (a+1)
  have hdT : d+1 ≤ T := le_max_left ..
  have haT : a ≤ T := (le_add_of_nonneg_right zero_le_one).trans (le_max_right ..)
  have hb₂ : 2 ≤ b := by exact_mod_cast (show (2:ℝ) ≤ b by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hb₁ : 1 ≤ b := by omega
  obtain ⟨m,hjm,hdecay,hdeg⟩ := taylor_degree b j hb₂ E c₀ T
  have hm : 1 ≤ m := by omega
  obtain ⟨H,nH,hnH,prep⟩ := gaussian_taylor_jets j b m hj (by omega) c₀ d T hc₀ hd hdT hb hdeg
  obtain ⟨L,hL,Cr,hCr,nr,_,err⟩ := real (m-1) (E+1) (by positivity)
  obtain ⟨CF,hCF,nF,_,hFg⟩ := stock L hL
  obtain ⟨C,hC,jets⟩ := prep CF hCF
  obtain ⟨Cp,hCp,first⟩ := taylor_first_bound m hm CF hCF c₀
  obtain ⟨nρ,_,radii⟩ := frequency_disk_radius b hb₁ hρ
  let K := taylorDefectConstant m c₀ (Cg m) Cp C
  have hK : 0 ≤ K := by
    have := hCg m
    have := cauchyOrderFactor_pos m
    dsimp [K,taylorDefectConstant]
    positivity
  let B := K+Fintype.card (Multi (m-1))*Cr
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let S := B+6*C
  have hS : 0 < S := by dsimp [S]; positivity
  refine ⟨L,hL,fun κ hκ => ?_⟩
  obtain ⟨M,hM⟩ := exists_nat_gt (2*C/κ)
  let n := max (max (max nH nr) (max nF nρ)) M
  have nHn : nH ≤ n := (le_max_left ..).trans ((le_max_left ..).trans (le_max_left ..))
  have nrn : nr ≤ n := (le_max_right ..).trans ((le_max_left ..).trans (le_max_left ..))
  have nFn : nF ≤ n := (le_max_left ..).trans ((le_max_right ..).trans (le_max_left ..))
  have nρn : nρ ≤ n := (le_max_right ..).trans ((le_max_right ..).trans (le_max_left ..))
  refine ⟨S,hS,n,hnH.trans nHn,fun N hN => ?_⟩
  have hN₂ := hnH.trans (nHn.trans hN)
  have hN₁ : 1 ≤ N := by omega
  have hNr : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  let Fr := F L N
  let f := smoothed N b H Fr
  let fR := smoothedReal N b H Fr
  have hFr := smooth L N hN₂
  obtain ⟨gjet,realjet⟩ := hFg N (nFn.trans hN)
  obtain ⟨an,move,rem,center⟩ := jets N (nHn.trans hN) Fr hFr realjet
  have hrad (p : Plane) : 2/weight N p.1^b < ρ :=
    (div_le_div_of_nonneg_right (by norm_num) (zero_le_one.trans (radii N (nρn.trans hN) p).1)).trans_lt
      (radii N (nρn.trans hN) p).2
  have hcenter (p : Plane) : AnalyticAt ℂ f (realPlaneInclusion p) :=
    an p _ (mem_closedBall_self (by have := (radii N (nρn.trans hN) p).1; positivity))
  have hrBound := real_initial_bound hN₁ hFr hcenter (smoothed_trace N b H Fr) hC.le haT
    (fun p t x h i => center p t x (h.trans hj) i)
  have metric (z : ℂ × ℂ) (hz : z ∈ weightedDomain N b 1) (k : Fin 3) :
      ‖G z k-complexMetricEntries f z k‖ ≤ B*weight N z.1.re^(-(E+1)) := by
    let p : Plane := (z.1.re,z.2.re)
    let W := weight N p.1
    have hw : 1 ≤ W := weight_one_le hN₁ _
    have hz' : z ∈ closedBall (realPlaneInclusion p) (2/W^b) := weightedDomain_mem_disk hN₁ hz
    have hfirst := first W hw Fr hFr p (fun t x ht => realjet t x ht p)
    have htail := taylor_initial_error (f := f) hN₂ hm hb₂ p hρ (hCg m).le hCp.le hC.le hc₀
      (hrad p) hG hGr (fun t x ht w h k => by simpa only [ht] using gjet t x w h k)
      hFr hfirst z hz' (rem p z hz') k
    let c := taylorCoefficients (m-1) (fun u => g u k - metricEntries Fr u k) p
    have herr (v : Multi (m-1)) : ‖c v‖ ≤ Cr * W^(-(E+1)) := by
      rw [Real.norm_eq_abs]
      exact err N (nrn.trans hN) _ _ v.property p k
    have hsmall := taylorPoly_complex_small _ p c herr z
      ((mem_closedBall.mp hz').trans ((taylor_radius_le (weight_two_le hN₂ _) hb₂).trans
        (div_le_self zero_le_one hw)))
    apply (norm_le_norm_sub_add _ (atComplexPoint (taylorPoly (m-1) p c) z)).trans
    rw [show B = K+Fintype.card (Multi (m-1))*Cr from rfl,add_mul,mul_assoc]
    exact add_le_add (htail.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hw hdecay) hK)) hsmall
  have weight_ge (p : Plane) : (N:ℝ) ≤ weight N p.1 := le_mul_of_one_le_right hNr.le
    (one_le_pow₀ (by linarith [Real.cosh_pos p.1] : 1 ≤ 2+Real.cosh p.1))
  refine ⟨f,fR,?_,fun z hz => an _ z (weightedDomain_mem_disk hN₁ hz),hrBound.1,smoothed_trace N b H Fr,?_,?_,?_⟩
  · exact fun z hz => hG z (strip_of_disk (hrad (z.1.re,z.2.re)) (weightedDomain_mem_disk hN₁ hz))
  · intro z hz k
    let W := weight N z.1.re
    have hw := weight_one_le hN₁ z.1.re
    have hWp : 0 < W := zero_lt_one.trans_le hw
    have he := metric z hz k
    change ‖G z k-complexMetricEntries f z k‖ ≤ B*W^(-(E+1)) at he
    apply (mul_le_mul_of_nonneg_left he (Real.rpow_pos_of_pos hWp E).le).trans
    calc
      W^E * (B*W^(-(E+1))) = B/W := by
        rw [mul_left_comm,← Real.rpow_add hWp, show E + -(E+1) = -1 by ring,Real.rpow_neg_one,div_eq_mul_inv]
      _ ≤ S/N := div_le_div₀ hS.le (by dsimp [S]; linarith) hNr (weight_ge (z.1.re,z.2.re))
  · intro z hz v
    let p : Plane := (z.1.re,z.2.re)
    let W := weight N p.1
    have hWp : 0 < W := zero_lt_one.trans_le (weight_one_le hN₁ _)
    have h := move p z (weightedDomain_mem_disk hN₁ hz) _ _ v.1.property v.1.val.property v.2
    apply h.trans
    have hMN : M ≤ N := (le_max_right ..).trans hN
    have hn : (M:ℝ) ≤ W := (by exact_mod_cast hMN : (M:ℝ) ≤ N).trans (weight_ge p)
    have hcW : C/W ≤ κ/2 := (div_le_iff₀ hWp).mpr (by nlinarith [(div_lt_iff₀ hκ).mp hM,mul_le_mul_of_nonneg_right hn hκ.le])
    change C*W^(-d-1) ≤ κ/2*W^(-d)
    rw [Real.rpow_sub hWp,Real.rpow_one]
    calc C*(W^(-d)/W) = (C/W)*W^(-d) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hcW (Real.rpow_pos_of_pos hWp _).le
  · intro p
    exact (hrBound.2 p).trans (mul_le_mul_of_nonneg_right (by dsimp [S]; linarith) (Real.rpow_pos_of_pos (zero_lt_one.trans_le (weight_one_le hN₁ p.1)) _).le)

/-- Proposition 6.1 via the Taylor proof of the initial estimate. -/
theorem taylor_correction : CorrectionStatement :=
  correction_of_initialization taylor_initialization

end HyperbolicPlane
