import HyperbolicPlane.CorrectionAssembly
import HyperbolicPlane.InitialJets
import HyperbolicPlane.InitialMetricEstimate

/-! Choosing the truncation and frequency for the start of Proposition 6.1.
The same polynomial kernel and surface witness are used in both (6.7) and (6.8). -/
noncomputable section
open Metric Set Complex
open scoped ContDiff
namespace HyperbolicPlane
open Gaussian
open private weightedDomain_mem_disk from HyperbolicPlane.InitialJets
open private iterate_real_trace_smooth ambient_of_components from HyperbolicPlane.NewtonInduction
open private partial_coordinate_trace from HyperbolicPlane.ComplexOperator
open private partialD_apply from HyperbolicPlane.NewtonStep
open private weight_one_le from HyperbolicPlane.WeightedCauchy

private theorem real_initial_bound {N : ℕ} (hN : 1 ≤ N) {f : ℂ × ℂ → Fin 4 → ℂ} {fR F : Surface}
    (hF : ContDiff ℝ ∞ F) (hf : ∀ p, AnalyticAt ℂ f (realPlaneInclusion p))
    (he : ∀ p i, (fR p i : ℂ) = f (realPlaneInclusion p) i) {C a T : ℝ}
    (hC : 0 ≤ C) (hT : a ≤ T)
    (hb : ∀ (p : Plane) t x, t+x ≤ 1 → ∀ i,
      ‖mixedD t x (fun w => f w i) (realPlaneInclusion p)-(mixedD t x F p i : ℂ)‖ ≤ C*weight N p.1 ^ (-T)) :
    Differentiable ℝ fR ∧ ∀ p : Plane,
      ‖fR p-F p‖ + ‖fderiv ℝ (fR-F) p‖ ≤ (6*C)*weight N p.1 ^ (-a) := by
  have sm := iterate_real_trace_smooth hf he
  refine ⟨sm.differentiable (by simp),fun p => ?_⟩
  let M := C*weight N p.1 ^ (-T)
  have hw := weight_one_le hN p.1
  have hM : 0 ≤ M := mul_nonneg hC (Real.rpow_nonneg (zero_le_one.trans hw) _)
  have hv (i : Fin 4) : ‖(fR p-F p) i‖ ≤ M := by
    have h := hb p 0 0 (by decide) i
    change ‖f (realPlaneInclusion p) i-(F p i:ℂ)‖ ≤ M at h
    simpa only [← he,← Complex.ofReal_sub,Complex.norm_real] using h
  have hd (k : Fin 2) (i : Fin 4) : ‖(partialD k fR p-partialD k F p) i‖ ≤ M := by
    have e := partial_coordinate_trace sm hf he p k i
    rw [partialD_apply (hf p)] at e
    have hh : ‖partialD k (fun z => f z i) (realPlaneInclusion p)-(partialD k F p i:ℂ)‖ ≤ M := by
      fin_cases k
      · exact hb p 1 0 (by decide) i
      · exact hb p 0 1 (by decide) i
    simpa only [← e,← Complex.ofReal_sub,Complex.norm_real] using hh
  have hop := plane_operator_bound (fderiv ℝ (fR-F) p)
  rw [fderiv_sub (sm.differentiable (by simp) p) (hF.differentiable (by simp) p)] at hop ⊢
  change ‖fderiv ℝ fR p-fderiv ℝ F p‖ ≤ ‖partialD 0 fR p-partialD 0 F p‖+‖partialD 1 fR p-partialD 1 F p‖ at hop
  calc
    _ ≤ 6*M := by linarith [ambient_of_components hM hv,ambient_of_components hM (hd 0),ambient_of_components hM (hd 1)]
    _ ≤ _ := by
      dsimp [M]; rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw (neg_le_neg hT)) (by positivity)

theorem gaussian_initialization : CorrectionInitialization := by
  intro g F L₀ ρ hρ G hG hGr smooth c₀ hc₀ Cg hCg stock real j b hj d E a hd hE ha hb
  let β := 1+c₀
  let D := 2*β
  let U := 4*(E+1)+3*D
  let T := max (U+β) (max (d+1) a)
  have hU : 0 < U := by dsimp [U,D,β]; positivity
  have hdT : d+1 ≤ T := (le_max_left ..).trans (le_max_right ..)
  have haT : a ≤ T := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨H,nH,hnH,prep⟩ := gaussian_initial_jets j b hj c₀ d T hc₀ hd hdT hb
  obtain ⟨L,hL,Cr,hCr,nr,hnr,err⟩ := real 0 U hU
  obtain ⟨CF,hCF,nF,hnF,hFg⟩ := stock L hL
  obtain ⟨C,hC,jets⟩ := prep CF hCF
  have hb₁ : 1 ≤ b := by exact_mod_cast (show (1:ℝ) ≤ b by linarith [Nat.cast_nonneg (α := ℝ) j])
  obtain ⟨nρ,hnρ,radii⟩ := frequency_disk_radius b hb₁ hρ
  let B := Cg 0*Real.exp (16*|c₀|)+4*C^2+(Cr+4*C*(2*C+C))*Real.exp (16*|-U|)
  have hB : 0 ≤ B := by dsimp [B]; have := hCg 0; positivity
  let S := B+6*C
  have hS : 0 < S := by dsimp [S]; positivity
  refine ⟨L,hL,fun κ hκ => ?_⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (2*C/κ)
  let n := max (max (max nH nr) (max nF nρ)) m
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
  obtain ⟨an,move,coarse,center⟩ := jets N (nHn.trans hN) Fr hFr realjet
  have hrad (p : Plane) : 2/weight N p.1^b < ρ :=
    (div_le_div_of_nonneg_right (by norm_num) (zero_le_one.trans (radii N (nρn.trans hN) p).1)).trans_lt
      (radii N (nρn.trans hN) p).2
  have hcenter (p : Plane) : AnalyticAt ℂ f (realPlaneInclusion p) :=
    an p _ (mem_closedBall_self (by have := (radii N (nρn.trans hN) p).1; positivity))
  have hrBound := real_initial_bound hN₁ hFr hcenter (smoothed_trace N b H Fr) hC.le haT
    (fun p t x h i => center p t x (h.trans hj) i)
  have metric := initial_metric_defect hN₁ hc₀ (show 0 ≤ E+1 by linarith) hrad hG hGr
    (hCg 0).le hC.le hC.le hCr.le (fun w hw k => by simpa using gjet 0 0 w hw k)
    an coarse (fun p k i => by
      have hh : ‖partialD k (fun z => f z i) (realPlaneInclusion p)-(partialD k Fr p i:ℂ)‖ ≤ C*weight N p.1 ^ (-T) := by
        fin_cases k
        · exact center p 1 0 hj i
        · exact center p 0 1 hj i
      exact hh.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (weight_one_le hN₁ _)
        (neg_le_neg (le_max_left (U+β) (max (d+1) a)))) hC.le))
    (fun p k => err N (nrn.trans hN) 0 0 (by decide) p k)
  have weight_ge (p : Plane) : (N:ℝ) ≤ weight N p.1 := le_mul_of_one_le_right hNr.le
    (one_le_pow₀ (by linarith [Real.cosh_pos p.1] : 1 ≤ 2+Real.cosh p.1))
  refine ⟨f,fR,?_,fun z hz => an _ z (weightedDomain_mem_disk hN₁ hz),hrBound.1,smoothed_trace N b H Fr,?_,?_,?_⟩
  · intro z hz
    apply hG z
    change max |z.1.im| |z.2.im| < 1*weight N z.1.re ^ (-(b:ℝ)) at hz
    have hw := (weight_one_le hN₁ z.1.re)
    rw [one_mul,Real.rpow_neg (zero_le_one.trans hw),Real.rpow_natCast] at hz
    have hr := hrad (z.1.re,z.2.re)
    change 2/weight N z.1.re^b < ρ at hr
    have hh : (weight N z.1.re^b)⁻¹ ≤ 2/weight N z.1.re^b := by
      rw [div_eq_mul_inv]; linarith [inv_pos.mpr (pow_pos (zero_lt_one.trans_le hw) b)]
    exact ⟨((le_max_left ..).trans_lt hz).trans_le hh |>.trans hr, ((le_max_right ..).trans_lt hz).trans_le hh |>.trans hr⟩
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
    have hmN : m ≤ N := (le_max_right ..).trans hN
    have hn : (m:ℝ) ≤ W := (by exact_mod_cast hmN : (m:ℝ) ≤ N).trans (weight_ge p)
    have hcW : C/W ≤ κ/2 := (div_le_iff₀ hWp).mpr (by nlinarith [(div_lt_iff₀ hκ).mp hm,mul_le_mul_of_nonneg_right hn hκ.le])
    change C*W^(-d-1) ≤ κ/2*W^(-d)
    rw [Real.rpow_sub hWp,Real.rpow_one]
    calc C*(W^(-d)/W) = (C/W)*W^(-d) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hcW (Real.rpow_pos_of_pos hWp _).le
  · intro p
    exact (hrBound.2 p).trans (mul_le_mul_of_nonneg_right (by dsimp [S]; linarith) (Real.rpow_pos_of_pos (zero_lt_one.trans_le (weight_one_le hN₁ p.1)) _).le)

end HyperbolicPlane
