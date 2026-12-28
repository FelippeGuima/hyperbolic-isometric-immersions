import HyperbolicPlane.SmoothingEstimate

/-! Positive complex jets of the translated Taylor polynomial, pp. 12–13. -/
noncomputable section
open Metric Set Complex
open scoped ContDiff
namespace HyperbolicPlane.Gaussian
open JetRealization

private theorem eval_complex_series (m : ℕ) (p : Plane) (c : Multi m → ℝ) (z : ℂ × ℂ) :
    atComplexPoint (taylorPoly m p c) z =
      series m (fun a => (c a : ℂ)) 0 0 (z-realPlaneInclusion p) := by
  simp only [atComplexPoint,taylorPoly,JetStability.ceval,map_sum,map_mul,map_pow,map_sub,
    MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',Complex.ofRealHom_eq_coe,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_natCast, Matrix.cons_val_zero,Matrix.cons_val_one,series,powerJet,Nat.zero_le,
    if_true,Nat.sub_zero,Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  change _ = (((z.1-(p.1:ℂ))^_ / _) * ((z.2-(p.2:ℂ))^_ / _)) * _
  ring

private theorem mixed_shift_complex (f : ℂ × ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z)
    (w : ℂ × ℂ) (t x : ℕ) :
    mixedD t x (fun u => f (u-w)) = fun u => mixedD t x f (u-w) := by
  have hi (g : ℂ × ℂ → ℂ) (hg : ∀ z, AnalyticAt ℂ g z) (i : Fin 2) (n : ℕ) :
      (∀ z, AnalyticAt ℂ ((partialD i)^[n] g) z) ∧
      (partialD i)^[n] (fun u => g (u-w)) = fun u => ((partialD i)^[n] g) (u-w) := by
    induction n with
    | zero => exact ⟨hg,rfl⟩
    | succ n ih =>
      simp only [Function.iterate_succ_apply',ih.2]
      refine ⟨fun z => ((ih.1 z).fderiv.contDiffAt (n := ω) |>.clm_apply contDiffAt_const).analyticAt,?_⟩
      funext u
      have he := ((ih.1 (u-w)).differentiableAt.hasFDerivAt.comp u (hasFDerivAt_sub_const (𝕜 := ℂ) w)).fderiv
      exact congrArg (fun A : (ℂ × ℂ) →L[ℂ] ℂ => A (if i=0 then (1,0) else (0,1))) he
  rw [mixedD, (hi f hf 1 x).2, (hi _ (hi f hf 1 x).1 0 t).2]
  rfl

theorem taylorPoly_complex_mixed (m : ℕ) (p : Plane) (c : Multi m → ℝ) (t x : ℕ) (z : ℂ × ℂ) :
    mixedD t x (atComplexPoint (taylorPoly m p c)) z =
      series m (fun a => (c a : ℂ)) t x (z-realPlaneInclusion p) := by
  have an (w : ℂ × ℂ) : AnalyticAt ℂ (series m (fun a => (c a : ℂ)) 0 0) w := by
    apply Finset.univ.analyticAt_fun_sum
    intro a _
    simp only [powerJet,Nat.zero_le,if_true,Nat.sub_zero,smul_eq_mul]
    simp only [div_eq_mul_inv]
    exact ((((analyticAt_fst.pow _).mul analyticAt_const).mul ((analyticAt_snd.pow _).mul analyticAt_const)).mul analyticAt_const)
  rw [show atComplexPoint (taylorPoly m p c) = _ from funext (eval_complex_series m p c),
      mixed_shift_complex _ an, mixed_series]
  simp

theorem taylorPoly_complex_center (m : ℕ) (p : Plane) (f : Plane → ℝ) (t x : ℕ) (h : t+x ≤ m) :
    mixedD t x (atComplexPoint (taylorPoly m p (taylorCoefficients m f p))) (realPlaneInclusion p) =
      ((mixedD t x f p : ℝ) : ℂ) := by
  rw [taylorPoly_complex_mixed,sub_self]
  let a : Multi m := ⟨(⟨t,by omega⟩,⟨x,by omega⟩),h⟩
  have hh := series_jet (K := ℂ) m (fun v => (taylorCoefficients m f p v:ℂ)) a
  simpa only [mixed_series,Nat.zero_add] using hh

private theorem powerJet_norm {z : ℂ} {n r : ℕ} (h : r ≤ n) : ‖powerJet n r z‖ ≤ ‖z‖^(n-r) := by
  simp only [powerJet,if_pos h,norm_div,norm_pow,Complex.norm_natCast]
  exact div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos _)

private theorem exponent_scale (W : ℝ) (hW : 0 < W) (b d l : ℕ) (c₀ : ℝ) :
    (W^b)⁻¹^d * W^((l:ℝ)+c₀) = W^((l:ℝ)+c₀-(b:ℝ)*d) := by
  rw [Real.rpow_sub hW,Real.rpow_mul hW.le]
  simp only [Real.rpow_natCast,inv_pow,div_eq_mul_inv]
  ring

/-- Moving from the real center to twice the smoothing radius adds only the
nonconstant Taylor terms. The coefficient of degree zero may be arbitrarily
large when a positive derivative is being estimated. -/
theorem taylor_positive_jet_variation (m b : ℕ) (hb : 1 ≤ b) (CF : ℕ → ℝ)
    (hCF : ∀ r, 0 ≤ CF r) (c₀ : ℝ) :
    ∃ C > (0:ℝ), ∀ W : ℝ, 1 ≤ W → ∀ c : Multi m → ℝ,
      (∀ a, 0 < a.1.1.val+a.1.2.val → ‖c a‖ ≤ CF (a.1.1.val+a.1.2.val)*W^((a.1.1.val+a.1.2.val:ℕ)+c₀)) →
      ∀ t x : ℕ, ∀ v : ℂ × ℂ, ‖v‖ ≤ 2/(W^b) →
      ‖series m (fun a => (c a : ℂ)) t x v - series (K := ℂ) m (fun a => (c a : ℂ)) t x 0‖ ≤
        C * W^((t+x:ℕ)+c₀+1-b) := by
  let M := ∑ a : Multi m, CF (a.1.1.val+a.1.2.val) * 2^m
  have hM : 0 ≤ M := Finset.sum_nonneg (fun a _ => mul_nonneg (hCF _) (by positivity))
  refine ⟨M+1,by positivity,fun W hW c hc t x v hv => ?_⟩
  have hW' : 0 < W := zero_lt_one.trans_le hW
  let term := fun (a : Multi m) (v : ℂ × ℂ) => (powerJet a.1.1.val t v.1 * powerJet a.1.2.val x v.2) • (c a : ℂ)
  change ‖(∑ a, term a v) - ∑ a, term a 0‖ ≤ _
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum (g := fun a => (CF (a.1.1.val+a.1.2.val)*2^m)*W^((t+x:ℕ)+c₀+1-b)) (fun a _ => ?_)).trans ?_
  · have hCa := hCF (a.1.1.val+a.1.2.val)
    by_cases ht : t ≤ a.1.1.val
    · by_cases hx : x ≤ a.1.2.val
      · by_cases he : t=a.1.1.val ∧ x=a.1.2.val
        · simp [term,powerJet,he.1,he.2]; positivity
        · let d := (a.1.1.val-t)+(a.1.2.val-x)
          have hd : 1 ≤ d := by dsimp [d]; omega
          have hl : a.1.1.val+a.1.2.val = (t+x)+d := by dsimp [d]; omega
          have h₀ : term a 0 = 0 := by
            simp only [term,Prod.fst_zero,Prod.snd_zero,powerJet_zero]
            by_cases h : t=a.1.1.val
            · simp [h,show x ≠ a.1.2.val from fun h' => he ⟨h,h'⟩]
            · simp [h]
          rw [h₀,sub_zero]
          have hcm := hc a (by omega)
          have hv₁ := (norm_fst_le v).trans hv
          have hv₂ := (norm_snd_le v).trans hv
          have h₁ := (powerJet_norm (z := v.1) ht).trans (pow_le_pow_left₀ (norm_nonneg _) hv₁ _)
          have h₂ := (powerJet_norm (z := v.2) hx).trans (pow_le_pow_left₀ (norm_nonneg _) hv₂ _)
          have hh := mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)
          rw [← pow_add] at hh
          have hd' : d ≤ m := by have := a.property; omega
          have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
          have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
          have he₁ : (a.1.1.val+a.1.2.val:ℝ)+c₀-(b:ℝ)*d ≤ (t+x:ℕ)+c₀+1-b := by
            have heq : (a.1.1.val+a.1.2.val:ℝ) = (t+x:ℕ)+(d:ℝ) := by exact_mod_cast hl
            nlinarith only [heq,mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr hd₁)]
          dsimp only [term]
          rw [norm_smul,norm_mul,Complex.norm_real]
          apply (mul_le_mul hh hcm (norm_nonneg _) (by positivity)).trans
          change (2/W^b)^d * (CF _ * W^(_+c₀)) ≤ _
          rw [div_eq_mul_inv,mul_pow]
          push_cast
          rw [show 2^d*(W^b)⁻¹^d * (CF (a.1.1.val+a.1.2.val) * W^((a.1.1.val+a.1.2.val:ℝ)+c₀)) =
            CF _*2^d*((W^b)⁻¹^d * W^((a.1.1.val+a.1.2.val:ℝ)+c₀)) by ring]
          rw [show (a.1.1.val+a.1.2.val:ℝ) = ((a.1.1.val+a.1.2.val:ℕ):ℝ) by simp,exponent_scale _ hW']
          apply mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) hd') (hCF _))
            (Real.rpow_le_rpow_of_exponent_le hW (by simpa using he₁)) (by positivity) (by positivity)
      · simp [term,powerJet, hx]; positivity
    · simp [term,powerJet,ht]; positivity
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (by dsimp [M]; linarith : M ≤ M+1) (by positivity)

end HyperbolicPlane.Gaussian
