import HyperbolicPlane.Profiles

/-! The holomorphic extension of the sheared target and its derivative bounds in §7. -/

noncomputable section

namespace HyperbolicPlane.Profiles

open Complex Metric

private theorem arctan_analytic_strip {z : ℂ} (hz : |z.im| < 1/2) :
    AnalyticAt ℂ Complex.arctan z := by
  have hz' := abs_lt.mp hz
  have hn : 1 - z * I ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have hq : (1 + z*I) / (1 - z*I) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    by_cases hx : z.re = 0
    · left
      rw [Complex.div_re]
      simp [hx]
      exact div_pos (mul_pos (by linarith) (by linarith)) (Complex.normSq_pos.mpr hn)
    · right
      rw [Complex.div_im, ← sub_div]
      apply div_ne_zero _ (Complex.normSq_pos.mpr hn).ne'
      simp
      intro h
      apply hx
      linarith
  have ha : AnalyticAt ℂ (fun u : ℂ => (1 + u * I) / (1 - u * I)) z :=
    (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).div
      (analyticAt_const.sub (analyticAt_id.mul analyticAt_const)) hn
  exact analyticAt_const.mul (ha.clog hq)

/-- The logarithm in the principal arctangent has bounded real and imaginary parts on the strip. -/
private theorem norm_arctan_strip {z : ℂ} (hz : |z.im| < 1/2) :
    ‖Complex.arctan z‖ ≤ Real.log 5 + Real.pi := by
  let a := 1 + z*I
  let b := 1 - z*I
  have hab : a + b = 2 := by dsimp [a,b]; ring
  have ha : (1:ℝ)/2 ≤ ‖a‖ := by
    apply le_trans _ (Complex.re_le_norm a)
    simp [a]; linarith [(abs_lt.mp hz).2]
  have hb : (1:ℝ)/2 ≤ ‖b‖ := by
    apply le_trans _ (Complex.re_le_norm b)
    simp [b]; linarith [(abs_lt.mp hz).1]
  have ht₁ := norm_sub_le (2:ℂ) b
  have ht₂ := norm_sub_le (2:ℂ) a
  rw [show 2-b = a by linear_combination -hab] at ht₁
  rw [show 2-a = b by linear_combination -hab] at ht₂
  norm_num at ht₁ ht₂
  have hratio1 : (5:ℝ)⁻¹ ≤ ‖a/b‖ := by
    rw [norm_div]; apply (le_div_iff₀ (by linarith)).mpr; linarith
  have hratio2 : ‖a/b‖ ≤ 5 := by
    rw [norm_div]; apply (div_le_iff₀ (by linarith)).mpr; linarith
  have hlog : |Real.log ‖a/b‖| ≤ Real.log 5 := by
    apply abs_le.mpr
    constructor
    · simpa using Real.log_le_log (by norm_num : (0:ℝ) < 5⁻¹) hratio1
    · exact Real.log_le_log (by linarith) hratio2
  have hlogNorm : ‖Complex.log (a/b)‖ ≤ Real.log 5 + Real.pi := by
    have h := norm_add_le (((Complex.log (a/b)).re : ℝ) : ℂ) (((Complex.log (a/b)).im : ℂ) * I)
    rw [Complex.re_add_im] at h
    simpa [Complex.log_re, Complex.log_im] using h.trans (add_le_add (by simpa [Complex.log_re] using hlog)
      (by simpa [Complex.log_im] using (Complex.abs_arg_le_pi (a/b))))
  change ‖-I / 2 * Complex.log (a/b)‖ ≤ _
  rw [norm_mul, norm_div]; norm_num
  linarith [norm_nonneg (Complex.log (a/b))]

private theorem cosh_bounds {z : ℂ} (hz : |z.im| < 1/2) :
    (1:ℝ)/2 ≤ ‖Complex.cosh z‖ ∧ ‖Complex.cosh z‖ ≤ Real.cosh z.re := by
  have hre : (Complex.cosh z).re = Real.cosh z.re * Real.cos z.im := by
    conv_lhs => rw [← Complex.re_add_im z, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    simp [Complex.add_re, Complex.mul_re, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  constructor
  · apply le_trans _ (Complex.re_le_norm _)
    rw [hre]
    have hcos : (1:ℝ)/2 ≤ Real.cos z.im := by
      have hab := abs_lt.mp hz
      nlinarith [Real.one_sub_sq_div_two_le_cos (x := z.im), mul_nonneg (by linarith : 0 ≤ 1/2-z.im) (by linarith : 0 ≤ 1/2+z.im)]
    exact le_trans (by simpa using hcos) (le_mul_of_one_le_left (by linarith) (Real.one_le_cosh _))
  · rw [Complex.cosh, Real.cosh_eq, norm_div]
    norm_num
    have h := norm_add_le (Complex.exp z) (Complex.exp (-z))
    apply div_le_div_of_nonneg_right _ (by norm_num)
    simpa [Complex.norm_exp] using h

private def stripEntry (d : ℝ) (z : ℂ) : SymEntries ℂ :=
  ![1 + ((d : ℂ)*Complex.arctan z / Complex.cosh z)^2, (d : ℂ)*Complex.arctan z, Complex.cosh z^2]

private theorem stripEntry_analytic (d : ℝ) {z : ℂ} (hz : |z.im| < 1/2) (k : Fin 3) :
    AnalyticAt ℂ (fun u => stripEntry d u k) z := by
  have hn : Complex.cosh z ≠ 0 := norm_pos_iff.mp (by linarith [(cosh_bounds hz).1])
  have ha := arctan_analytic_strip hz
  fin_cases k
  · exact analyticAt_const.add (((analyticAt_const.mul ha).div Complex.analyticAt_cosh hn).pow 2)
  · exact analyticAt_const.mul ha
  · exact Complex.analyticAt_cosh.pow 2

private theorem stripEntry_real (s : Seed) (c : ℝ) (p : Plane) (k : Fin 3) :
    stripEntry (c*s.p₀) (p.1 : ℂ) k = (target s c p k : ℂ) := by
  have hn : (Real.cosh p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  fin_cases k <;> simp [stripEntry, target, shearRate, ← Complex.ofReal_arctan, ← Complex.ofReal_cosh] <;>
    field_simp

private def growth (x : ℝ) := (Real.exp |x|)^2

private theorem stripEntry_bound (d : ℝ) : ∃ B > (0:ℝ), ∀ z : ℂ, |z.im| < 1/2 → ∀ k,
    ‖stripEntry d z k‖ ≤ B * growth z.re := by
  let M := ‖d‖ * (Real.log 5 + Real.pi)
  have hM : 0 ≤ M := mul_nonneg (norm_nonneg _) (by positivity)
  let B := 1 + M + (2*M)^2
  have hB : 1 ≤ B := by dsimp [B]; linarith [sq_nonneg (2*M)]
  refine ⟨B, by linarith, ?_⟩
  intro z hz k
  have hG : 1 ≤ growth z.re := one_le_pow₀ (Real.one_le_exp (abs_nonneg _))
  have hprod : ‖(d:ℂ)*Complex.arctan z‖ ≤ M := by
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (norm_arctan_strip hz) (norm_nonneg _)
  have hdiv : ‖(d:ℂ)*Complex.arctan z / Complex.cosh z‖ ≤ 2*M := by
    rw [norm_div]; apply (div_le_iff₀ (by linarith [(cosh_bounds hz).1])).mpr
    exact hprod.trans (by nlinarith [mul_nonneg hM (sub_nonneg.mpr (cosh_bounds hz).1)])
  fin_cases k
  · apply (norm_add_le _ _).trans
    change ‖(1:ℂ)‖ + ‖((d:ℂ)*Complex.arctan z / Complex.cosh z)^2‖ ≤ _
    rw [norm_one, norm_pow]
    exact (by dsimp [B]; nlinarith [pow_le_pow_left₀ (norm_nonneg _) hdiv 2] : _ ≤ B).trans
      (le_mul_of_one_le_right (by linarith) hG)
  · exact hprod.trans ((by dsimp [B]; nlinarith [sq_nonneg (2*M)] : M ≤ B).trans
      (le_mul_of_one_le_right (by linarith) hG))
  · change ‖Complex.cosh z^2‖ ≤ _
    rw [norm_pow]
    have hcosh : Real.cosh z.re ≤ Real.exp |z.re| := by
      rw [Real.cosh_eq]
      linarith [Real.exp_le_exp.mpr (le_abs_self z.re), Real.exp_le_exp.mpr (neg_le_abs z.re)]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((cosh_bounds hz).2.trans hcosh) 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) hB)

private theorem growth_nearby {z w : ℂ} {R : ℝ} (hw : dist w z ≤ R) :
    growth w.re ≤ Real.exp R ^ 2 * growth z.re := by
  have hdiff : |w.re-z.re| ≤ R := (Complex.abs_re_le_norm (w-z)).trans hw
  have h : |w.re| ≤ R + |z.re| := by
    simpa using (abs_add_le (w.re-z.re) z.re).trans (add_le_add_right hdiff _)
  have hex := Real.exp_le_exp.mpr h
  rw [Real.exp_add] at hex
  simpa [growth, mul_pow] using pow_le_pow_left₀ (Real.exp_pos _).le hex 2

/-- Iterated Cauchy estimates: each derivative has the same exponential growth on every
strictly smaller strip. The constant may depend on the order and the two widths. -/
private theorem stripEntry_deriv_bound (d : ℝ) (j : ℕ) (r : ℝ) (hr : r < 1/2) :
    ∃ B > (0:ℝ), ∀ z : ℂ, |z.im| < r → ∀ k,
      ‖iteratedDeriv j (fun u => stripEntry d u k) z‖ ≤ B * growth z.re := by
  induction j generalizing r with
  | zero =>
    obtain ⟨B, hB, hb⟩ := stripEntry_bound d
    exact ⟨B, hB, fun z hz k => by simpa using hb z (hz.trans hr) k⟩
  | succ j ih =>
    let R := (1/2-r)/2
    have hR : 0 < R := by dsimp [R]; linarith
    have hr' : r+R < 1/2 := by dsimp [R]; linarith
    obtain ⟨B, hB, hb⟩ := ih (r+R) hr'
    refine ⟨B * Real.exp R^2 / R, by positivity, ?_⟩
    intro z hz k
    let f := fun u => stripEntry d u k
    have hm {w : ℂ} (hw : dist w z ≤ R) : |w.im| < r+R := by
      have hdiff : |w.im-z.im| ≤ R := (Complex.abs_im_le_norm (w-z)).trans hw
      have ht := (abs_add_le (w.im-z.im) z.im).trans (add_le_add_right hdiff _)
      simp only [sub_add_cancel] at ht
      linarith
    have hd : DifferentiableOn ℂ (iteratedDeriv j f) {w : ℂ | |w.im| < 1/2} := by
      intro w hw
      rw [iteratedDeriv_eq_iterate]
      exact ((stripEntry_analytic d hw k).iterated_deriv j).differentiableAt.differentiableWithinAt
    have hclosed : closedBall z R ⊆ {w : ℂ | |w.im| < 1/2} := fun w hw => (hm hw).trans hr'
    rw [iteratedDeriv_succ]
    apply (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C := B * (Real.exp R ^ 2 * growth z.re)) hR (hd.diffContOnCl_ball hclosed) ?_).trans_eq
    · ring
    · intro w hw
      have hdist := (Metric.mem_sphere.mp hw).le
      exact (hb w (hm hdist) k).trans (mul_le_mul_of_nonneg_left (growth_nearby hdist) hB.le)

/-- Pullback by the first projection preserves scalar derivatives, including mathlib's value
at points outside the region of differentiability. -/
private theorem fderiv_fst_pullback (f : ℂ → ℂ) (p : ℂ × ℂ) :
    fderiv ℂ (fun q : ℂ × ℂ => f q.1) p = deriv f p.1 • ContinuousLinearMap.fst ℂ ℂ ℂ := by
  by_cases hf : DifferentiableAt ℂ f p.1
  · exact (hf.hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst).fderiv
  · have hcomp : ¬DifferentiableAt ℂ (fun q : ℂ × ℂ => f q.1) p := by
      intro h
      apply hf
      have hi : DifferentiableAt ℂ (fun u : ℂ => (u,p.2)) p.1 :=
        differentiableAt_id.prodMk (differentiableAt_const (c := p.2))
      exact DifferentiableAt.comp (f := fun u : ℂ => (u,p.2)) (g := fun q : ℂ × ℂ => f q.1) p.1 h hi
    rw [fderiv_zero_of_not_differentiableAt hcomp, deriv_zero_of_not_differentiableAt hf]
    exact (zero_smul ℂ (ContinuousLinearMap.fst ℂ ℂ ℂ)).symm

private theorem iterated_t_pullback (j : ℕ) (f : ℂ → ℂ) :
    (partialD 0)^[j] (fun q : ℂ × ℂ => f q.1) = fun q => iteratedDeriv j f q.1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, iteratedDeriv_succ]
    funext p
    simp [partialD, fderiv_fst_pullback]

private theorem mixed_x_pullback (j x : ℕ) (f : ℂ → ℂ) :
    mixedD j (x+1) (fun q : ℂ × ℂ => f q.1) = 0 := by
  have hz (a : Fin 2) : partialD a (0 : ℂ × ℂ → ℂ) = 0 := by
    funext p; simp [partialD]
  have hi (a : Fin 2) (n : ℕ) : (partialD a)^[n] (0 : ℂ × ℂ → ℂ) = 0 :=
    Function.iterate_fixed (hz a) n
  have hx : partialD 1 (fun q : ℂ × ℂ => f q.1) = 0 := by
    funext p; simp [partialD, fderiv_fst_pullback]
  simp only [mixedD, Function.iterate_succ_apply, hx, hi]

private theorem growth_le_weight {N : ℕ} (hN : 2 ≤ N) (t : ℝ) :
    growth t ≤ 4 * weight N t := by
  have ha := Real.one_le_cosh t
  have he : Real.exp |t| ≤ 2*Real.cosh t := by
    rw [Real.cosh_eq]; linarith [Real.exp_abs_le t]
  have hc : Real.cosh t ^ 2 ≤ (2+Real.cosh t)^8 := by
    calc
      _ ≤ (2+Real.cosh t)^2 := pow_le_pow_left₀ (Real.cosh_pos _).le (by linarith) 2
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 8)
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hw : (2+Real.cosh t)^8 ≤ weight N t := le_mul_of_one_le_left (by positivity) hn
  unfold growth
  nlinarith [pow_le_pow_left₀ (Real.exp_pos _).le he 2]

/-- The explicit holomorphic target of §7 has uniform polynomial derivative bounds on a fixed
strip, independently of frequency and truncation order. -/
theorem target_uniformStripBounds (s : Seed) (c : ℝ) :
    ∃ (ρ : ℝ) (_ : 0 < ρ) (G : ℂ × ℂ → SymEntries ℂ),
      AnalyticOnNhd ℂ G (complexStrip ρ) ∧
      (∀ (p : Plane) k, G ((p.1 : ℂ), (p.2 : ℂ)) k = (target s c p k : ℂ)) ∧
      ∃ c₀ ≥ (0:ℝ), ∃ C : ℕ → ℝ, (∀ r, 0 < C r) ∧ ∀ N : ℕ, 2 ≤ N → ∀ t x : ℕ,
        ∀ z ∈ complexStrip ρ, ∀ k,
          ‖mixedD t x (fun u => G u k) z‖ ≤ C (t+x) * weight N z.1.re ^ ((t+x : ℕ) + c₀) := by
  let d := c*s.p₀
  let G (z : ℂ × ℂ) := stripEntry d z.1
  have hquarter : (1:ℝ)/4 < 1/2 := by norm_num
  refine ⟨1/4, by norm_num, G, ?_, stripEntry_real s c, 1, by norm_num, ?_⟩
  · intro z hz
    apply analyticAt_pi_iff.mpr
    exact fun k => (stripEntry_analytic d (hz.1.trans hquarter) k).comp analyticAt_fst
  choose B hB hBs using fun j => stripEntry_deriv_bound d j (1/4) hquarter
  refine ⟨fun j => B j * 4, fun j => mul_pos (hB j) (by norm_num), ?_⟩
  intro N hN t x z hz k
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hw : 1 ≤ weight N z.1.re := one_le_mul_of_one_le_of_one_le hn
    (one_le_pow₀ (by linarith [Real.one_le_cosh z.1.re]))
  cases x with
  | zero =>
    simp only [Nat.add_zero]
    change ‖(partialD 0)^[t] (fun q : ℂ × ℂ => stripEntry d q.1 k) z‖ ≤ _
    rw [iterated_t_pullback t (fun u => stripEntry d u k)]
    have hp : weight N z.1.re ≤ weight N z.1.re ^ ((t:ℝ) + 1) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hw (show (1:ℝ) ≤ t+1 by linarith [Nat.cast_nonneg (α := ℝ) t])
    calc
      _ ≤ B t * growth z.1.re := hBs t z.1 hz.1 k
      _ ≤ B t * (4 * weight N z.1.re) := mul_le_mul_of_nonneg_left (growth_le_weight hN _) (hB _).le
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hp (mul_nonneg (hB t).le (by norm_num))
  | succ x =>
    change ‖mixedD t (x+1) (fun q : ℂ × ℂ => stripEntry d q.1 k) z‖ ≤ _
    rw [mixed_x_pullback t x (fun u => stripEntry d u k)]
    simp only [Pi.zero_apply, norm_zero]
    exact mul_nonneg (mul_nonneg (hB _).le (by norm_num)) (Real.rpow_nonneg (by linarith) _)

end HyperbolicPlane.Profiles
