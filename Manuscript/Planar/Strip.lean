import Manuscript.Planar.Frame
import HyperbolicPlane.Reduction
import HyperbolicPlane.PlaneMotion

/-! Section 7. A bounded holomorphic extension of the radicand on a strip of width one
has bounded derivative on a smaller strip by Cauchy's estimate. The positive
margin on the real line then gives a single branch of the square root.
The final Cauchy and coordinate estimates adapt HyperbolicPlane.Strip. -/

noncomputable section
namespace HyperbolicPlane.Profiles.Planar
open Complex Metric

private def growth (x : ℝ) := (Real.exp |x|)^2

private theorem growth_nearby {z w : ℂ} {R : ℝ} (hw : dist w z ≤ R) :
    growth w.re ≤ Real.exp R ^ 2 * growth z.re := by
  have hdiff : |w.re-z.re| ≤ R := (Complex.abs_re_le_norm (w-z)).trans hw
  have h : |w.re| ≤ R + |z.re| := by
    simpa using (abs_add_le (w.re-z.re) z.re).trans (add_le_add_right hdiff _)
  have hex := Real.exp_le_exp.mpr h
  rw [Real.exp_add] at hex
  simpa [growth, mul_pow] using pow_le_pow_left₀ (Real.exp_pos _).le hex 2

/-- Each derivative has the same exponential growth on every
strictly smaller strip. The constant may depend on the order and the two widths. -/
private theorem stripEntry_deriv_bound (F : ℂ → SymEntries ℂ)
    (ha : ∀ ⦃z : ℂ⦄, |z.im| < 1/200 → ∀ k, AnalyticAt ℂ (fun u => F u k) z)
    (h₀ : ∃ B > (0 : ℝ), ∀ z : ℂ, |z.im| < 1/200 → ∀ k, ‖F z k‖ ≤ B * growth z.re)
    (j : ℕ) (r : ℝ) (hr : r < 1/200) :
    ∃ B > (0:ℝ), ∀ z : ℂ, |z.im| < r → ∀ k,
      ‖iteratedDeriv j (fun u => F u k) z‖ ≤ B * growth z.re := by
  induction j generalizing r with
  | zero =>
    obtain ⟨B, hB, hb⟩ := h₀
    exact ⟨B, hB, fun z hz k => by simpa using hb z (hz.trans hr) k⟩
  | succ j ih =>
    let R := (1/200-r)/2
    have hR : 0 < R := by dsimp [R]; linarith
    have hr' : r+R < 1/200 := by dsimp [R]; linarith
    obtain ⟨B, hB, hb⟩ := ih (r+R) hr'
    refine ⟨B * Real.exp R^2 / R, by positivity, ?_⟩
    intro z hz k
    let f := fun u => F u k
    have hm {w : ℂ} (hw : dist w z ≤ R) : |w.im| < r+R := by
      have hdiff : |w.im-z.im| ≤ R := (Complex.abs_im_le_norm (w-z)).trans hw
      have ht := (abs_add_le (w.im-z.im) z.im).trans (add_le_add_right hdiff _)
      simp only [sub_add_cancel] at ht
      linarith
    have hd : DifferentiableOn ℂ (iteratedDeriv j f) {w : ℂ | |w.im| < 1/200} := by
      intro w hw
      rw [iteratedDeriv_eq_iterate]
      exact ((ha hw k).iterated_deriv j).differentiableAt.differentiableWithinAt
    have hclosed : closedBall z R ⊆ {w : ℂ | |w.im| < 1/200} := fun w hw => (hm hw).trans hr'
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

private theorem uniform_of_extension (g : Tensor) (F : ℂ → SymEntries ℂ)
    (ha : ∀ ⦃z : ℂ⦄, |z.im| < 1/200 → ∀ k, AnalyticAt ℂ (fun u => F u k) z)
    (hr : ∀ (p : Plane) k, F (p.1 : ℂ) k = (g p k : ℂ))
    (hb : ∃ B > (0 : ℝ), ∀ z : ℂ, |z.im| < 1/200 → ∀ k, ‖F z k‖ ≤ B * growth z.re) :
    UniformStripBounds g := by
  let G (z : ℂ × ℂ) := F z.1
  have hnarrow : (1:ℝ)/400 < 1/200 := by norm_num
  refine ⟨1/400, by norm_num, G, ?_, hr, 1, by norm_num, ?_⟩
  · intro z hz
    apply analyticAt_pi_iff.mpr
    exact fun k => (ha (hz.1.trans hnarrow) k).comp analyticAt_fst
  choose B hB hBs using fun j => stripEntry_deriv_bound F ha hb j (1/400) hnarrow
  refine ⟨fun j => B j * 4, fun j => mul_pos (hB j) (by norm_num), ?_⟩
  intro N hN t x z hz k
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hw : 1 ≤ weight N z.1.re := one_le_mul_of_one_le_of_one_le hn
    (one_le_pow₀ (by linarith [Real.one_le_cosh z.1.re]))
  cases x with
  | zero =>
    simp only [Nat.add_zero]
    change ‖(partialD 0)^[t] (fun q : ℂ × ℂ => F q.1 k) z‖ ≤ _
    rw [iterated_t_pullback t (fun u => F u k)]
    have hp : weight N z.1.re ≤ weight N z.1.re ^ ((t:ℝ) + 1) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hw (show (1:ℝ) ≤ t+1 by linarith [Nat.cast_nonneg (α := ℝ) t])
    calc
      _ ≤ B t * growth z.1.re := hBs t z.1 hz.1 k
      _ ≤ B t * (4 * weight N z.1.re) := mul_le_mul_of_nonneg_left (growth_le_weight hN _) (hB _).le
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hp (mul_nonneg (hB t).le (by norm_num))
  | succ x =>
    change ‖mixedD t (x+1) (fun q : ℂ × ℂ => F q.1 k) z‖ ≤ _
    rw [mixed_x_pullback t x (fun u => F u k)]
    simp only [Pi.zero_apply, norm_zero]
    exact mul_nonneg (mul_nonneg (hB _).le (by norm_num)) (Real.rpow_nonneg (by linarith) _)

/-! ### Uniform estimates on |Im z| < 1/2 -/

variable {c : ℝ} {z : ℂ}

private theorem cosh_bounds (hz : |z.im| < 1/2) :
    Real.cosh z.re / 2 ≤ ‖Complex.cosh z‖ ∧ ‖Complex.cosh z‖ ≤ Real.cosh z.re := by
  have hre : (Complex.cosh z).re = Real.cosh z.re * Real.cos z.im := by
    conv_lhs => rw [← Complex.re_add_im z, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    simp [Complex.add_re, Complex.mul_re, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  constructor
  · apply le_trans _ (Complex.re_le_norm _)
    rw [hre, div_eq_mul_one_div]
    have hcos : (1:ℝ)/2 ≤ Real.cos z.im := by
      have hab := abs_lt.mp hz
      nlinarith [Real.one_sub_sq_div_two_le_cos (x := z.im), sq_abs z.im, abs_nonneg z.im]
    exact mul_le_mul_of_nonneg_left hcos (Real.cosh_pos _).le
  · rw [Complex.cosh, Real.cosh_eq, norm_div]
    norm_num
    have h := norm_add_le (Complex.exp z) (Complex.exp (-z))
    apply div_le_div_of_nonneg_right _ (by norm_num)
    simpa [Complex.norm_exp] using h

private theorem cosh_lower (hz : |z.im| < 1/2) : 1/2 ≤ ‖Complex.cosh z‖ := by
  linarith [(cosh_bounds hz).1, Real.one_le_cosh z.re]

private theorem cosh_ne (hz : |z.im| < 1/2) : Complex.cosh z ≠ 0 :=
  norm_pos_iff.mp (by linarith [cosh_lower hz])

private theorem half_im (hz : |z.im| < 1/2) : |(z/2).im| < 1/2 := by
  rw [Complex.div_ofNat_im, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private def slope (z : ℂ) := Complex.sinh (z / 2) / Complex.cosh (z / 2)

private theorem slope_analytic (hz : |z.im| < 1/2) : AnalyticAt ℂ slope z := by
  have hh : AnalyticAt ℂ (fun u : ℂ => u / 2) z :=
    analyticAt_id.div analyticAt_const (by norm_num)
  exact (Complex.analyticAt_sinh.comp hh).div (Complex.analyticAt_cosh.comp hh)
    (cosh_ne (half_im hz))

private theorem slope_bound (hz : |z.im| < 1/2) : ‖slope z‖ ≤ 2 := by
  have hs (w : ℂ) : ‖Complex.sinh w‖ ≤ Real.cosh w.re := by
    rw [Complex.sinh, Real.cosh_eq, norm_div]
    norm_num
    apply div_le_div_of_nonneg_right _ (by norm_num)
    simpa [Complex.norm_exp] using norm_sub_le (Complex.exp w) (Complex.exp (-w))
  rw [slope, norm_div, div_le_iff₀ (norm_pos_iff.mpr (cosh_ne (half_im hz)))]
  linarith [(cosh_bounds (half_im hz)).1, hs (z / 2)]

private def radicand (c : ℝ) (z : ℂ) : ℂ :=
  1 + (1 - (c : ℂ)^2 / Complex.cosh z^2) * slope z^2

private theorem radicand_analytic (c : ℝ) (hz : |z.im| < 1/2) : AnalyticAt ℂ (radicand c) z :=
  analyticAt_const.add ((analyticAt_const.sub (analyticAt_const.div
    (Complex.analyticAt_cosh.pow 2) (pow_ne_zero 2 (cosh_ne hz)))).mul ((slope_analytic hz).pow 2))

private theorem radicand_bound (hc : 0 < c) (hc1 : c < 1) (hz : |z.im| < 1/2) :
    ‖radicand c z‖ ≤ 21 := by
  have h : ‖(c : ℂ)^2 / Complex.cosh z^2‖ ≤ 4 := by
    rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
      div_le_iff₀ (pow_pos (norm_pos_iff.mpr (cosh_ne hz)) _)]
    nlinarith [cosh_lower hz]
  have h₁ : ‖1 - (c : ℂ)^2 / Complex.cosh z^2‖ ≤ 5 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one]
    linarith
  unfold radicand
  apply (norm_add_le _ _).trans
  rw [norm_one, norm_mul, norm_pow]
  linarith [mul_le_mul h₁ (pow_le_pow_left₀ (norm_nonneg _) (slope_bound hz) 2)
    (sq_nonneg _) (by norm_num)]

private def realRadicand (c t : ℝ) : ℝ :=
  1 + (1 - c ^ 2 / Real.cosh t ^ 2) * IndependentApproximation.ρ t ^ 2

private theorem slope_real (t : ℝ) : slope (t : ℂ) = (IndependentApproximation.ρ t : ℂ) := by
  rw [slope, IndependentApproximation.ρ, Real.tanh_eq_sinh_div_cosh]
  push_cast
  rfl

private theorem radicand_real (c t : ℝ) :
    radicand c (t : ℂ) = (realRadicand c t : ℂ) := by
  rw [radicand, slope_real, realRadicand]
  push_cast
  rfl

private theorem realRadicand_lower (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    1 ≤ realRadicand c t := by
  have h : c ^ 2 / Real.cosh t ^ 2 < 1 :=
    (div_lt_one (by positivity)).mpr (sub_pos.mp (IndependentApproximation.seed_defect_pos hc hc1 t))
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h.le) (sq_nonneg _))

private theorem radicand_deriv_bound (hc : 0 < c) (hc1 : c < 1) (hz : |z.im| < 1/4) :
    ‖deriv (radicand c) z‖ ≤ 84 := by
  have hm {w : ℂ} (hw : dist w z ≤ 1 / 4) : |w.im| < 1 / 2 := by
    have hdiff : |w.im - z.im| ≤ 1 / 4 := (Complex.abs_im_le_norm (w-z)).trans hw
    have ht := (abs_add_le (w.im - z.im) z.im).trans (add_le_add_right hdiff _)
    simp only [sub_add_cancel] at ht
    linarith
  have hd : DifferentiableOn ℂ (radicand c) {w : ℂ | |w.im| < 1/2} :=
    fun _ hw => (radicand_analytic c hw).differentiableAt.differentiableWithinAt
  have hclosed : closedBall z (1/4) ⊆ {w : ℂ | |w.im| < 1/2} := fun _ hw => hm hw
  exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 4)
    (hd.diffContOnCl_ball hclosed) (fun _ hw => radicand_bound hc hc1 (hm (mem_sphere.mp hw).le))).trans
      (by norm_num)

/-- Vertical comparison with the real axis makes the branch cut irrelevant. -/
private theorem radicand_lower (hc : 0 < c) (hc1 : c < 1) (hz : |z.im| < 1/200) :
    1/2 ≤ (radicand c z).re := by
  have hm (w : ℂ) (hw : w ∈ ball (z.re : ℂ) (1/4)) : |w.im| < 1/4 := by
    rw [mem_ball, dist_eq_norm] at hw
    have h := (Complex.abs_im_le_norm (w - (z.re : ℂ))).trans_lt hw
    simpa using h
  have he : ‖z - (z.re : ℂ)‖ = |z.im| := by
    rw [show z - (z.re : ℂ) = (z.im : ℂ) * I by linear_combination -(Complex.re_add_im z)]
    simp
  have hz' : z ∈ ball (z.re : ℂ) (1/4) := by
    rw [mem_ball, dist_eq_norm, he]
    linarith
  have h := (convex_ball (z.re : ℂ) (1 / 4)).norm_image_sub_le_of_norm_deriv_le
    (f := radicand c) (fun w hw => (radicand_analytic c (show |w.im| < 1/2 by linarith [hm w hw])).differentiableAt)
    (fun w hw => radicand_deriv_bound hc hc1 (hm w hw)) (mem_ball_self (by norm_num)) hz'
  rw [he, radicand_real] at h
  have hl := (Complex.abs_re_le_norm _).trans h
  rw [Complex.sub_re, Complex.ofReal_re] at hl
  linarith [(abs_le.mp hl).1, realRadicand_lower hc hc1 z.re]

private def speedFactor (c : ℝ) (z : ℂ) : ℂ :=
  (radicand c z ^ ((1 / 2 : ℝ) : ℂ))⁻¹

private theorem root_norm (c : ℝ) (z : ℂ) :
    ‖radicand c z ^ ((1 / 2 : ℝ) : ℂ)‖ = Real.sqrt ‖radicand c z‖ := by
  rw [Complex.norm_cpow_real, Real.sqrt_eq_rpow]

private theorem root_lower (hc : 0 < c) (hc1 : c < 1) (hz : |z.im| < 1/200) :
    1/2 ≤ ‖radicand c z ^ ((1 / 2 : ℝ) : ℂ)‖ := by
  rw [root_norm]
  have hl := (radicand_lower hc hc1 hz).trans (Complex.re_le_norm _)
  nlinarith [Real.sqrt_nonneg ‖radicand c z‖, Real.sq_sqrt (norm_nonneg (radicand c z))]

private theorem speedFactor_analytic (hc : 0 < c) (hc1 : c < 1) (hz : |z.im| < 1/200) :
    AnalyticAt ℂ (speedFactor c) z := by
  have hslit : radicand c z ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inl (by linarith [radicand_lower hc hc1 hz]))
  exact ((radicand_analytic c (show |z.im| < 1/2 by linarith)).cpow analyticAt_const hslit).inv
    (norm_pos_iff.mp (by linarith [root_lower hc hc1 hz]))

private theorem speedFactor_real (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    speedFactor c (t : ℂ) = (IndependentApproximation.q c t : ℂ) := by
  rw [speedFactor, radicand_real, ← Complex.ofReal_cpow (zero_le_one.trans (realRadicand_lower hc hc1 t)),
    ← Real.sqrt_eq_rpow, ← Complex.ofReal_inv]
  rfl

/-! ### The holomorphic target on |Im z| < 1/200 -/

private def mixedEntry (c : ℝ) (z : ℂ) : ℂ := (c : ℂ) * (speedFactor c z * slope z)

private theorem mixedEntry_real (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    mixedEntry c (t : ℂ) = ((c * IndependentApproximation.p c t : ℝ) : ℂ) := by
  rw [mixedEntry, speedFactor_real hc hc1, slope_real, IndependentApproximation.p_eq]
  push_cast
  rfl

private theorem mixedEntry_analytic (hc : 0 < c) (hc1 : c < 1) (hz : |z.im| < 1/200) :
    AnalyticAt ℂ (mixedEntry c) z :=
  analyticAt_const.mul ((speedFactor_analytic hc hc1 hz).mul
    (slope_analytic (show |z.im| < 1/2 by linarith)))

private theorem mixedEntry_bound (hc : 0 < c) (hc1 : c < 1) (hz : |z.im| < 1/200) :
    ‖mixedEntry c z‖ ≤ 4 := by
  have hq : ‖speedFactor c z‖ ≤ 2 := by
    rw [speedFactor, norm_inv, ← one_div]
    have hl := root_lower hc hc1 hz
    apply (div_le_iff₀ (by linarith)).mpr
    linarith
  rw [mixedEntry, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  apply (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hc1.le).trans
  exact (mul_le_mul hq (slope_bound (show |z.im| < 1/2 by linarith))
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

private def stripEntry (c : ℝ) (z : ℂ) : SymEntries ℂ :=
  ![1 + (mixedEntry c z / Complex.cosh z)^2, mixedEntry c z, Complex.cosh z^2]

private theorem stripEntry_analytic (hc : 0 < c) (hc1 : c < 1)
    (hz : |z.im| < 1/200) (k : Fin 3) : AnalyticAt ℂ (fun u => stripEntry c u k) z := by
  have hn := cosh_ne (show |z.im| < 1/2 by linarith)
  have ha := mixedEntry_analytic hc hc1 hz
  fin_cases k
  · exact analyticAt_const.add ((ha.div Complex.analyticAt_cosh hn).pow 2)
  · exact ha
  · exact Complex.analyticAt_cosh.pow 2

private theorem stripEntry_real (s : Seed) (hc : 0 < c) (hc1 : c < 1) (p : Plane) (k : Fin 3) :
    stripEntry c (p.1 : ℂ) k = (target s c p k : ℂ) := by
  have hn : (Real.cosh p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  fin_cases k <;> simp [stripEntry, target, shearRate, mixedEntry_real hc hc1,
    ← Complex.ofReal_cosh] <;> field_simp

private theorem stripEntry_bound (hc : 0 < c) (hc1 : c < 1) (hz : |z.im| < 1/200)
    (k : Fin 3) : ‖stripEntry c z k‖ ≤ 65 * growth z.re := by
  have hG : 1 ≤ growth z.re := one_le_pow₀ (Real.one_le_exp (abs_nonneg _))
  have h₁ : |z.im| < 1/2 := by linarith
  have hdiv : ‖mixedEntry c z / Complex.cosh z‖ ≤ 8 := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (cosh_ne h₁))]
    linarith [cosh_lower h₁, mixedEntry_bound hc hc1 hz]
  fin_cases k
  · apply (norm_add_le _ _).trans
    change ‖(1 : ℂ)‖ + ‖(mixedEntry c z / Complex.cosh z)^2‖ ≤ _
    rw [norm_one, norm_pow]
    linarith [pow_le_pow_left₀ (norm_nonneg _) hdiv 2]
  · exact (mixedEntry_bound hc hc1 hz).trans (by linarith)
  · change ‖Complex.cosh z ^ 2‖ ≤ _
    rw [norm_pow]
    have hcosh : Real.cosh z.re ≤ Real.exp |z.re| := by
      rw [Real.cosh_eq]
      linarith [Real.exp_le_exp.mpr (le_abs_self z.re), Real.exp_le_exp.mpr (neg_le_abs z.re)]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((cosh_bounds h₁).2.trans hcosh) 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))

/-- The planar sheared metric satisfies the analytic-correction strip hypothesis
with width 1/400, independent of c, and weight exponent offset 1. -/
theorem target_uniformStripBounds (s : Seed) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    HyperbolicPlane.UniformStripBounds (target s c) :=
  uniform_of_extension (target s c) (stripEntry c)
    (fun _ hz => stripEntry_analytic hc hc1 hz) (stripEntry_real s hc hc1)
    ⟨65, by norm_num, fun _ hz => stripEntry_bound hc hc1 hz⟩

/-! ### Return to Fermi coordinates -/

open scoped ContDiff
open IndependentApproximation (β)

private def shearExtension (c : ℝ) (z : ℂ) : ℂ :=
  mixedEntry c z / Complex.cosh z ^ 2

private theorem shearExtension_real (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    shearExtension c (t : ℂ) = ((c * IndependentApproximation.p c t / Real.cosh t ^ 2 : ℝ) : ℂ) := by
  rw [shearExtension, mixedEntry_real hc hc1]
  push_cast
  rfl

private theorem shearExtension_analytic (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    AnalyticAt ℂ (shearExtension c) (t : ℂ) :=
  (mixedEntry_analytic hc hc1 (by simp : |(t : ℂ).im| < 1/200)).div
    (Complex.analyticAt_cosh.pow 2) (pow_ne_zero _ (cosh_ne (by simp)))

theorem shearRate_analyticAt (s : Seed) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    AnalyticAt ℝ (shearRate s c) t := by
  apply (shearExtension_analytic hc hc1 t).re_ofReal.congr
  exact Filter.Eventually.of_forall fun x => by
    change (shearExtension c (x : ℂ)).re = shearRate s c x
    rw [shearExtension_real hc hc1, Complex.ofReal_re]
    rfl

theorem shearRate_smooth (s : Seed) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ContDiff ℝ ∞ (shearRate s c) :=
  (contDiff_const.mul (IndependentApproximation.contDiff_p hc hc1)).div
    (Real.contDiff_cosh.pow 2) (fun t => (pow_pos (Real.cosh_pos t) _).ne')

theorem target_smooth (s : Seed) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ContDiff ℝ ∞ (target s c) := by
  have hb := shearRate_smooth s hc hc1
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [target] <;> fun_prop

/-- Integration of the holomorphic slope on a neighborhood of each real
point gives the analytic primitive normalized at the origin. -/
theorem β_analyticAt {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    AnalyticAt ℝ (β c) t := by
  let b := fun x => c * IndependentApproximation.p c x / Real.cosh x ^ 2
  have hreal (x : ℝ) : shearExtension c (x : ℂ) = (b x : ℂ) :=
    shearExtension_real hc hc1 x
  have hb : Continuous b :=
    (continuous_const.mul (IndependentApproximation.contDiff_p hc hc1).continuous).div
      (Real.continuous_cosh.pow 2) fun x => (pow_pos (Real.cosh_pos x) _).ne'
  have ha := shearExtension_analytic hc hc1 t
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ha.eventually_analyticAt
  have hd : DifferentiableOn ℂ (shearExtension c) (Metric.ball (t : ℂ) r) :=
    fun z hz => (hball hz).differentiableAt.differentiableWithinAt
  let W (z : ℂ) := Complex.wedgeIntegral (t : ℂ) z (shearExtension c)
  have hw : DifferentiableOn ℂ W (Metric.ball (t : ℂ) r) := fun z hz =>
    (hd.isConservativeOn.hasDerivAt_wedgeIntegral hd.continuousOn hz).differentiableAt.differentiableWithinAt
  have hwa := (hw.analyticAt (Metric.ball_mem_nhds _ hr)).re_ofReal
  have hwreal (x : ℝ) : W (x : ℂ) = ((∫ u in t..x, b u : ℝ) : ℂ) := by
    simp only [W, Complex.wedgeIntegral, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_zero, zero_mul,
      add_zero, intervalIntegral.integral_same, smul_zero]
    simp_rw [hreal]
    exact Complex.ofRealCLM.intervalIntegral_comp_comm (hb.intervalIntegrable t x)
  apply (analyticAt_const.add hwa).congr
  exact Filter.Eventually.of_forall fun x => by
    change β c t + (W (x : ℂ)).re = β c x
    rw [hwreal, Complex.ofReal_re]
    exact intervalIntegral.integral_add_adjacent_intervals (hb.intervalIntegrable 0 t)
      (hb.intervalIntegrable t x)

/-- The three coordinate entries determine the full bilinear form on arbitrary tangent vectors. -/
theorem induces_of_metricEntries_target {s : Seed} {c : ℝ} {F : Surface}
    (hg : metricEntries F = target s c) : Induces F (shearedMetric (shearRate s c)) := by
  intro p v w
  let D := fderiv ℝ F p
  let a : Ambient := D (1,0)
  let b : Ambient := D (0,1)
  have haa : inner ℝ a a = 1 + Real.cosh p.1^2 * shearRate s c p.1^2 :=
    congrFun (congrFun hg p) 0
  have hab : inner ℝ a b = Real.cosh p.1^2 * shearRate s c p.1 :=
    congrFun (congrFun hg p) 1
  have hbb : inner ℝ b b = Real.cosh p.1^2 := congrFun (congrFun hg p) 2
  have hba : inner ℝ b a = Real.cosh p.1^2 * shearRate s c p.1 := (real_inner_comm _ _).trans hab
  have decomp (u : Plane) : D u = u.1 • a + u.2 • b := by
    have hu : u = u.1 • ((1,0) : Plane) + u.2 • ((0,1) : Plane) := by ext <;> simp
    change D u = _
    conv_lhs => rw [hu, map_add, map_smul, map_smul]
  change inner ℝ (D v) (D w) = _
  rw [decomp v, decomp w]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    haa, hab, hba, hbb, shearedMetric]
  ring

/-- The actual map in Fermi coordinates, retaining all the embedding data. -/
theorem unshear_realization (s : Seed) {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (F : Surface) (hF : ∀ p, AnalyticAt ℝ F p) (he : Topology.IsEmbedding F)
    (hp : IsProperMap F) (hg : metricEntries F = target s c) :
    RealizesPlane (F ∘ unshear (β c)) :=
  HyperbolicPlane.unshear_realization (β c) (shearRate s c) (β_analyticAt hc hc1)
    (IndependentApproximation.hasDerivAt_β hc hc1) F hF he hp (induces_of_metricEntries_target hg)

theorem mainStatement_of_planarShear (s : Seed) {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (F : Surface) (hF : ∀ p, AnalyticAt ℝ F p) (he : Topology.IsEmbedding F)
    (hp : IsProperMap F) (hg : metricEntries F = target s c) : MainStatement :=
  ⟨_, unshear_realization s hc hc1 F hF he hp hg⟩

end HyperbolicPlane.Profiles.Planar
