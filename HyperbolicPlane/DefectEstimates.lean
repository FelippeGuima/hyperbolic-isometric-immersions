import HyperbolicPlane.MetricPolynomial

/-! Conversion of the remaining profile coefficients into physical metric-error estimates. -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem partial_smooth {f : Plane → E} (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    ContDiff ℝ ∞ (partialD i f) := (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem contDiff_iter_partial {f : Plane → E} (hf : ContDiff ℝ ∞ f) (i : Fin 2) (r : ℕ) :
    ContDiff ℝ ∞ ((partialD i)^[r] f) := by
  induction r with
  | zero => exact hf
  | succ r ih => rw [Function.iterate_succ_apply']; exact partial_smooth ih i

private theorem iter_partial_sum {α : Type*} (s : Finset α) (f : α → Plane → E)
    (hf : ∀ m ∈ s, ContDiff ℝ ∞ (f m)) (i : Fin 2) (r : ℕ) :
    (partialD i)^[r] (fun p => ∑ m ∈ s, f m p) =
      fun p => ∑ m ∈ s, ((partialD i)^[r] (f m)) p := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    funext p
    simp only [Function.iterate_succ_apply',partialD,
      fderiv_fun_sum (fun m hm => (contDiff_iter_partial (hf m hm) i r).differentiable (by simp) p),
      ContinuousLinearMap.sum_apply]

theorem mixedD_sum {α : Type*} (s : Finset α) (f : α → Plane → E)
    (hf : ∀ m ∈ s, ContDiff ℝ ∞ (f m)) (j h : ℕ) :
    mixedD j h (fun p => ∑ m ∈ s, f m p) = fun p => ∑ m ∈ s, mixedD j h (f m) p := by
  simp only [mixedD,iter_partial_sum s f hf 1 h,
    iter_partial_sum s _ (fun m hm => contDiff_iter_partial (hf m hm) 1 h) 0 j]

private theorem partial_scaled {i : Fin 2} (c : ℝ) (f : Plane → E) :
    partialD i (c • f) = c • partialD i f := by
  funext p
  simp [partialD, congrFun (fderiv_const_smul_of_field (𝕜 := ℝ) (f := f) c) p]

theorem mixedD_scaledPullback {k : ℝ} (hk : 0 < k) (c : ℝ) (f : Plane → E) (j h : ℕ) :
    mixedD j h (c • physicalPullback k f) = (c*k^h) • physicalPullback k (mixedD j h f) := by
  have hx (r : ℕ) : (dx)^[r] (c • physicalPullback k f) =
      (c*k^r) • physicalPullback k (dx^[r] f) := by
    induction r with
    | zero => simp
    | succ r ih =>
      simp only [Function.iterate_succ_apply',ih,partial_scaled,dx_physicalPullback hk,smul_smul,
        pow_succ,mul_assoc]
  unfold mixedD
  rw [hx]
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [Function.iterate_succ_apply',ih,partial_scaled]
    exact congrArg ((c*k^h) • ·) (dt_physicalPullback hk _)

/-- Sharp integer powers of N and cosh(t) after h angular derivatives of a tail term of degree r. -/
theorem defect_frequency_factor {N L r h : ℕ} (hN : 1 ≤ N) (hr : L ≤ r)
    (cell : Cell) {t : ℝ} (ht : belongs cell t) :
    let k : ℝ := N * (multiplier cell : ℝ)
    k⁻¹^r * k^h * Real.cosh t^(3*r+2) ≤
      (4:ℝ)^r * 256^h * (N:ℝ)^((h:ℤ)-L) * Real.cosh t^(8*(h:ℤ)+2-5*L) := by
  let a := Real.cosh t
  let k : ℝ := N * (multiplier cell : ℝ)
  have ha : 1 ≤ a := Real.one_le_cosh t
  have ha' : 0 < a := Real.cosh_pos t
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn' := zero_lt_one.trans_le hn
  have hd : 0 < (multiplier cell : ℝ) := by exact_mod_cast multiplier_pos cell
  have hk : 0 < k := mul_pos hn' hd
  obtain ⟨hlo,hhi⟩ := cell_frequency_bounds cell t ht
  have hi : k⁻¹ ≤ 4/((N:ℝ)*a^8) := by
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ hk (mul_pos hn' (pow_pos ha' 8))).2
    dsimp [k,a]
    linarith [mul_le_mul_of_nonneg_left hlo hn'.le]
  have hu : k ≤ 256*(N:ℝ)*a^8 := by
    dsimp [k,a]
    linarith [mul_le_mul_of_nonneg_left hhi hn'.le]
  have hpow : (4/((N:ℝ)*a^8))^r * (256*(N:ℝ)*a^8)^h * a^(3*r+2) =
      (4:ℝ)^r * 256^h * (N:ℝ)^((h:ℤ)-r) * a^(8*(h:ℤ)+2-5*r) := by
    rw [show 8*(h:ℤ)+2-5*r = ((8*h+2:ℕ):ℤ) - ((5*r:ℕ):ℤ) by push_cast; ring]
    simp only [zpow_sub₀ hn'.ne',zpow_sub₀ ha'.ne',zpow_natCast,div_pow,mul_pow,pow_add,pow_mul]
    field_simp
    ring
  change k⁻¹^r * k^h * a^(3*r+2) ≤ _
  calc
    _ ≤ (4/((N:ℝ)*a^8))^r * (256*(N:ℝ)*a^8)^h * a^(3*r+2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hk.le) hi r) (pow_le_pow_left₀ hk.le hu h)
          (pow_nonneg hk.le _) (by positivity)) (pow_nonneg ha'.le _)
    _ = _ := hpow
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hn (by omega)) (by positivity))
      (zpow_le_zpow_right₀ ha (by omega)) (zpow_nonneg ha'.le _) (by positivity)

end HyperbolicPlane.Profiles
