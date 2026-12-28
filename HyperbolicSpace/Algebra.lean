import HyperbolicSpace.Scale

/-! Keeping pure terms separate allows products and reciprocals at fixed A. -/

noncomputable section
open scoped ContDiff

namespace HyperbolicSpace.Annulus

variable {A B C D : ℝ} {f g : Scalar}

@[simp] theorem wt_zero (A : ℝ) : wt A 0 = 1 := by simp [wt]

theorem wt_pos (A : ℝ) (n : ℕ) : 0 < wt A n := Real.exp_pos _

theorem wt_mono (h : A ≤ B) (n : ℕ) : wt A n ≤ wt B n :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (sq_nonneg _))

theorem wt_mixed {i j n : ℕ} (hA : 1 ≤ A) (hi : 0 < i) (hj : 0 < j) (he : i+j=n) :
    (2:ℝ)^n * A * wt A i * wt A j ≤ wt A n := by
  have h₁ : (2:ℝ)^n ≤ Real.exp n := by
    rw [← mul_one (n : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
  have h₂ : A ≤ Real.exp (A - 1) := by linarith [Real.add_one_le_exp (A - 1)]
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hn : (n:ℝ) = i + (j:ℝ) := by exact_mod_cast he.symm
  have hs : (n:ℝ) ≤ 2 * i * j := by nlinarith
  have hn' : (1:ℝ) ≤ n := by linarith
  have hx : (n:ℝ) + (A-1) ≤ 2 * A * i * j := by
    nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ A by linarith), mul_nonneg
      (sub_nonneg.mpr hA) (sub_nonneg.mpr hn')]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul h₁ h₂ (by linarith) (Real.exp_pos _).le) (wt_pos A i).le)
    (wt_pos A j).le).trans ?_
  unfold wt
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  rw [hn] at hx ⊢
  linarith

theorem Control.val (hf : Control A C f) (p : Plane) : |f p| ≤ C := by
  simpa using hf.bound [] p

theorem Control.mono (hf : Control A C f) (h : C ≤ D) : Control A D f :=
  ⟨hf.nonneg.trans h, hf.smooth, fun l p =>
    (hf.bound l p).trans (mul_le_mul_of_nonneg_right h (wt_pos A _).le)⟩

theorem Control.raise (hf : Control A C f) (h : A ≤ B) : Control B C f :=
  ⟨hf.nonneg, hf.smooth, fun l p =>
    (hf.bound l p).trans (mul_le_mul_of_nonneg_left (wt_mono h _) hf.nonneg)⟩

theorem control_const (A x : ℝ) : Control A |x| (fun _ => x) := by
  refine ⟨abs_nonneg _, contDiff_const, fun l p => ?_⟩
  by_cases hl : l = []
  · simp [hl]
  rw [pd_const x hl, Pi.zero_apply, abs_zero]
  exact mul_nonneg (abs_nonneg _) (wt_pos _ _).le

theorem Control.add (hf : Control A C f) (hg : Control A D g) : Control A (C+D) (f+g) := by
  refine ⟨add_nonneg hf.nonneg hg.nonneg, hf.smooth.add hg.smooth, fun l p => ?_⟩
  rw [pd_add hf.smooth hg.smooth, Pi.add_apply, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf.bound l p) (hg.bound l p))

theorem Control.neg (hf : Control A C f) : Control A C (-f) := by
  refine ⟨hf.nonneg, hf.smooth.neg, fun l p => ?_⟩
  have e := pd_add (f := f) (g := -f) hf.smooth hf.smooth.neg l
  rw [add_neg_cancel, pd_zero] at e
  rw [eq_neg_of_add_eq_zero_right e.symm, Pi.neg_apply, abs_neg]
  exact hf.bound l p

theorem Control.sub (hf : Control A C f) (hg : Control A D g) : Control A (C+D) (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem mixed_control {i j n : ℕ} {x y : ℝ}
    (hA : 1 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (he : i + j = n) (hi : 0 < i) (hj : 0 < j)
    (hf : |x| ≤ C * wt A i) (hg : |y| ≤ D * wt A j) :
    |x| * |y| ≤ C * D * wt A n / A / 2^n := by
  have hw := wt_mixed hA hi hj he
  refine (mul_le_mul hf hg (abs_nonneg _) (mul_nonneg hC (wt_pos A _).le)).trans ?_
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by linarith : 0 < A)]
  linarith [mul_le_mul_of_nonneg_left hw (mul_nonneg hC hD)]

theorem mixed_estimate {l : List Bool} (hA : 1 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hl : l ≠ []) (p : Plane)
    (hf' : ∀ u : List Bool, u.length < l.length → |pd u f p| ≤ C * wt A u.length)
    (hg' : ∀ u : List Bool, u.length < l.length → |pd u g p| ≤ D * wt A u.length) :
    |pd l (f*g) p - pd l f p * g p - pd l g p * f p| ≤ C * D * wt A l.length / A := by
  have ha : 0 < A := by linarith
  have hw := wt_pos A l.length
  have h := pd_mul_mixed hf hg hl p (B := C * D * wt A l.length / A / 2^l.length)
    (by positivity) (by
      intro u v he hu hv
      have hu' := List.length_pos_iff.mpr hu
      have hv' := List.length_pos_iff.mpr hv
      exact mixed_control hA hC hD he hu' hv' (hf' u (by omega)) (hg' v (by omega)))
  rwa [mul_div_cancel₀ _ (by positivity : (2:ℝ)^l.length ≠ 0)] at h

theorem Control.mul (hf : Control A C f) (hg : Control A D g) (hA : 1 ≤ A) :
    Control A (3*C*D) (f*g) := by
  have hc := hf.nonneg
  have hd := hg.nonneg
  refine ⟨by positivity, hf.smooth.mul hg.smooth, fun l p => ?_⟩
  by_cases hl : l = []
  · simp only [hl, pd_nil, Pi.mul_apply, abs_mul, List.length_nil, wt_zero, mul_one]
    exact (mul_le_mul (hf.val p) (hg.val p) (abs_nonneg _) hc).trans (by nlinarith)
  have hw := wt_pos A l.length
  have h := mixed_estimate hA hc hd hf.smooth hg.smooth hl p
    (fun u _ => hf.bound u p) (fun v _ => hg.bound v p)
  have h₁ := mul_le_mul (hf.bound l p) (hg.val p) (abs_nonneg _) (mul_nonneg hc hw.le)
  have h₂ := mul_le_mul (hg.bound l p) (hf.val p) (abs_nonneg _) (mul_nonneg hd hw.le)
  rw [← abs_mul] at h₁ h₂
  have h₀ := h.trans (div_le_self (by positivity) hA)
  rw [abs_le] at h₀ h₁ h₂ ⊢
  constructor <;> linarith

theorem Control.const_mul (hf : Control A C f) (x : ℝ) (hA : 1 ≤ A) :
    Control A (3 * |x| * C) (fun p => x * f p) :=
  (control_const A x).mul hf hA

/-- Spending a positive gap in the scale absorbs one derivative by completing a square. -/
theorem Control.partialD (hf : Control A C f) (i : Bool) {s : ℝ} (hs : 0 < s) :
    Control (A+s) (C * Real.exp (A + A^2 / s)) (diff i f) := by
  refine ⟨mul_nonneg hf.nonneg (Real.exp_pos _).le, diff_smooth hf.smooth i, fun l p => ?_⟩
  refine (hf.bound (i::l) p).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hf.nonneg
  unfold wt
  rw [← Real.exp_add, Real.exp_le_exp, List.length_cons, Nat.cast_add, Nat.cast_one]
  field_simp
  nlinarith [sq_nonneg (s * (l.length : ℝ) - A)]

end HyperbolicSpace.Annulus
