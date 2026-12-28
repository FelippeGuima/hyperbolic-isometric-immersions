import HyperbolicSpace.Algebra

/-! Smooth scale bounds for exponential and trigonometric compositions. -/

noncomputable section
open scoped ContDiff

namespace HyperbolicSpace.Annulus

variable {A B C D : ℝ} {f g : Scalar}

/-- For the chain rule, split off the derivative that falls entirely on
the inner function. The remaining terms use at most half the proposed
bound when 2C ≤ A. Only positive orders of the inner function occur. -/
private theorem chain_estimate (hA : 1 ≤ A) (hC : 0 ≤ C) (hc : 2 * C ≤ A)
    (hD : 0 ≤ D) (hB : 2 * C * B ≤ D)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Bool) (l : List Bool) (p : Plane)
    (hf' : ∀ u : List Bool, u ≠ [] → |pd u f p| ≤ C * wt A u.length)
    (hg₀ : |g p| ≤ B)
    (hg' : ∀ u : List Bool, u.length < (i :: l).length → |pd u g p| ≤ D * wt A u.length) :
    |pd l (diff i f * g) p| ≤ D * wt A (i :: l).length := by
  have ha : 0 < A := by linarith
  have hw := wt_pos A (i :: l).length
  let R := C * D * wt A (i :: l).length / A / 2^(i :: l).length
  have hr : 0 ≤ R := by unfold R; positivity
  have hrest := pd_mul_rest (diff_smooth hf i) hg l p hr (by
    intro u v huv hv
    have hv' := List.length_pos_iff.mpr hv
    exact mixed_control hA hC hD (i := (i :: u).length) (j := v.length)
      (by simp; omega) (by simp) hv' (hf' (i :: u) (by simp)) (hg' v (by simp; omega)))
  have hpow : (2:ℝ)^l.length ≤ 2^(i :: l).length :=
    pow_le_pow_right₀ (by norm_num) (by simp)
  have hsmall : 2^(i :: l).length * R ≤ D * wt A (i :: l).length / 2 := by
    unfold R
    rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)^(i :: l).length ≠ 0),
      div_le_iff₀ ha]
    linarith [mul_le_mul_of_nonneg_right hc (mul_nonneg hD hw.le)]
  have hr' := hrest.trans ((mul_le_mul_of_nonneg_right hpow hr).trans hsmall)
  have hpure : |pd l (diff i f) p * g p| ≤ D * wt A (i :: l).length / 2 := by
    rw [abs_mul]
    refine (mul_le_mul (hf' (i :: l) (by simp)) hg₀ (abs_nonneg _) (mul_nonneg hC hw.le)).trans ?_
    linarith [mul_le_mul_of_nonneg_right hB hw.le]
  rw [abs_le] at hpure hr' ⊢
  constructor <;> linarith

private theorem diff_exp (hf : ContDiff ℝ ∞ f) (i : Bool) :
    diff i (fun p => Real.exp (f p)) = diff i f * (fun p => Real.exp (f p)) := by
  funext p
  unfold diff
  rw [((hf.differentiable (by simp) p).hasFDerivAt.exp).fderiv]
  exact mul_comm _ _

private theorem diff_sin (hf : ContDiff ℝ ∞ f) (i : Bool) :
    diff i (fun p => Real.sin (f p)) = diff i f * (fun p => Real.cos (f p)) := by
  funext p
  unfold diff
  rw [((hf.differentiable (by simp) p).hasFDerivAt.sin).fderiv]
  exact mul_comm _ _

private theorem diff_cos (hf : ContDiff ℝ ∞ f) (i : Bool) :
    diff i (fun p => Real.cos (f p)) = -(diff i f * (fun p => Real.sin (f p))) := by
  funext p
  unfold diff
  rw [((hf.differentiable (by simp) p).hasFDerivAt.cos).fderiv]
  simp [mul_comm]

private theorem pd_negative (hf : ContDiff ℝ ∞ f) (l : List Bool) :
    pd l (-f) = -(pd l f) := by
  have h := pd_add (f := f) (g := -f) hf hf.neg l
  rw [add_neg_cancel, pd_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem Control.exp (hf : Control A C f) (hA : 1 ≤ A) (hc : 2*C ≤ A) :
    Control A ((1 + 2*C) * Real.exp C) (fun x => Real.exp (f x)) := by
  have hC := hf.nonneg
  have hD : 0 ≤ (1 + 2*C) * Real.exp C := by positivity
  have hB : 2*C * Real.exp C ≤ (1 + 2*C) * Real.exp C :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  refine ⟨hD, hf.smooth.exp, fun l p => ?_⟩
  have hv : |Real.exp (f p)| ≤ Real.exp C := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_monotone ((le_abs_self _).trans (hf.val p))
  induction l using (measure (fun u : List Bool => u.length)).wf.induction with
  | h l ih =>
    cases l with
    | nil =>
      simp only [pd_nil, List.length_nil, wt_zero, mul_one]
      exact hv.trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith))
    | cons i l =>
      rw [pd_cons, diff_exp hf.smooth]
      exact chain_estimate hA hC hc hD hB hf.smooth hf.smooth.exp i l p
        (fun u _ => hf.bound u p) hv (fun u hu => ih u hu)

/-- The phase can be unbounded. Only its positive-order partial derivatives
need to satisfy the scale bounds. -/
theorem control_sin_cos_of_positive_orders (hf : ContDiff ℝ ∞ f)
    (hA : 1 ≤ A) (hC : 0 ≤ C) (hc : 2*C ≤ A)
    (hb : ∀ l : List Bool, l ≠ [] → ∀ p, |pd l f p| ≤ C * wt A l.length) :
    Control A (1 + 2*C) (fun x => Real.sin (f x)) ∧
    Control A (1 + 2*C) (fun x => Real.cos (f x)) := by
  have hD : 0 ≤ 1 + 2*C := by positivity
  have hB : 2*C * 1 ≤ 1 + 2*C := by linarith
  have h (l : List Bool) (p : Plane) :
      |pd l (fun x => Real.sin (f x)) p| ≤ (1 + 2*C) * wt A l.length ∧
      |pd l (fun x => Real.cos (f x)) p| ≤ (1 + 2*C) * wt A l.length := by
    induction l using (measure (fun u : List Bool => u.length)).wf.induction with
    | h l ih =>
      cases l with
      | nil =>
        simp only [pd_nil, List.length_nil, wt_zero, mul_one]
        exact ⟨(Real.abs_sin_le_one _).trans (by linarith), (Real.abs_cos_le_one _).trans
          (by linarith)⟩
      | cons i l =>
        rw [pd_cons, pd_cons, diff_sin hf, diff_cos hf, pd_negative
          (f := diff i f * (fun x => Real.sin (f x))) ((diff_smooth hf i).mul hf.sin),
          Pi.neg_apply, abs_neg]
        exact ⟨chain_estimate hA hC hc hD hB hf hf.cos i l p (fun u hu => hb u hu p)
          (Real.abs_cos_le_one _) (fun u hu => (ih u hu).2),
          chain_estimate hA hC hc hD hB hf hf.sin i l p (fun u hu => hb u hu p)
          (Real.abs_sin_le_one _) (fun u hu => (ih u hu).1)⟩
  exact ⟨⟨hD, hf.sin, fun l p => (h l p).1⟩, ⟨hD, hf.cos, fun l p => (h l p).2⟩⟩

theorem Control.sin (hf : Control A C f) (hA : 1 ≤ A) (hc : 2*C ≤ A) :
    Control A (1 + 2*C) (fun x => Real.sin (f x)) :=
  (control_sin_cos_of_positive_orders hf.smooth hA hf.nonneg hc (fun l _ => hf.bound l)).1

theorem Control.cos (hf : Control A C f) (hA : 1 ≤ A) (hc : 2*C ≤ A) :
    Control A (1 + 2*C) (fun x => Real.cos (f x)) :=
  (control_sin_cos_of_positive_orders hf.smooth hA hf.nonneg hc (fun l _ => hf.bound l)).2

/-- Uniform estimates for arbitrary offsets and bounded angular frequencies.
The affine angle itself can range over the whole real line. -/
theorem control_sin_cos_affine (a b : ℝ) (ha : |a| ≤ C) (hA : 1 ≤ A) (hc : 2*C ≤ A) :
    Control A (1 + 2*C) (fun p => Real.sin (a * p.2 + b)) ∧
    Control A (1 + 2*C) (fun p => Real.cos (a * p.2 + b)) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans ha
  refine control_sin_cos_of_positive_orders
    ((contDiff_const.mul contDiff_snd).add contDiff_const) hA hC hc ?_
  intro l hl p
  cases l with
  | nil => contradiction
  | cons i l =>
    have hd : diff i (fun p => a * p.2 + b) = (fun _ => a * (dir i).2) := by
      funext q
      have hq : HasFDerivAt (fun x : Plane => a * x.2 + b)
          (a • ContinuousLinearMap.snd ℝ ℝ ℝ) q := (hasFDerivAt_snd.const_mul a).add_const b
      rw [diff, hq.fderiv]
      rfl
    rw [pd_cons, hd]
    by_cases he : l = []
    · rw [he, pd_nil]
      have h₁ : |a * (dir i).2| ≤ C := by cases i <;> simp [dir, ha, hC]
      refine h₁.trans (le_mul_of_one_le_right hC ?_)
      exact Real.one_le_exp (mul_nonneg (by linarith) (sq_nonneg _))
    · rw [pd_const _ he, Pi.zero_apply, abs_zero]
      exact mul_nonneg hC (wt_pos _ _).le

theorem exists_control_sin_cos_affine (M : ℝ) :
    ∃ A D : ℝ, 1 ≤ A ∧ ∀ a b : ℝ, |a| ≤ M →
      Control A D (fun p => Real.sin (a * p.2 + b)) ∧
      Control A D (fun p => Real.cos (a * p.2 + b)) :=
  ⟨max 1 (2*|M|), 1 + 2*|M|, le_max_left _ _, fun a b ha =>
    control_sin_cos_affine a b (ha.trans (le_abs_self M)) (le_max_left _ _) (le_max_right _ _)⟩

end HyperbolicSpace.Annulus
