import HyperbolicSpace.Scale

/-! Convergence of series in one smooth scale. Uniform control at each
order permits termwise differentiation for every ordered partial derivative. -/

noncomputable section
open scoped ContDiff

namespace HyperbolicSpace.Annulus

variable {A : ℝ} {C : ℕ → ℝ} {f : ℕ → Scalar}

/-- Every ordered partial derivative has an absolutely convergent series,
including the empty word (the series of values). -/
theorem summable_pd (hc : Summable C) (hf : ∀ n, Control A (C n) (f n))
    (l : List Bool) (p : Plane) : Summable (fun n => pd l (f n) p) := by
  refine .of_norm_bounded (hc.mul_right (wt A l.length)) (fun n => ?_)
  rw [Real.norm_eq_abs]
  exact (hf n).bound l p

private def planeLinear (u v : ℝ) : Plane →L[ℝ] ℝ :=
  u • ContinuousLinearMap.fst ℝ ℝ ℝ + v • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem planeLinear_norm (u v : ℝ) : ‖planeLinear u v‖ ≤ |u| + |v| := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add
    (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _))
    (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _))

private theorem planeLinear_eq (L : Plane →L[ℝ] ℝ) :
    L = planeLinear (L (dir false)) (L (dir true)) := by
  apply ContinuousLinearMap.ext
  intro x
  have hx : x = x.1 • dir false + x.2 • dir true := by
    ext <;> simp [dir]
  calc
    L x = L (x.1 • dir false + x.2 • dir true) := congrArg L hx
    _ = _ := by
      rw [map_add, map_smul, map_smul]
      change x.1 * L (dir false) + x.2 * L (dir true) =
        L (dir false) * x.1 + L (dir true) * x.2
      ring

private theorem hasFDerivAt_pd {g : Scalar} (hg : ContDiff ℝ ∞ g)
    (l : List Bool) (p : Plane) :
    HasFDerivAt (pd l g)
      (planeLinear (pd (l ++ [false]) g p) (pd (l ++ [true]) g p)) p := by
  rw [pd_append, pd_append]
  have hd := ((pd_smooth hg l).differentiable (by simp) p).hasFDerivAt
  rw [planeLinear_eq (fderiv ℝ (pd l g) p)] at hd
  exact hd

/-- At order l the derivative series is controlled by two copies of the
order l.length + 1 majorant. -/
private theorem hasFDerivAt_pd_series (hc : Summable C) (hf : ∀ n, Control A (C n) (f n))
    (l : List Bool) (p : Plane) :
    HasFDerivAt (fun x => ∑' n, pd l (f n) x)
      (planeLinear (∑' n, pd (l ++ [false]) (f n) p)
        (∑' n, pd (l ++ [true]) (f n) p)) p := by
  have hu := hc.mul_right (wt A (l.length + 1))
  have hd := hasFDerivAt_tsum (hu.add hu)
    (fun n x => hasFDerivAt_pd (hf n).smooth l x)
    (fun n x => (planeLinear_norm _ _).trans (add_le_add
      (by simpa using (hf n).bound (l ++ [false]) x)
      (by simpa using (hf n).bound (l ++ [true]) x)))
    (summable_pd hc hf l p) p
  have h₁ := summable_pd hc hf (l ++ [false]) p
  have h₂ := summable_pd hc hf (l ++ [true]) p
  unfold planeLinear at hd ⊢
  rw [(h₁.smul_const _).tsum_add (h₂.smul_const _), h₁.tsum_smul_const,
    h₂.tsum_smul_const] at hd
  exact hd

/-- Differentiate term by term in any order. The final letter of a word
chooses one of the two coefficients of the Fréchet derivative. -/
theorem pd_tsum (hc : Summable C) (hf : ∀ n, Control A (C n) (f n))
    (l : List Bool) (p : Plane) :
    pd l (fun x => ∑' n, f n x) p = ∑' n, pd l (f n) p := by
  induction l using List.reverseRecOn generalizing p with
  | nil => rfl
  | append_singleton l i ih =>
    have he : pd l (fun x => ∑' n, f n x) = fun x => ∑' n, pd l (f n) x := funext ih
    rw [pd_append, he]
    change fderiv ℝ (fun x => ∑' n, pd l (f n) x) p (dir i) = _
    rw [(hasFDerivAt_pd_series hc hf l p).fderiv]
    cases i <;> simp [planeLinear, dir]

private theorem smooth_pd_series (hc : Summable C) (hf : ∀ n, Control A (C n) (f n))
    (l : List Bool) : ContDiff ℝ ∞ (fun x => ∑' n, pd l (f n) x) := by
  apply contDiff_infty.mpr
  intro m
  induction m generalizing l with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun p =>
      (hasFDerivAt_pd_series hc hf l p).continuousAt)
  | succ m ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun p => (hasFDerivAt_pd_series hc hf l p).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (fun x => ∑' n, pd l (f n) x) =
      fun x => planeLinear (∑' n, pd (l ++ [false]) (f n) x)
        (∑' n, pd (l ++ [true]) (f n) x) from
      funext fun x => (hasFDerivAt_pd_series hc hf l x).fderiv]
    exact ((ih (l ++ [false])).smul contDiff_const).add
      ((ih (l ++ [true])).smul contDiff_const)

/-- Summing a series with summable constants preserves the same scale. -/
theorem control_tsum (hc : Summable C) (hf : ∀ n, Control A (C n) (f n)) :
    Control A (∑' n, C n) (fun p => ∑' n, f n p) := by
  refine ⟨tsum_nonneg fun n => (hf n).nonneg, smooth_pd_series hc hf [], ?_⟩
  intro l p
  rw [pd_tsum hc hf, ← Real.norm_eq_abs, ← tsum_mul_right]
  have hn := (summable_pd hc hf l p).norm
  refine (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum ?_ (hc.mul_right _))
  intro n
  rw [Real.norm_eq_abs]
  exact (hf n).bound l p

end HyperbolicSpace.Annulus
