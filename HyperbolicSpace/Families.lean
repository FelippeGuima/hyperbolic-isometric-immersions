import HyperbolicSpace.Composition
import HyperbolicSpace.Reciprocal
import HyperbolicSpace.Uniform
import HyperbolicSpace.Cutoff

/-! Closure of seed families under pointwise operations, partial derivatives,
and smooth cutoffs. The parameters share one fixed scale on a set in the filter. -/

noncomputable section
open Filter
open scoped ContDiff

namespace HyperbolicSpace.Annulus

def Controlled {ι : Type} (L : Filter ι) (f : ι → Scalar) : Prop :=
  ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ᶠ t in L, Control A C (f t)

variable {ι : Type} {L : Filter ι} {f g : ι → Scalar}

theorem Controlled.at_scale (hf : Controlled L f) :
    ∃ A : ℝ, ∃ C : ℝ, ∀ᶠ t in L, Control A C (f t) := by
  obtain ⟨A, C, _, _, h⟩ := hf
  exact ⟨A, C, h⟩

theorem Controlled.smooth (hf : Controlled L f) :
    ∀ᶠ t in L, ContDiff ℝ ∞ (f t) := by
  obtain ⟨_, _, h⟩ := hf.at_scale
  exact h.mono fun _ h' => h'.smooth

theorem Controlled.uniform (hf : Controlled L f) {a : ι → ℝ} (ha : Tendsto a L atTop) :
    Uniform L a f := by
  obtain ⟨A, C, _, hC, h⟩ := hf
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, ha.eventually (eventually_ge_atTop A)] with t ht hl
  exact ht.raise hl

theorem Controlled.congr (hf : Controlled L f) (he : f =ᶠ[L] g) : Controlled L g := by
  obtain ⟨A, C, hA, hC, h⟩ := hf
  exact ⟨A, C, hA, hC, (h.and he).mono fun _ ht => ht.2 ▸ ht.1⟩

theorem controlled_const (L : Filter ι) (c : ℝ) : Controlled L (fun _ _ => c) :=
  ⟨0, |c|, le_rfl, abs_nonneg _, .of_forall fun _ => control_const _ c⟩

/-- A bounded parameter, viewed as a function constant on the plane. -/
theorem controlled_param {M : ℝ} {c : ι → ℝ} (h : ∀ᶠ t in L, |c t| ≤ M) :
    Controlled L (fun t _ => c t) :=
  ⟨0, |M|, le_rfl, abs_nonneg _,
    h.mono fun t ht => (control_const 0 (c t)).mono (ht.trans (le_abs_self M))⟩

theorem Controlled.add (hf : Controlled L f) (hg : Controlled L g) :
    Controlled L (fun t p => f t p + g t p) := by
  obtain ⟨A, C, hA, hC, h⟩ := hf
  obtain ⟨B, D, hB, hD, k⟩ := hg
  refine ⟨A+B, C+D, by positivity, by positivity, ?_⟩
  filter_upwards [h, k] with t ht kt
  exact (ht.raise (by linarith)).add (kt.raise (by linarith))

theorem Controlled.neg (hf : Controlled L f) :
    Controlled L (fun t p => -f t p) := by
  obtain ⟨A, C, hA, hC, h⟩ := hf
  exact ⟨A, C, hA, hC, h.mono fun _ ht => ht.neg⟩

theorem Controlled.sub (hf : Controlled L f) (hg : Controlled L g) :
    Controlled L (fun t p => f t p - g t p) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Controlled.mul (hf : Controlled L f) (hg : Controlled L g) :
    Controlled L (fun t p => f t p * g t p) := by
  obtain ⟨A, C, hA, hC, h⟩ := hf
  obtain ⟨B, D, hB, hD, k⟩ := hg
  refine ⟨A+B+1, 3*C*D, by positivity, by positivity, ?_⟩
  filter_upwards [h, k] with t ht kt
  exact (ht.raise (by linarith)).mul (kt.raise (by linarith)) (by linarith)

theorem Controlled.inv (hf : Controlled L f) (hfd : Guarded L f) :
    Controlled L (fun t p => (f t p)⁻¹) := by
  obtain ⟨A, C, hA, hC, h⟩ := hf
  obtain ⟨D, hD, k⟩ := hfd
  have hcd : 0 ≤ 2*C*D := by positivity
  refine ⟨A+1+2*C*D, D + 2*C*D^2, by positivity, by positivity, ?_⟩
  filter_upwards [h, k] with t ht kt
  exact (ht.raise (by linarith)).inv (by linarith) hD kt (by linarith)

theorem Controlled.div (hf : Controlled L f) (hg : Controlled L g) (hgd : Guarded L g) :
    Controlled L (fun t p => f t p / g t p) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hgd)

theorem Controlled.diff (hf : Controlled L f) (i : Bool) :
    Controlled L (fun t => diff i (f t)) := by
  obtain ⟨A, C, hA, hC, h⟩ := hf
  exact ⟨A+1, C * Real.exp (A + A^2 / 1), by positivity, by positivity,
    h.mono fun _ ht => ht.partialD i zero_lt_one⟩

theorem Controlled.exp (hf : Controlled L f) :
    Controlled L (fun t p => Real.exp (f t p)) := by
  obtain ⟨A, C, hA, hC, h⟩ := hf
  refine ⟨A+1+2*C, (1 + 2*C)*Real.exp C, by positivity, by positivity, ?_⟩
  filter_upwards [h] with t ht
  exact (ht.raise (by linarith)).exp (by linarith) (by linarith)

theorem Controlled.sin (hf : Controlled L f) :
    Controlled L (fun t p => Real.sin (f t p)) := by
  obtain ⟨A, C, hA, hC, h⟩ := hf
  refine ⟨A+1+2*C, 1 + 2*C, by positivity, by positivity, ?_⟩
  filter_upwards [h] with t ht
  exact (ht.raise (by linarith)).sin (by linarith) (by linarith)

theorem Controlled.cos (hf : Controlled L f) :
    Controlled L (fun t p => Real.cos (f t p)) := by
  obtain ⟨A, C, hA, hC, h⟩ := hf
  refine ⟨A+1+2*C, 1 + 2*C, by positivity, by positivity, ?_⟩
  filter_upwards [h] with t ht
  exact (ht.raise (by linarith)).cos (by linarith) (by linarith)

/-- For g = √f the two pure terms in a positive-order derivative of g²
are equal. Each has coefficient g ≥ √d. The condition D ≤ A √d
absorbs the sum of all the mixed terms. -/
theorem Control.sqrt {A C d D : ℝ} {u : Scalar} (hu : Control A C u)
    (hA : 1 ≤ A) (hd : 0 < d) (hp : ∀ p, d ≤ u p)
    (hval : Real.sqrt C ≤ D) (hC : C ≤ D * Real.sqrt d) (hD : D ≤ A * Real.sqrt d) :
    Control A D (fun p => Real.sqrt (u p)) := by
  let v : Scalar := fun p => Real.sqrt (u p)
  have hs : 0 < Real.sqrt d := Real.sqrt_pos_of_pos hd
  have ha : 0 < A := by linarith
  have hv : ContDiff ℝ ∞ v := hu.smooth.sqrt (fun p => (hd.trans_le (hp p)).ne')
  have he : v*v = u := funext fun p => Real.mul_self_sqrt (hd.le.trans (hp p))
  have h₀ := (Real.sqrt_nonneg _).trans hval
  refine ⟨h₀, hv, fun l p => ?_⟩
  change |pd l v p| ≤ D * wt A l.length
  induction l using (measure (fun u : List Bool => u.length)).wf.induction with
  | h l ih =>
    by_cases hl : l = []
    · simp only [hl, pd_nil, List.length_nil, wt_zero, mul_one, v,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (Real.sqrt_le_sqrt ((le_abs_self _).trans (hu.val p))).trans hval
    have hm := mixed_estimate hA h₀ h₀ hv hv hl p
      (fun w hw => ih w hw) (fun w hw => ih w hw)
    rw [he] at hm
    have hw := wt_pos A l.length
    have hr : D*D*wt A l.length / A ≤ D*Real.sqrt d*wt A l.length := by
      rw [div_le_iff₀ ha]
      linarith [mul_le_mul_of_nonneg_right hD (mul_nonneg h₀ hw.le)]
    have hu' := (hu.bound l p).trans (mul_le_mul_of_nonneg_right hC hw.le)
    have ht : |pd l v p * v p| ≤ D*Real.sqrt d*wt A l.length := by
      rw [abs_le] at hm hu' ⊢
      constructor <;> linarith
    rw [abs_mul] at ht
    have hlower : Real.sqrt d ≤ |v p| := (Real.sqrt_le_sqrt (hp p)).trans (le_abs_self _)
    apply le_of_mul_le_mul_right _ hs
    exact ((mul_le_mul_of_nonneg_left hlower (abs_nonneg _)).trans ht).trans_eq (by ring)

/-- A common strictly positive lower bound allows taking square roots
without losing uniformity in the parameter. -/
theorem Controlled.sqrt (hf : Controlled L f) {d : ℝ} (hd : 0 < d)
    (hp : ∀ᶠ t in L, ∀ p, d ≤ f t p) :
    Controlled L (fun t p => Real.sqrt (f t p)) := by
  obtain ⟨A, C, hA, hC, h⟩ := hf
  let D := Real.sqrt C + C / Real.sqrt d
  have hs := Real.sqrt_pos_of_pos hd
  have hD : 0 ≤ D := by unfold D; positivity
  have hd' : 0 ≤ D / Real.sqrt d := by positivity
  refine ⟨A + 1 + D / Real.sqrt d, D, by positivity, hD, ?_⟩
  filter_upwards [h, hp] with t ht hpt
  refine (ht.raise (by linarith)).sqrt (by linarith) hd hpt ?_ ?_ ?_
  · exact le_add_of_nonneg_right (by positivity)
  · exact (div_le_iff₀ hs).mp (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  · exact (div_le_iff₀ hs).mp (le_add_of_nonneg_left (by positivity))

/-- A common positive lower bound implies the reciprocal guard. -/
theorem guarded_of_lower {d : ℝ} (hd : 0 < d) (h : ∀ᶠ t in L, ∀ p, d ≤ f t p) :
    Guarded L f := by
  refine ⟨d⁻¹, by positivity, ?_⟩
  filter_upwards [h] with t ht p
  exact (one_le_inv_mul₀ hd).mpr ((ht p).trans (le_abs_self _))

theorem controlled_glue (a b : ι → ℝ) (ha : ∀ᶠ t in L, |a t| ≤ 1) :
    Controlled L (fun t p => expNegInvGlue (a t * p.1 + b t)) :=
  ⟨9, 1, by norm_num, zero_le_one, ha.mono fun t ht => control_expNegInvGlue _ _ ht⟩

private theorem glue_denom_bound (x : ℝ) :
    expNegInvGlue (1/2) ≤ expNegInvGlue x + expNegInvGlue (1 - x) := by
  rcases le_total (1/2 : ℝ) x with h | h
  · exact (expNegInvGlue.monotone h).trans
      (le_add_of_nonneg_right (expNegInvGlue.nonneg _))
  · exact (expNegInvGlue.monotone (show 1/2 ≤ 1-x by linarith)).trans
      (le_add_of_nonneg_left (expNegInvGlue.nonneg _))

/-- At least one of the two arguments in the denominator of the smooth
transition is at least 1/2, uniformly in the slope, offset and point. -/
theorem controlled_transition (a b : ι → ℝ) (ha : ∀ᶠ t in L, |a t| ≤ 1) :
    Controlled L (fun t p => Real.smoothTransition (a t * p.1 + b t)) := by
  have h := controlled_glue a b ha
  have k : Controlled L (fun t p => expNegInvGlue (1 - (a t * p.1 + b t))) := by
    apply (controlled_glue (fun t => -a t) (fun t => 1 - b t)
      (ha.mono fun _ ht => by simpa using ht)).congr
    apply Eventually.of_forall
    intro t
    funext p
    exact congrArg expNegInvGlue (show -a t * p.1 + (1 - b t) = 1 - (a t * p.1 + b t) by ring)
  exact h.div (h.add k) (guarded_of_lower
    (expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1/2 by norm_num))
    (.of_forall fun _ _ => glue_denom_bound _))

/-- Angular oscillations allow arbitrary offsets and eventually bounded frequencies. -/
theorem controlled_sin_cos_affine {M : ℝ} (a b : ι → ℝ) (ha : ∀ᶠ t in L, |a t| ≤ M) :
    Controlled L (fun t p => Real.sin (a t * p.2 + b t)) ∧
    Controlled L (fun t p => Real.cos (a t * p.2 + b t)) := by
  have h := ha.mono fun t ht =>
    control_sin_cos_affine (a t) (b t) (ht.trans (le_abs_self M))
      (le_max_left 1 (2*|M|)) (le_max_right _ _)
  have hA : 0 ≤ max 1 (2*|M|) := zero_le_one.trans (le_max_left _ _)
  have hC : 0 ≤ 1 + 2*|M| := by positivity
  exact ⟨⟨_, _, hA, hC, h.mono fun _ ht => ht.1⟩, ⟨_, _, hA, hC, h.mono fun _ ht => ht.2⟩⟩

/-- The same conclusion holds for affine radial phases. -/
theorem controlled_sin_cos_radial {M : ℝ} (a b : ι → ℝ) (ha : ∀ᶠ t in L, |a t| ≤ M) :
    Controlled L (fun t p => Real.sin (a t * p.1 + b t)) ∧
    Controlled L (fun t p => Real.cos (a t * p.1 + b t)) := by
  let A := max 1 (2*|M|)
  have hA : 1 ≤ A := le_max_left _ _
  have hC : 0 ≤ 1 + 2*|M| := by positivity
  have h : ∀ᶠ t in L,
      Control A (1 + 2*|M|) (fun p => Real.sin (a t * p.1 + b t)) ∧
      Control A (1 + 2*|M|) (fun p => Real.cos (a t * p.1 + b t)) := by
    filter_upwards [ha] with t ht
    refine control_sin_cos_of_positive_orders ((contDiff_const.mul contDiff_fst).add
      contDiff_const) hA (abs_nonneg _) (le_max_right _ _) ?_
    intro l hl p
    cases l with
    | nil => contradiction
    | cons i l =>
      have hd : diff i (fun p => a t * p.1 + b t) = (fun _ => a t * (dir i).1) := by
        funext q
        have hq : HasFDerivAt (fun x : Plane => a t * x.1 + b t)
            (a t • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
          (hasFDerivAt_fst.const_mul (a t)).add_const (b t)
        rw [diff, hq.fderiv]
        rfl
      rw [pd_cons, hd]
      by_cases he : l = []
      · rw [he, pd_nil]
        have h₁ : |a t * (dir i).1| ≤ |M| := by
          cases i <;> simp [dir, ht.trans (le_abs_self M)]
        refine h₁.trans (le_mul_of_one_le_right (abs_nonneg _) ?_)
        exact Real.one_le_exp (mul_nonneg (zero_le_one.trans hA) (sq_nonneg _))
      · rw [pd_const _ he, Pi.zero_apply, abs_zero]
        exact mul_nonneg (abs_nonneg _) (wt_pos _ _).le
  exact ⟨⟨_, _, zero_le_one.trans hA, hC, h.mono fun _ ht => ht.1⟩,
    ⟨_, _, zero_le_one.trans hA, hC, h.mono fun _ ht => ht.2⟩⟩

end HyperbolicSpace.Annulus
