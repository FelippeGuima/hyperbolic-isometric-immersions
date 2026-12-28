import HyperbolicSpace.Families

/-!
# A bounded radial primitive

For the circular collars in §10 the velocity determines both real
coordinates by integration. We cut off the velocity outside a neighborhood
of the working interval. This keeps the primitive and its ordered
derivatives bounded on the whole coordinate plane.
-/

noncomputable section
open scoped ContDiff Interval
open Set Filter MeasureTheory

namespace HyperbolicSpace.Annulus

def window (U u : ℝ) :=
  Real.smoothTransition (u+2) * Real.smoothTransition (U+2-u)

def radial (U : ℝ) (f : ℝ → ℝ) (u : ℝ) :=
  ∫ v in (0:ℝ)..u, window U v * f v

variable {U u C : ℝ} {f : ℝ → ℝ}

theorem window_smooth (U : ℝ) : ContDiff ℝ ∞ (window U) := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact (hs.comp (contDiff_id.add contDiff_const)).mul
    (hs.comp (contDiff_const.sub contDiff_id))

theorem window_nonneg (U u : ℝ) : 0 ≤ window U u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem window_le_one (U u : ℝ) : window U u ≤ 1 :=
  (mul_le_of_le_one_right (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)

theorem window_one (hu : u ∈ Icc (-1) (U+1)) : window U u = 1 := by
  rw [window, Real.smoothTransition.one_of_one_le (by linarith [hu.1] : 1 ≤ u+2),
    Real.smoothTransition.one_of_one_le (by linarith [hu.2] : 1 ≤ U+2-u), one_mul]

theorem window_zero_left (hu : u ≤ -2) (U : ℝ) : window U u = 0 := by
  rw [window, Real.smoothTransition.zero_of_nonpos (by linarith : u+2 ≤ 0), zero_mul]

theorem window_zero_right (hu : U+2 ≤ u) : window U u = 0 := by
  rw [window, Real.smoothTransition.zero_of_nonpos (by linarith : U+2-u ≤ 0), mul_zero]

@[simp] theorem radial_zero (U : ℝ) (f : ℝ → ℝ) : radial U f 0 = 0 := by
  simp [radial]

theorem radial_hasDerivAt (U : ℝ) (hf : Continuous f) (u : ℝ) :
    HasDerivAt (radial U f) (window U u * f u) u := by
  have hc := (window_smooth U).continuous.mul hf
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem radial_hasDerivAt_of_mem (hf : Continuous f) (hu : u ∈ Icc (-1) (U+1)) :
    HasDerivAt (radial U f) (f u) u := by
  simpa only [window_one hu, one_mul] using radial_hasDerivAt U hf u

theorem radial_deriv (hf : Continuous f) (hu : u ∈ Icc (-1) (U+1)) :
    deriv (radial U f) u = f u :=
  (radial_hasDerivAt_of_mem hf hu).deriv

theorem radial_smooth (U : ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (radial U f) := by
  have hd := radial_hasDerivAt U hf.continuous
  refine contDiff_infty_iff_deriv.mpr ⟨fun u => (hd u).differentiableAt, ?_⟩
  rw [show deriv (radial U f) = fun u => window U u * f u from
    funext (fun u => (hd u).deriv)]
  exact (window_smooth U).mul hf

/-- The window is supported on an interval of length U+4. Cutting the
integrand down to the unoriented interval between 0 and u also covers
negative values of u and endpoints outside the support. -/
theorem radial_abs_le (hU : 0 ≤ U) (hf : ∀ v, |f v| ≤ C) (u : ℝ) :
    |radial U f u| ≤ (U+4)*C := by
  let g := (Ι (0:ℝ) u).indicator (fun v => window U v * f v)
  have hs : Function.support g ⊆ Ioc (-2) (U+2) := by
    intro v hv
    change g v ≠ 0 at hv
    by_contra h
    have hz : window U v = 0 := by
      by_cases hl : -2 < v
      · exact window_zero_right (le_of_not_ge (fun hr => h ⟨hl,hr⟩))
      · exact window_zero_left (le_of_not_gt hl) U
    simp [g, hz] at hv
  have hb (v : ℝ) : ‖g v‖ ≤ C := by
    rw [Real.norm_eq_abs]
    by_cases hv : v ∈ Ι (0:ℝ) u
    · rw [show g v = _ from Set.indicator_of_mem hv _, abs_mul, abs_of_nonneg (window_nonneg U v)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (window_le_one U v)).trans (hf v)
    · rw [show g v = 0 from Set.indicator_of_notMem hv _, abs_zero]
      exact (abs_nonneg _).trans (hf v)
  rw [radial, ← Real.norm_eq_abs, intervalIntegral.norm_intervalIntegral_eq,
    ← integral_indicator measurableSet_uIoc, ← intervalIntegral.integral_eq_integral_of_support_subset hs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun v _ => hb v)).trans ?_
  rw [abs_of_nonneg (by linarith : 0 ≤ U+2-(-2))]
  exact le_of_eq (by ring)

theorem smooth_of_fst (hf : ContDiff ℝ ∞ (fun p : Plane => f p.1)) : ContDiff ℝ ∞ f :=
  hf.comp (contDiff_id.prodMk (contDiff_const (c := (0:ℝ))))

theorem diff_radial (U : ℝ) (hf : Continuous f) (i : Bool) :
    diff i (fun p => radial U f p.1) =
      fun p => (window U p.1 * f p.1) * (dir i).1 := by
  funext p
  have h := (radial_hasDerivAt U hf p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  change fderiv ℝ (radial U f ∘ Prod.fst) p (dir i) = _
  rw [h.fderiv]
  rfl

section Families

variable {ι : Type} {L : Filter ι}

theorem controlled_window (L : Filter ι) (U : ι → ℝ) :
    Controlled L (fun t p => window (U t) p.1) := by
  have h := controlled_transition (L := L) (fun _ => 1) (fun _ => 2)
    (.of_forall fun _ => by norm_num)
  have k := controlled_transition (L := L) (fun _ => -1) (fun t => U t+2)
    (.of_forall fun _ => by norm_num)
  apply (h.mul k).congr
  apply Eventually.of_forall
  intro t
  funext p
  simp [window, sub_eq_neg_add]

theorem Controlled.smooth_fst {f : ι → ℝ → ℝ}
    (hf : Controlled L (fun t p => f t p.1)) : ∀ᶠ t in L, ContDiff ℝ ∞ (f t) :=
  hf.smooth.mono fun _ ht => smooth_of_fst ht

/-- A uniform bound on the values is sufficient. Every nonempty word
starts with either a radial derivative, giving the integrand, or an
angular derivative, giving zero. Thus the window width may vary. -/
theorem controlled_radial {U : ι → ℝ} {f : ι → ℝ → ℝ}
    (hf : Controlled L (fun t p => f t p.1)) {M : ℝ}
    (hb : ∀ᶠ t in L, ∀ u, |radial (U t) (f t) u| ≤ M) :
    Controlled L (fun t p => radial (U t) (f t) p.1) := by
  obtain ⟨A,C,hA,hC,h⟩ := (controlled_window L U).mul hf
  refine ⟨A, |M|+C, hA, by positivity, ?_⟩
  filter_upwards [h, hb, hf.smooth_fst] with t ht hbt hs
  refine ⟨by positivity, (radial_smooth (U t) hs).comp contDiff_fst, ?_⟩
  intro l p
  cases l with
  | nil =>
    simpa only [pd_nil, List.length_nil, wt_zero, mul_one] using
      (hbt p.1).trans ((le_abs_self M).trans (le_add_of_nonneg_right hC))
  | cons i l =>
    rw [pd_cons, diff_radial _ hs.continuous]
    cases i with
    | false =>
      simp only [dir, Bool.false_eq_true, if_false, mul_one, List.length_cons]
      refine (ht.bound l p).trans (mul_le_mul (le_add_of_nonneg_left (abs_nonneg M)) ?_
        (wt_pos _ _).le (by positivity))
      apply Real.exp_monotone
      apply mul_le_mul_of_nonneg_left _ hA
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ l.length) 2
    | true =>
      simp only [dir, if_true, mul_zero]
      rw [show (fun _ : Plane => (0:ℝ)) = (0 : Scalar) from rfl, pd_zero,
        Pi.zero_apply, abs_zero]
      exact mul_nonneg (by positivity) (wt_pos _ _).le

end Families
end HyperbolicSpace.Annulus
