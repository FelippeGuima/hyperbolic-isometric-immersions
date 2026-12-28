import Mathlib

/-! Analytic nonflatness and compactness in the proof of Lemma 5.2. -/

open Set Filter
open scoped BigOperators Topology

namespace HyperbolicPlane

/-- The reciprocal first integral on a nonzero arc cannot reach a zero of b.
Clearing denominators gives a homogeneous scalar ODE for b. Continuity extends
this equation to both endpoints, where uniqueness applies with zero initial data. -/
theorem reciprocal_ode_impossible {b k : ℝ → ℝ} {s t C : ℝ} (hst : s < t)
    (hb : ContDiff ℝ 1 b) (hk : ContinuousOn k (Icc s t)) (hz : b s = 0)
    (hn : ∀ x ∈ Ioo s t, b x ≠ 0) :
    ¬ ∀ x ∈ Ioo s t, deriv (fun y => (b y)⁻¹) x + k x * (b x)⁻¹ = C := by
  intro hode
  have hd := hb.differentiable (by norm_num)
  let v : ℝ → ℝ := fun x => k x - C * b x
  have hv : ContinuousOn v (Icc s t) := hk.sub (continuousOn_const.mul hb.continuous.continuousOn)
  have heq : EqOn (deriv b) (fun x => v x * b x) (Ioo s t) := by
    intro x hx
    have hxne := hn x hx
    have h := hode x hx
    rw [deriv_fun_inv'' (hd x) hxne] at h
    field_simp [hxne] at h
    dsimp [v]
    linarith only [h]
  have heqClosed := heq.of_subset_closure hb.continuous_deriv_one.continuousOn
    (hv.mul hb.continuous.continuousOn) Ioo_subset_Icc_self (by rw [closure_Ioo hst.ne])
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image hv.norm
  have hbound (x : ℝ) (hx : x ∈ Ico s t) : ‖deriv b x‖ ≤ K * ‖b x‖ := by
    have hx' := Ico_subset_Icc_self hx
    rw [heqClosed hx', norm_mul]
    exact mul_le_mul_of_nonneg_right (hK (mem_image_of_mem _ hx')) (norm_nonneg _)
  have hall := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hb.continuous.continuousOn
    (fun x _ => (hd x).hasDerivAt.hasDerivWithinAt) hz hbound
  obtain ⟨x, hsx, hxt⟩ := exists_between hst
  exact hn x ⟨hsx, hxt⟩ (hall x ⟨hsx.le, hxt.le⟩)

/-- The polynomial extension of the limiting curl in the second line of (5.10). -/
noncomputable def leadingAngularCurl (b u : ℝ → ℝ) (κ : ℝ) (x : ℝ) : ℝ :=
  b x * (2 * deriv b x ^ 2 - b x * deriv (deriv b) x) +
    κ * b x ^ 2 * (b x * deriv u x - u x * deriv b x)

/-- Off the zeros of b the polynomial curl is b⁴ times the derivative of
the prospective first integral (1/b)' + κu/b. -/
theorem leadingAngularCurl_eq {b u : ℝ → ℝ} {κ x : ℝ}
    (hb : AnalyticOnNhd ℝ b univ) (hu : AnalyticAt ℝ u x) (hn : b x ≠ 0) :
    leadingAngularCurl b u κ x = b x ^ 4 *
      deriv (fun y => deriv (fun z => (b z)⁻¹) y + κ * (u y / b y)) x := by
  have hdb := (hb x (mem_univ x)).differentiableAt.hasDerivAt
  have hddb := (hb x (mem_univ x)).deriv.differentiableAt.hasDerivAt
  have hdu := hu.differentiableAt.hasDerivAt
  have hd := ((hddb.neg.div (hdb.pow 2) (pow_ne_zero 2 hn)).add
    ((hdu.div hdb hn).const_mul κ)).deriv
  have heq : (fun y => deriv (fun z => (b z)⁻¹) y + κ * (u y / b y)) =ᶠ[𝓝 x]
      (fun y => -deriv b y / (b y ^ 2) + κ * (u y / b y)) := by
    filter_upwards [(hb x (mem_univ x)).continuousAt.eventually_ne hn] with y hy
    rw [deriv_fun_inv'' (hb y (mem_univ y)).differentiableAt hy]
  rw [heq.deriv_eq]
  change leadingAngularCurl b u κ x = b x ^ 4 *
    deriv (-deriv b / b ^ 2 + fun y => κ * (u / b) y) x
  rw [hd]
  simp only [Pi.pow_apply, Pi.neg_apply]
  unfold leadingAngularCurl
  field_simp [hn]
  ring

/-- A nonzero analytic angular slice, written in its real lift, has a nonzero
derivative of finite order at every angle. Order zero means the value itself. -/
theorem exists_iteratedDeriv_ne_zero {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (hn : ∃ y, f y ≠ 0) (x : ℝ) : ∃ j : ℕ, iteratedDeriv j f x ≠ 0 := by
  by_contra! hflat
  have hseries := (hf x (mem_univ x)).hasFPowerSeriesAt
  have hzero : HasFPowerSeriesAt f (0 : FormalMultilinearSeries ℝ ℝ ℝ) x := by
    have hcoeff : (fun n => iteratedDeriv n f x / n.factorial) = (0 : ℕ → ℝ) :=
      funext fun n => by simp [hflat]
    simpa only [hcoeff, FormalMultilinearSeries.ofScalars_series_eq_zero_of_scalar_zero]
      using hseries
  have hident := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ x) hzero.eventually_eq_zero
  obtain ⟨y, hy⟩ := hn
  exact hy (hident (mem_univ y))

/-- Each nontrivial analytic b with a zero forces the polynomial leading curl
to be nonzero somewhere, for every analytic u and each angularly constant κ. -/
theorem leadingAngularCurl_nonzero {b u : ℝ → ℝ} (κ : ℝ)
    (hb : AnalyticOnNhd ℝ b univ) (hu : AnalyticOnNhd ℝ u univ)
    (hz : ∃ s, b s = 0) (hn : ∃ y, b y ≠ 0) :
    ∃ x, leadingAngularCurl b u κ x ≠ 0 := by
  by_contra! hzero
  obtain ⟨s, hs⟩ := hz
  obtain ⟨y, hy⟩ := hn
  have hpunct : ∀ᶠ x in 𝓝[≠] s, b x ≠ 0 := by
    apply (hb s (mem_univ s)).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro hloc
    exact hy (hb.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ s) hloc (mem_univ y))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hpunct
  have hst : s < s + r := by linarith
  have hne (x : ℝ) (hx : x ∈ Ioo s (s + r)) : b x ≠ 0 := by
    apply hball
    refine ⟨?_, hx.1.ne'⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
    linarith [hx.2]
  let H : ℝ → ℝ := fun x => deriv (fun z => (b z)⁻¹) x + κ * (u x / b x)
  have hdiff : DifferentiableOn ℝ H (Ioo s (s + r)) := by
    intro x hx
    have hbx := hb x (mem_univ x)
    have huz := hu x (mem_univ x)
    exact (((hbx.fun_inv (hne x hx)).deriv.fun_add
      (analyticAt_const.fun_mul (huz.div hbx (hne x hx)))).differentiableAt).differentiableWithinAt
  have hstationary : EqOn (deriv H) 0 (Ioo s (s + r)) := by
    intro x hx
    have h := hzero x
    rw [leadingAngularCurl_eq hb (hu x (mem_univ x)) (hne x hx)] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (hne x hx))
  obtain ⟨C, hC⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff hstationary
  apply reciprocal_ode_impossible (k := fun x => κ * u x) (C := C) hst hb.contDiff
    (continuousOn_const.mul (fun x _ => (hu x (mem_univ x)).continuousAt.continuousWithinAt)) hs hne
  intro x hx
  simpa [H, div_eq_mul_inv, mul_assoc] using hC x hx

/-- The extended polynomial expression is analytic even at the angular zeros of b. -/
theorem analyticOnNhd_leadingAngularCurl {b u : ℝ → ℝ} (κ : ℝ)
    (hb : AnalyticOnNhd ℝ b univ) (hu : AnalyticOnNhd ℝ u univ) :
    AnalyticOnNhd ℝ (leadingAngularCurl b u κ) univ := by
  intro x hx
  have hbx := hb x hx
  have hux := hu x hx
  have hdb := hbx.deriv
  have hddb := hdb.deriv
  have hdu := hux.deriv
  unfold leadingAngularCurl
  fun_prop

/-- On a compact parameter space, pointwise nonvanishing at some order gives a
uniform positive lower bound for the sum of squares through a common order. -/
theorem compact_finite_type {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (a : ℕ → P → ℝ) (hcont : ∀ j, Continuous (a j)) (hn : ∀ p, ∃ j, a j p ≠ 0) :
    ∃ J : ℕ, ∃ η > (0 : ℝ), ∀ p, η ≤ ∑ j ∈ Finset.range (J + 1), a j p ^ 2 := by
  classical
  let U (j : ℕ) : Set P := {p | a j p ≠ 0}
  have hcover : (univ : Set P) ⊆ ⋃ j, U j := fun p _ => mem_iUnion.mpr (hn p)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U
    (fun j => isOpen_ne_fun (hcont j) continuous_const) hcover
  let J := s.sup id
  have hpos (p : P) : 0 < ∑ j ∈ Finset.range (J + 1), a j p ^ 2 := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hs (mem_univ p))
    obtain ⟨hjs, hjp⟩ := mem_iUnion.mp hj
    have hjJ : j ≤ J := Finset.le_sup (f := id) hjs
    exact Finset.sum_pos' (fun k _ => sq_nonneg (a k p))
      ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjJ), sq_pos_of_ne_zero hjp⟩
  have hsum : Continuous (fun p => ∑ j ∈ Finset.range (J + 1), a j p ^ 2) :=
    continuous_finset_sum _ (fun j _ => (hcont j).pow 2)
  obtain ⟨η, hη, hbound⟩ := isCompact_univ.exists_forall_le' hsum.continuousOn
    (fun p _ => hpos p)
  exact ⟨J, η, hη, fun p => hbound p (mem_univ p)⟩

/-- A single perturbation radius works for every coefficient vector whose sum
of squares is at least η. This also applies to points in varying parameter domains. -/
theorem finite_type_perturbation (J : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ a b : ℕ → ℝ,
      η ≤ ∑ j ∈ Finset.range (J + 1), a j ^ 2 →
      (∀ j ≤ J, |a j - b j| < δ) →
      η / 4 ≤ ∑ j ∈ Finset.range (J + 1), b j ^ 2 := by
  let C : ℝ := η / (4 * (J + 1 : ℕ))
  have hden : 0 < (4 * ((J + 1 : ℕ) : ℝ)) := by positivity
  have hC : 0 < C := div_pos hη hden
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  intro a b hbound hclose
  have hterm (j : ℕ) (hj : j ∈ Finset.range (J + 1)) :
      a j ^ 2 ≤ 2 * b j ^ 2 + 2 * C := by
    have habs := hclose j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    have hsquare := sq_lt_sq' (abs_lt.mp habs).1 (abs_lt.mp habs).2
    rw [Real.sq_sqrt hC.le] at hsquare
    nlinarith [sq_nonneg (a j - 2 * b j)]
  have htot := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at htot
  have hscale : ((J + 1 : ℕ) : ℝ) * (2 * C) = η / 2 := by
    dsimp [C]
    field_simp
    ring
  rw [hscale] at htot
  linarith

/-- The uniform degree and perturbation radius for an analytic angular family.
A parameter includes the evaluation angle, and may range over a compact closure
of the leading data. -/
theorem compact_angular_finite_type {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (f : P → ℝ → ℝ) (θ : P → ℝ) (ha : ∀ p, AnalyticOnNhd ℝ (f p) univ)
    (hn : ∀ p, ∃ y, f p y ≠ 0)
    (hc : ∀ j, Continuous (fun p => iteratedDeriv j (f p) (θ p))) :
    ∃ J : ℕ, ∃ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (p : P) (b : ℕ → ℝ),
      (∀ j ≤ J, |iteratedDeriv j (f p) (θ p) - b j| < δ) →
      η ≤ ∑ j ∈ Finset.range (J + 1), b j ^ 2 := by
  obtain ⟨J, η, hη, hbound⟩ := compact_finite_type _ hc
    (fun p => exists_iteratedDeriv_ne_zero (ha p) (hn p) (θ p))
  obtain ⟨δ, hδ, hperturb⟩ := finite_type_perturbation J hη
  exact ⟨J, η / 4, by positivity, δ, hδ, fun p b => hperturb _ b (hbound p)⟩

/-- The finite-type conclusion for the explicit polynomial (5.10) and any
sufficiently close finite angular jet, uniformly over the compact leading data. -/
theorem compact_leadingAngularCurl {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (b u : P → ℝ → ℝ) (κ θ : P → ℝ)
    (hb : ∀ p, AnalyticOnNhd ℝ (b p) univ) (hu : ∀ p, AnalyticOnNhd ℝ (u p) univ)
    (hz : ∀ p, ∃ x, b p x = 0) (hn : ∀ p, ∃ x, b p x ≠ 0)
    (hc : ∀ j, Continuous (fun p => iteratedDeriv j (leadingAngularCurl (b p) (u p) (κ p)) (θ p))) :
    ∃ J : ℕ, ∃ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (p : P) (v : ℕ → ℝ),
      (∀ j ≤ J, |iteratedDeriv j (leadingAngularCurl (b p) (u p) (κ p)) (θ p) - v j| < δ) →
      η ≤ ∑ j ∈ Finset.range (J + 1), v j ^ 2 :=
  compact_angular_finite_type _ θ
    (fun p => analyticOnNhd_leadingAngularCurl (κ p) (hb p) (hu p))
    (fun p => leadingAngularCurl_nonzero (κ p) (hb p) (hu p) (hz p) (hn p)) hc

/-- Uniform convergence of the finite family yields an eventual positive bound.
The approximation index may be taken along any filter. -/
theorem eventually_finite_type {P I : Type*} {l : Filter I} {a : ℕ → P → ℝ}
    {b : I → ℕ → P → ℝ} {J : ℕ} {η : ℝ} (hη : 0 < η)
    (hbound : ∀ p, η ≤ ∑ j ∈ Finset.range (J + 1), a j p ^ 2)
    (happrox : ∀ j ≤ J, TendstoUniformly (fun n => b n j) (a j) l) :
    ∀ᶠ n in l, ∀ p, η / 4 ≤ ∑ j ∈ Finset.range (J + 1), b n j p ^ 2 := by
  obtain ⟨δ, hδ, hperturb⟩ := finite_type_perturbation J hη
  have hall : ∀ᶠ n in l, ∀ j ∈ Finset.range (J + 1), ∀ p, dist (a j p) (b n j p) < δ :=
    (eventually_all_finset _).mpr fun j hj =>
      Metric.tendstoUniformly_iff.mp (happrox j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
        _ hδ
  filter_upwards [hall] with n hn
  intro p
  apply hperturb _ _ (hbound p)
  intro j hj
  exact hn j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) p

end HyperbolicPlane
