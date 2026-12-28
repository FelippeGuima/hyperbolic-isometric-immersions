import HyperbolicPlane.NormalRotation

/-! Angular analyticity of the first parameter variation of the phase in Lemma 5.2. -/

noncomputable section
open Set Function Real Filter Metric MeasureTheory
open scoped ContDiff Topology Interval
namespace HyperbolicPlane.Profiles

open private density_param_smooth
  angleLift_param_smooth from HyperbolicPlane.AngleParam

private abbrev Params := ℝ × V 2

/-- A primitive of a real restriction of an entire function is real analytic. -/
private theorem analytic_integral_of_entire {d : ℝ → ℝ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hr : ∀ t : ℝ, f t = (d t : ℂ)) (x : ℝ) :
    AnalyticAt ℝ (fun y => ∫ u in (0:ℝ)..y, d u) x := by
  have hd : Continuous d := by
    have he : d = fun u : ℝ => (f u).re := funext fun u => by rw [hr]; rfl
    rw [he]
    exact Complex.continuous_re.comp (hf.continuous.comp Complex.continuous_ofReal)
  let R := |x| + 1
  let U := ball (0 : ℂ) R
  obtain ⟨g,hg⟩ := (hf.differentiableOn (s := U)).isExactOn_ball
  have hU (t : ℝ) (ht : |t| < R) : (t : ℂ) ∈ U := by simpa [U, Metric.mem_ball] using ht
  have hx : |x| < R := by dsimp [R]; linarith
  have han : AnalyticAt ℂ g (x : ℂ) := by
    have h : DifferentiableOn ℂ g U := fun z hz => (hg z hz).differentiableAt.differentiableWithinAt
    exact h.analyticAt (isOpen_ball.mem_nhds (hU x hx))
  apply (han.re_ofReal.sub (analyticAt_const (v := (g 0).re))).congr
  filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_abs continuous_const) hx] with y hy
  have hi : ∀ t ∈ uIcc 0 y, HasDerivAt (fun t : ℝ => g t) ((d t : ℝ) : ℂ) t := by
    intro t ht
    have hh : |t| < R := by
      change |y| < R at hy
      rcases mem_uIcc.mp ht with ht | ht
      · rw [abs_of_nonneg ht.1]
        exact ht.2.trans_lt ((le_abs_self _).trans_lt hy)
      · rw [abs_of_nonpos ht.2]
        exact (neg_le_neg ht.1).trans_lt ((neg_le_abs _).trans_lt hy)
    rw [← hr]
    exact (hg t (hU t hh)).comp_ofReal
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hi
    ((Complex.continuous_ofReal.comp hd).intervalIntegrable _ _)
  rw [intervalIntegral.integral_ofReal] at h
  exact (congrArg Complex.re h).symm

private def weight (A : ℝ) (p : Params × ℝ) := exp (dot p.1.2 (template A p.1.1 p.2))

private theorem weight_smooth (A : ℝ) : ContDiff ℝ ∞ (weight A) := by
  unfold weight
  simp [template, dot, Fin.sum_univ_two]
  fun_prop

private def mass (A : ℝ) (q : Params) := mean (fun u => weight A (q,u))
private theorem mass_smooth (A : ℝ) : ContDiff ℝ ∞ (mass A) := mean_param_smooth (weight_smooth A)

private def line (q v : Params) (t : ℝ) : Params := q + t • v

private theorem line_hasDerivAt (q v : Params) : HasDerivAt (line q v) v 0 := by
  unfold line
  simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add q

set_option maxHeartbeats 700000 in
/-- Along the parameter line, the quotient rule gives the angular variation of the
normalized density. The mass and its first variation are constants in the angle, so
the same finite expression in the complex angle is entire. -/
private theorem density_variation_entire (A : ℝ) (q v : Params) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ u : ℝ,
      f u = (partialParam (fun p : Params × ℝ => density A p.1.1 p.1.2 p.2) (q,u) v : ℂ) := by
  let α := fun z : ℂ => (A : ℂ) * ((1-(q.1:ℂ))*Complex.cos z + (q.1:ℂ)*Complex.cos (2*z))
  let β := fun z : ℂ => (A : ℂ) * ((-(v.1:ℂ))*Complex.cos z + (v.1:ℂ)*Complex.cos (2*z))
  let w := fun z : ℂ => Complex.exp ((q.2 0 : ℂ)*Complex.cos (α z) + (q.2 1 : ℂ)*Complex.sin (α z))
  let dw := fun z : ℂ => w z * (((v.2 0 : ℂ)*Complex.cos (α z) +
      (q.2 0 : ℂ)*(-Complex.sin (α z)*β z)) +
      ((v.2 1 : ℂ)*Complex.sin (α z) + (q.2 1 : ℂ)*(Complex.cos (α z)*β z)))
  let m := mass A q
  let dm := fderiv ℝ (mass A) q v
  refine ⟨fun z => (dw z * m - w z * dm) / (m : ℂ)^2, ?_, ?_⟩
  · dsimp only [dw,w,α,β]; fun_prop
  intro u
  have hl := line_hasDerivAt q v
  have hl0 : line q v 0 = q := by simp [line]
  have hs := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).comp_hasDerivAt_of_eq 0 hl hl0.symm
  have hc (i : Fin 2) := ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp q
    (hasFDerivAt_snd (𝕜 := ℝ) (p := q))).comp_hasDerivAt_of_eq 0 hl hl0.symm
  have ha := (((hs.const_sub 1).mul_const (cos u)).add (hs.mul_const (cos (2*u)))).const_mul A
  let b := A*((-v.1)*cos u+v.1*cos (2*u))
  have ha' : HasDerivAt (fun t => baseAngle A (line q v t).1 u) b 0 := ha
  have hw := (((hc 0).mul ha'.cos).add ((hc 1).mul ha'.sin)).exp
  have hm := ((mass_smooth A).differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl hl0.symm
  have hn := hw.div hm (by change mass A (line q v 0) ≠ 0; rw [hl0]; exact (partition_pos A q.1 q.2).ne')
  have ht := (((density_param_smooth A).differentiable (by simp) (q,u)).hasFDerivAt.comp q
    (hasFDerivAt_prodMk_left q u)).comp_hasDerivAt_of_eq 0 hl hl0.symm
  have he := hn.unique (show HasDerivAt _ (partialParam
      (fun p : Params × ℝ => density A p.1.1 p.1.2 p.2) (q,u) v) 0 from by
    convert ht using 1
    ext t
    simp [Function.comp_def, Pi.div_apply, density, mass, weight, dot, template, Fin.sum_univ_two, baseAngle])
  change _ = ((partialParam _ _ v : ℝ) : ℂ)
  rw [← he]
  simp [dw, w, α, β, b, baseAngle, hl0, dm, m, Complex.ofReal_cos,
    Complex.ofReal_sin, Complex.ofReal_exp, Function.comp_def]

private def liftFn (A : ℝ) (p : Params × ℝ) := angleLift A p.1.1 p.1.2 p.2
private def inverseFn (A : ℝ) (p : Params × ℝ) := invFun (angleLift A p.1.1 p.1.2) p.2

private theorem lift_variation_analytic (A : ℝ) (q v : Params) (x : ℝ) :
    AnalyticAt ℝ (fun u => partialParam (liftFn A) (q,u) v) x := by
  let d := fun p : Params × ℝ => density A p.1.1 p.1.2 p.2
  have hd : ContDiff ℝ ∞ d := density_param_smooth A
  obtain ⟨f,hf,hr⟩ := density_variation_entire A q v
  apply (analytic_integral_of_entire hf hr x).congr
  apply Eventually.of_forall
  intro u
  have hi := integral_param_hasFDeriv hd q 0 u
  have hl : HasFDerivAt (fun p : Params => liftFn A (p,u)) (partialParam (liftFn A) (q,u)) q :=
    HasFDerivAt.comp (g := liftFn A) (f := fun p : Params => (p,u)) q
      ((angleLift_param_smooth A).differentiable (by simp) (q,u)).hasFDerivAt
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) q u)
  have he := congrArg (fun L : Params →L[ℝ] ℝ => L v) (hl.unique hi)
  have hc : Continuous (fun z => partialParam d (q,z)) :=
    (partialParam_smooth hd).continuous.comp (continuous_const.prodMk continuous_id)
  exact (ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable 0 u) v).symm.trans he.symm

private theorem inv_angle_analytic (A : ℝ) (q : Params) (θ : ℝ) :
    AnalyticAt ℝ (fun z => inverseFn A (q,z)) θ := by
  let τ := angleLift A q.1 q.2
  let iso := (angleLift_strictMono A q.1 q.2).orderIsoOfSurjective _ (angleLift_bijective A q.1 q.2).2
  have hinv : invFun τ = iso.symm := by
    funext y
    apply (angleLift_bijective A q.1 q.2).1
    exact (rightInverse_invFun (angleLift_bijective A q.1 q.2).2 y).trans (iso.apply_symm_apply y).symm
  change AnalyticAt ℝ (invFun τ) θ
  rw [hinv]
  let h := iso.toHomeomorph.toOpenPartialHomeomorph
  apply h.analyticAt_symm (by simp [h]) (angleLift_analyticAt ..)
  exact ((angleLift_hasDerivAt ..).hasFDerivAt_equiv (density_pos ..).ne').fderiv

/-- Differentiate the identity relating the lift and its inverse. The vertical
derivative of the lift is its positive density, so the resulting quotient is analytic. -/
private theorem inverse_variation_analytic (A : ℝ) (q v : Params) (θ : ℝ) :
    AnalyticAt ℝ (fun z => partialParam (inverseFn A) (q,z) v) θ := by
  let I := fun z => inverseFn A (q,z)
  have hi : AnalyticAt ℝ I θ := inv_angle_analytic A q θ
  have hρ : AnalyticAt ℝ (density A q.1 q.2) (I θ) := by
    change AnalyticAt ℝ (fun z => exp (dot q.2 (template A q.1 z)) / mass A q) (I θ)
    apply AnalyticAt.fun_div _ analyticAt_const (partition_pos A q.1 q.2).ne'
    simp [dot, template, Fin.sum_univ_two]
    fun_prop
  apply (((lift_variation_analytic A q v _).comp hi).neg.div (hρ.comp hi)
    (density_pos A q.1 q.2 (I θ)).ne').congr
  apply Eventually.of_forall
  intro z
  let H := partialParam (inverseFn A) (q,z)
  let D := fderiv ℝ (liftFn A) (q,I z)
  have hL : HasFDerivAt (liftFn A) D (q,I z) :=
    ((angleLift_param_smooth A).differentiable (by simp) _).hasFDerivAt
  have hI : HasFDerivAt (fun p : Params => inverseFn A (p,z)) H q :=
    ((angleInverse_param_smooth A).differentiable (by simp) _).hasFDerivAt.comp q
      (hasFDerivAt_prodMk_left q z)
  have hchain := hL.comp q ((hasFDerivAt_id q).prodMk hI)
  have he : (fun p : Params => liftFn A (p,inverseFn A (p,z))) = fun _ => z :=
    funext fun p => rightInverse_invFun (angleLift_bijective A p.1 p.2).2 z
  change HasFDerivAt (fun p : Params => liftFn A (p,inverseFn A (p,z))) _ q at hchain
  rw [he] at hchain
  have hz : D (v,H v) = 0 := congrArg (fun L : Params →L[ℝ] ℝ => L v)
    (hchain.unique (hasFDerivAt_const z q))
  have hV := (hL.comp (I z) (hasFDerivAt_prodMk_right q (I z))).unique
    (angleLift_hasDerivAt A q.1 q.2 (I z)).hasFDerivAt
  have hv : D (0,H v) = H v * density A q.1 q.2 (I z) :=
    congrArg (fun L : ℝ →L[ℝ] ℝ => L (H v)) hV
  rw [show (v,H v) = (v,0) + (0,H v) by simp, map_add, hv] at hz
  symm
  change H v = -(D (v,0)) / density A q.1 q.2 (I z)
  apply (eq_div_iff (density_pos ..).ne').mpr
  linarith

private def freePhase (A : ℝ) (p : Params × ℝ) := baseAngle A p.1.1 (inverseFn A p)

private theorem free_variation_analytic (A : ℝ) (q v : Params) (θ : ℝ) :
    AnalyticAt ℝ (fun z => fderiv ℝ (fun p : Params => freePhase A (p,z)) q v) θ := by
  let B := fun p : ℝ × ℝ => baseAngle A p.1 p.2
  have hB (p : ℝ × ℝ) : AnalyticAt ℝ B p := by
    apply ContDiffAt.analyticAt
    dsimp [B,baseAngle]
    fun_prop
  let I := fun z => inverseFn A (q,z)
  have hI : AnalyticAt ℝ I θ := inv_angle_analytic A q θ
  have hargs : AnalyticAt ℝ (fun z => (q.1,I z)) θ := analyticAt_const.prod hI
  have ht : AnalyticAt ℝ (fun z => (v.1,partialParam (inverseFn A) (q,z) v)) θ :=
    analyticAt_const.prod (inverse_variation_analytic A q v θ)
  have hJ := ((hB (q.1,I θ)).fderiv.comp (f := fun z => (q.1,I z)) hargs).contDiffAt (n := ω)
  apply (hJ.clm_apply (ht.contDiffAt (n := ω))).analyticAt.congr
  apply Eventually.of_forall
  intro z
  have hu : HasFDerivAt (fun p : Params => inverseFn A (p,z)) (partialParam (inverseFn A) (q,z)) q :=
    HasFDerivAt.comp (g := inverseFn A) (f := fun p : Params => (p,z)) q
      ((angleInverse_param_smooth A).differentiable (by simp) (q,z)).hasFDerivAt
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) q z)
  have hc := (hB (q.1,I z)).differentiableAt.hasFDerivAt.comp q
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk hu)
  exact congrArg (fun L : Params →L[ℝ] ℝ => L v) hc.fderiv.symm

/-- Angular analyticity of the first parameter derivative, including at the boundary of the bias disk. -/
theorem profilePhase_param_deriv_analytic {A : ℝ} (hA : 4*π < A) (s : ℝ) (η : V 2)
    (hη : dot η η ≤ (1/4:ℝ)^2) (v : ℝ × V 2) (θ : ℝ) :
    AnalyticAt ℝ (fun z => fderiv ℝ (fun p : ℝ × V 2 => profilePhase A p.1 p.2 z) (s,η) v) θ := by
  let q := (s,η)
  let P := fun p : Params => (p.1,tilt A p.1 p.2)
  have hP : DifferentiableAt ℝ P q := differentiableAt_fst.prodMk
    ((tilt_smoothAt_all_switches hA q hη).differentiableAt (by simp))
  apply (free_variation_analytic A (P q) (fderiv ℝ P q v) θ).congr
  apply Eventually.of_forall
  intro z
  have hI := ((angleInverse_param_smooth A).differentiable (by simp) (P q,z)).comp (P q)
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) (P q) z).differentiableAt
  have hB : Differentiable ℝ (fun p : ℝ × ℝ => baseAngle A p.1 p.2) := by unfold baseAngle; fun_prop
  have hF : DifferentiableAt ℝ (fun p : Params => freePhase A (p,z)) (P q) :=
    (hB _).comp (P q) (differentiableAt_fst.prodMk hI)
  exact congrArg (fun L : Params →L[ℝ] ℝ => L v) (hF.hasFDerivAt.comp q hP.hasFDerivAt).fderiv.symm

/-- At every fixed time, the time derivative of the rotated phase is real analytic in angle. -/
theorem totalPhase_time_deriv_angle_analytic (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (t θ : ℝ) : AnalyticAt ℝ (fun z => deriv (fun u => totalPhase g u z) t) θ := by
  let q := fun u => (switching g.seed g.cell u,bias g u)
  let J := fun u : ℝ => (u,(0:ℝ))
  have hJ : ContDiff ℝ ∞ J := contDiff_id.prodMk contDiff_const
  have hs : ContDiff ℝ ∞ (switching g.seed g.cell) := ((switching_growth g.seed).smooth g.cell).comp hJ
  have he : ContDiff ℝ ∞ (bias g) := by
    have h := (((baseBias_growth g hg).rotate (-g.speed)).smooth g.cell).comp hJ
    simpa only [funext (bias_eq_rotate g)] using h
  have hq : DifferentiableAt ℝ q t := ((hs.prodMk he).differentiable (by simp) t)
  apply (analyticAt_const (v := g.speed) |>.add (profilePhase_param_deriv_analytic
    g.seed.amplitude_gt (q t).1 (q t).2 (hg.2.2.2.2 t).2 (deriv q t) θ)).congr
  apply Eventually.of_forall
  intro z
  have hd := (phase_param_smoothAt g.seed.amplitude_gt (q t,z) (hg.2.2.2.2 t).2).differentiableAt (by simp)
  have hf : DifferentiableAt ℝ (fun p : Params => profilePhase g.seed.amplitude p.1 p.2 z) (q t) :=
    hd.comp (g := phaseFn g.seed.amplitude) (f := fun p : Params => (p,z)) (q t)
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (q t) z).differentiableAt
  have h := hf.hasFDerivAt.comp_hasDerivAt t hq.hasDerivAt
  have hw : HasDerivAt (fun u : ℝ => g.speed*u) g.speed t := by simpa using (hasDerivAt_id t).const_mul g.speed
  exact (hw.add h).deriv.symm

/-- The analytic time derivative descends to the angular circle of period `2π`. -/
theorem totalPhase_time_deriv_periodic (g : Geometry) (t : ℝ) :
    Periodic (fun z => deriv (fun u => totalPhase g u z) t) (2*π) := by
  intro z
  apply congrArg (fun f : ℝ → ℝ => deriv f t)
  exact funext fun u => congrArg (g.speed*u + ·)
    (profilePhase_periodic g.seed.amplitude (switching g.seed g.cell u) (bias g u) z)

end HyperbolicPlane.Profiles
