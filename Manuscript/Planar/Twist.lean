import HyperbolicSpace.Definitions
import Manuscript.Planar.Projector
import Manuscript.Planar.RadiusWeights
import HyperbolicPlane.AngularFamilies

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The twist and uniform finite order of the leading angular curl, §5. -/

noncomputable section
open Set Real
open scoped ContDiff

namespace HyperbolicPlane.Profiles.Planar

open IndependentApproximation (ψ balanceRoot balanceRoot_contDiff balanceRoot_spec balanceWave
  balanceWave_pos ψ_periodic)

private def switchPair (s : Seed) (cell : Cell) (t : ℝ) : Plane :=
  (switching s cell t, deriv (switching s cell) t)

private def modulation (q : Plane) (θ : ℝ) : ℝ :=
  2 * (1 / (1 + (balanceRoot q.1 * balanceWave q.1 θ) ^ 2) *
    (deriv balanceRoot q.1 * balanceWave q.1 θ +
      balanceRoot q.1 * (-sin θ + sin (2*θ)))) * q.2

private def fastRate (s θ : ℝ) : ℝ :=
  2 * (1 / (1 + (balanceRoot s * balanceWave s θ) ^ 2) *
    (balanceRoot s * ((1 - s) * cos θ + s * (cos (2*θ) * 2))))

private def sliceRatio (Ω : ℝ) (q : Plane) (θ : ℝ) : ℝ :=
  -fastRate q.1 θ / (2 * (Ω + modulation q θ))

private def sliceCurl (Ω : ℝ) (q : Plane) :=
  leadingAngularCurl (sliceRatio Ω q) (fun _ => 0) 0

private theorem switch_smooth (s : Seed) (cell : Cell) : ContDiff ℝ ∞ (switching s cell) := by
  have h := ((switching_growth s).smooth cell).comp
    (show ContDiff ℝ ∞ (fun t : ℝ => (t,(0 : ℝ))) by fun_prop)
  exact h

/-- The zeroth and first strip estimates suffice. The compact set may also
contain values outside [0,1], since the canonical balance extends globally. -/
private theorem switchPair_compact (s : Seed) :
    ∃ K : Set Plane, IsCompact K ∧ ∀ cell t, belongs cell t → switchPair s cell t ∈ K := by
  obtain ⟨A,_,ha⟩ := (switching_growth s).jets []
  obtain ⟨B,_,hb⟩ := (switching_growth s).jets [0]
  refine ⟨Icc (-A) A ×ˢ Icc (-B) B, isCompact_Icc.prod isCompact_Icc, fun cell t ht => ?_⟩
  have h₀ := ha cell (t,0) ht
  have h₁ := hb cell (t,0) ht
  have hd := ((((switching_growth s).smooth cell).differentiable (by simp) (t,0)).hasFDerivAt
    ).comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0:ℝ)))
  have he : deriv (switching s cell) t =
      dt (fun p : Plane => switching s cell p.1) (t,0) := hd.deriv
  simp only [orderedJet, Real.norm_eq_abs, zpow_zero, mul_one] at h₀ h₁
  exact ⟨abs_le.mp h₀, abs_le.mp (by rw [show (switchPair s cell t).2 =
    dt (fun p : Plane => switching s cell p.1) (t,0) from he]; exact h₁)⟩

private theorem modulation_smooth :
    ContDiff ℝ ∞ (fun p : Plane × ℝ => modulation p.1 p.2) := by
  have h := balanceRoot_contDiff
  have hd := (contDiff_infty_iff_deriv.mp h).2
  unfold modulation balanceWave
  fun_prop (disch := intros; positivity)

private theorem fastRate_smooth :
    ContDiff ℝ ∞ (fun p : Plane => fastRate p.1 p.2) := by
  have h := balanceRoot_contDiff
  unfold fastRate balanceWave
  fun_prop (disch := intros; positivity)

private theorem modulation_periodic (q : Plane) : Function.Periodic (modulation q) (2*π) := by
  intro θ
  simp only [modulation, balanceWave, sin_add_two_pi,
    show 2 * (θ + 2 * π) = 2 * θ + 2 * π + 2 * π by ring]

private theorem fastRate_periodic (s : ℝ) : Function.Periodic (fastRate s) (2*π) := by
  intro θ
  simp only [fastRate, balanceWave, sin_add_two_pi, cos_add_two_pi,
    show 2 * (θ + 2 * π) = 2 * θ + 2 * π + 2 * π by ring]

private theorem exists_speed (c : ℝ) (K : Set Plane) (hK : IsCompact K) :
    ∃ Ω > (0:ℝ), ∀ q ∈ K, ∀ θ, 3 / √(1-c^2) < Ω + modulation q θ := by
  obtain ⟨C,hC⟩ := (hK.prod (isCompact_Icc (a := (0:ℝ)) (b := 2*π))
    ).exists_bound_of_continuousOn modulation_smooth.continuous.continuousOn
  refine ⟨|C| + 1 + 3 / √(1-c^2), by positivity, fun q hq θ => ?_⟩
  obtain ⟨u,hu,he⟩ := (modulation_periodic q).exists_mem_Ico₀ two_pi_pos θ
  have hb : |modulation q u| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact hC (q,u) ⟨hq,hu.1,hu.2.le⟩
  rw [he]
  linarith [(abs_le.mp hb).1, le_abs_self C]

theorem radius_div_cosh_lower (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (t : ℝ) :
    √(1-g.c^2) ≤ radius g t / cosh t := by
  rw [le_div_iff₀ (cosh_pos t)]
  apply (sq_le_sq₀ (by positivity) (radius_pos hg t).le).mp
  rw [mul_pow, sq_sqrt (by nlinarith [hg.2.1,hg.2.2.1]), radius_eq hg,
    sq_sqrt (show 0 ≤ cosh t ^ 2 - g.c ^ 2 from
      (IndependentApproximation.seed_defect_pos hg.2.1 hg.2.2.1 t).le)]
  have h : 0 ≤ cosh t ^ 2 - 1 := by nlinarith [one_le_cosh t]
  nlinarith only [mul_nonneg (sq_nonneg g.c) h]

theorem phase_smooth (g : Geometry) : ContDiff ℝ ∞ (phase g) := by
  have hs := (switching_growth g.seed).smooth g.cell
  have hl := balanceRoot_contDiff
  have ha : ContDiff ℝ ∞ arctan := Real.contDiff_arctan
  unfold phase ψ
  fun_prop

private theorem angle_modulation (s θ : ℝ) :
    HasDerivAt (fun u => ψ balanceRoot u θ)
      (2 * (1 / (1 + (balanceRoot s * balanceWave s θ) ^ 2) *
        (deriv balanceRoot s * balanceWave s θ + balanceRoot s * (-sin θ + sin (2*θ))))) s := by
  have hi := hasDerivAt_id' s
  have hw := (((hasDerivAt_const s (1:ℝ)).sub hi).mul_const (sin θ)).add
    (hi.mul_const (sin (2*θ)))
  have h := (((balanceRoot_contDiff.differentiable (by simp) s).hasDerivAt.mul hw).arctan).const_mul 2
  simpa only [ψ, balanceWave, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, zero_sub, neg_mul,
    one_mul] using h

private theorem angle_fastRate (s θ : ℝ) : HasDerivAt (ψ balanceRoot s) (fastRate s θ) θ := by
  have hw := ((Real.hasDerivAt_sin θ).const_mul (1-s)).add
    ((((hasDerivAt_id' θ).const_mul 2).sin).const_mul s)
  have h := ((hw.const_mul (balanceRoot s)).arctan).const_mul 2
  simpa only [ψ, fastRate, balanceWave, Pi.add_apply, mul_one] using h

private theorem phase_dt (g : Geometry) (p : Plane) :
    dt (phase g) p = g.speed + modulation (switchPair g.seed g.cell p.1) p.2 := by
  have hd := ((phase_smooth g).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt
    p.1 ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hσ := ((switch_smooth g.seed g.cell).differentiable (by simp) p.1).hasDerivAt
  have h₁ := (angle_modulation _ p.2).comp p.1 hσ
  have h₂ := ((hasDerivAt_id' p.1).const_mul g.speed).add h₁
  rw [mul_one] at h₂
  exact hd.unique h₂

theorem phase_dx (g : Geometry) (p : Plane) :
    dx (phase g) p = deriv (ψ balanceRoot (switching g.seed g.cell p.1)) p.2 := by
  have hd := ((phase_smooth g).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt
    p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  have h := (angle_fastRate (switching g.seed g.cell p.1) p.2).differentiableAt.hasDerivAt
  exact hd.unique (h.const_add (g.speed*p.1))

private theorem angularRatio_eq (g : Geometry) (t : ℝ) :
    (fun z => angularRatio g (t,z)) = sliceRatio g.speed (switchPair g.seed g.cell t) := by
  funext z
  rw [angularRatio, phase_dt, phase_dx, (angle_fastRate _ _).deriv]
  rfl

private theorem limitingCurl_eq (g : Geometry) (t : ℝ) :
    limitingCurl g t = sliceCurl g.speed (switchPair g.seed g.cell t) := by
  funext θ
  simp only [limitingCurl, angularRatio_eq, congrFun (angularRatio_eq g t) θ, sliceCurl, leadingAngularCurl, zero_mul, add_zero]

private theorem sliceRatio_smoothAt {Ω : ℝ} {q : Plane} {θ : ℝ}
    (hp : 0 < Ω + modulation q θ) :
    ContDiffAt ℝ ∞ (fun p : Plane × ℝ => sliceRatio Ω p.1 p.2) (q,θ) := by
  have hc := fastRate_smooth.comp (show ContDiff ℝ ∞ (fun p : Plane × ℝ => (p.1.1,p.2))
    by fun_prop)
  exact hc.neg.contDiffAt.div (contDiffAt_const.mul
    (contDiffAt_const.add modulation_smooth.contDiffAt)) (show 2 * (Ω + modulation q θ) ≠ 0 by
      positivity)

/-- At fixed switch data the two rates are rational expressions in trigonometric
functions. In particular, no analyticity of the amplitude as a function of s is needed. -/
private theorem sliceRatio_analytic {Ω : ℝ} {q : Plane}
    (hp : ∀ θ, 0 < Ω + modulation q θ) :
    AnalyticOnNhd ℝ (sliceRatio Ω q) univ := by
  intro θ _
  have hf : AnalyticAt ℝ (fastRate q.1) θ := by
    unfold fastRate balanceWave
    fun_prop (disch := positivity)
  have hm : AnalyticAt ℝ (modulation q) θ := by
    unfold modulation balanceWave
    fun_prop (disch := positivity)
  apply hf.neg.div (analyticAt_const.mul (analyticAt_const.add hm))
  have := hp θ
  change 2 * (Ω + modulation q θ) ≠ 0
  positivity

private theorem sliceRatio_alternatives {Ω : ℝ} {q : Plane}
    (hp : ∀ θ, 0 < Ω + modulation q θ) :
    (∃ θ, sliceRatio Ω q θ = 0) ∧ ∃ θ, sliceRatio Ω q θ ≠ 0 := by
  have hd : Differentiable ℝ (ψ balanceRoot q.1) :=
    fun θ => (angle_fastRate q.1 θ).differentiableAt
  constructor
  · have he : ψ balanceRoot q.1 0 = ψ balanceRoot q.1 (2*π) := by
      simpa using ((ψ_periodic balanceRoot q.1) 0).symm
    obtain ⟨θ,_,hz⟩ := exists_deriv_eq_zero two_pi_pos hd.continuous.continuousOn he
    rw [(angle_fastRate _ _).deriv] at hz
    exact ⟨θ, by simp [sliceRatio, hz]⟩
  · by_contra! hz
    have hder (θ : ℝ) : deriv (ψ balanceRoot q.1) θ = 0 := by
      rw [(angle_fastRate _ _).deriv]
      by_contra hne
      exact (div_ne_zero (neg_ne_zero.mpr hne) (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0)
        (hp θ).ne')) (hz θ)
    have hpos : 0 < ψ balanceRoot q.1 (π/3) := by
      change 0 < 2 * arctan (balanceRoot q.1 * balanceWave q.1 (π/3))
      exact mul_pos (by norm_num) (arctan_pos.mpr
        (mul_pos (balanceRoot_spec _).1 (balanceWave_pos _)))
    have he := is_const_of_deriv_eq_zero hd hder (π/3) 0
    rw [he] at hpos
    simp [ψ] at hpos

private theorem periodic_deriv {f : ℝ → ℝ} {h : ℝ} (hf : Function.Periodic f h) :
    Function.Periodic (deriv f) h := by
  intro z
  rw [← deriv_comp_add_const f h z, show (fun x => f (x+h)) = f from funext hf]

private theorem sliceCurl_jets_periodic (Ω : ℝ) (q : Plane) :
    Function.Periodic (fun θ j => iteratedDeriv j (sliceCurl Ω q) θ) (2*π) := by
  have hb : Function.Periodic (sliceRatio Ω q) (2*π) := by
    intro z
    simp only [sliceRatio, fastRate_periodic q.1 z, modulation_periodic q z]
  have ht : Function.Periodic (sliceCurl Ω q) (2*π) := by
    intro z
    simp only [sliceCurl, leadingAngularCurl, hb z, periodic_deriv hb z,
      periodic_deriv (periodic_deriv hb) z, zero_mul, add_zero]
  have hj (j : ℕ) : Function.Periodic (iteratedDeriv j (sliceCurl Ω q)) (2*π) := by
    induction j with
    | zero => exact ht
    | succ j ih => rw [iteratedDeriv_succ]; exact periodic_deriv ih
  exact fun z => funext fun j => hj j z

/-- Compactness only involves the switch, its first derivative, and one turn.
The same lower bound applies at arbitrary angles since every jet is periodic. -/
private theorem uniform_slice_order (K : Set Plane) (hK : IsCompact K) (Ω : ℝ)
    (hp : ∀ q ∈ K, ∀ θ, 0 < Ω + modulation q θ) :
    ∃ J : ℕ, ∃ η > (0 : ℝ), ∀ q ∈ K, ∀ θ,
      η ≤ ∑ j ∈ Finset.range (J+1), iteratedDeriv j (sliceCurl Ω q) θ ^ 2 := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let T := K × Icc (0:ℝ) (2*π)
  let Q := fun p : T => p.1.val
  let θ := fun p : T => p.2.val
  have hq : Continuous Q := continuous_subtype_val.comp continuous_fst
  have hθ : Continuous θ := continuous_subtype_val.comp continuous_snd
  have hb (p : T) := sliceRatio_analytic (hp _ p.1.property)
  have hu : AnalyticOnNhd ℝ (fun _ : ℝ => (0 : ℝ)) univ := fun _ _ => analyticAt_const
  have ha (p : T) : AnalyticOnNhd ℝ (sliceCurl Ω (Q p)) univ :=
    analyticOnNhd_leadingAngularCurl 0 (hb p) hu
  have hn (p : T) : ∃ z, sliceCurl Ω (Q p) z ≠ 0 := by
    obtain ⟨hz,hn⟩ := sliceRatio_alternatives (hp _ p.1.property)
    exact leadingAngularCurl_nonzero 0 (hb p) hu hz hn
  let a := fun j (p : T) => iteratedDeriv j (sliceCurl Ω (Q p)) (θ p)
  have hcont (j : ℕ) : Continuous (a j) :=
    leadingCurl_jet_continuous Q θ hq hθ (fun y => sliceRatio Ω y.1 y.2)
      (fun _ => 0) (fun _ => 0) (fun p z => sliceRatio_smoothAt (hp _ p.1.property z))
      (fun _ _ => contDiffAt_const) (fun _ => contDiffAt_const) j
  obtain ⟨J,η,hη,H⟩ := compact_finite_type a hcont
    (fun p => exists_iteratedDeriv_ne_zero (ha p) (hn p) (θ p))
  refine ⟨J,η,hη,fun q hq x => ?_⟩
  obtain ⟨z,hz,he⟩ := (sliceCurl_jets_periodic Ω q).exists_mem_Ico₀ two_pi_pos x
  have hj (j : ℕ) : iteratedDeriv j (sliceCurl Ω q) x =
      iteratedDeriv j (sliceCurl Ω q) z := congrFun he j
  simp_rw [hj]
  exact H (⟨q,hq⟩, ⟨z,hz.1,hz.2.le⟩)

/-- One choice of twist ensures both (iv-twist-bound) and a uniform finite
order for (iv-limit-curl), including both ends of every closed cell. -/
theorem exists_twist_finite_type (s : Seed) (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    ∃ Ω > (0 : ℝ), ∃ J : ℕ, ∃ η > (0 : ℝ), ∀ cell, ∀ p : Plane, belongs cell p.1 →
      let g : Geometry := ⟨s,Ω,c,normalFrame,cell⟩
      (radius g p.1 / cosh p.1) * dt (phase g) p > 3 ∧
      η ≤ ∑ j ∈ Finset.range (J+1), iteratedDeriv j (limitingCurl g p.1) p.2 ^ 2 := by
  obtain ⟨K,hK,hmem⟩ := switchPair_compact s
  obtain ⟨Ω,hΩ,hbound⟩ := exists_speed c K hK
  have hmin : 0 < √(1-c^2) := sqrt_pos.mpr (by nlinarith)
  have hpos : 0 < 3 / √(1-c^2) := by positivity
  obtain ⟨J,η,hη,hjet⟩ := uniform_slice_order K hK Ω (fun q hq θ => hpos.trans (hbound q hq θ))
  refine ⟨Ω,hΩ,J,η,hη,fun cell p hp => ?_⟩
  let g : Geometry := ⟨s,Ω,c,normalFrame,cell⟩
  have hg : Admissible g.seed g.speed g.c g.E := admissible s hΩ hc hc1
  have hm := hmem cell p.1 hp
  have hdt : 3 / √(1-c^2) < dt (phase g) p := by rw [phase_dt]; exact hbound _ hm p.2
  constructor
  · exact ((div_lt_iff₀' hmin).mp hdt).trans_le
      (mul_le_mul_of_nonneg_right (radius_div_cosh_lower g hg p.1) (hpos.trans hdt).le)
  · dsimp only
    rw [limitingCurl_eq]
    exact hjet _ hm p.2

end HyperbolicPlane.Profiles.Planar
