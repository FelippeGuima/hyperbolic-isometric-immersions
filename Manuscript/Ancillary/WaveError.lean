import HyperbolicSpace.Definitions
import Manuscript.Ancillary.FirstWave

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! §3. The metric after the first wave, including endpoint derivatives,
and the mixed entry contributed by the second wave. -/
noncomputable section
open Set
open scoped ContDiff RealInnerProductSpace
namespace IndependentApproximation

variable {c Ω : ℝ} {χ lam : ℝ → ℝ} {L N : ℕ} {P : Expansion} {b : Strip} {t : ℝ}

theorem onStrip_uniqueDiff (ht : onStrip b t) :
    UniqueDiffWithinAt ℝ {r : ℝ | onStrip b r} t := by
  have hw : 0 < h₀ := HyperbolicPlane.Profiles.width_pos
  cases b with
  | none =>
    exact ((uniqueDiffOn_Icc (neg_lt_self hw)) t (abs_le.mp ht)).mono
      fun _ hr => abs_le.mpr hr
  | some n =>
    let lo := ((n:ℝ)+1)*h₀
    let hi := ((n:ℝ)+2)*h₀
    have hp : 0 ≤ lo := by unfold lo; positivity
    have he : lo < hi := by unfold lo hi; nlinarith
    change lo ≤ |t| ∧ |t| ≤ hi at ht
    rcases le_total 0 t with ht₀ | ht₀
    · rw [abs_of_nonneg ht₀] at ht
      refine ((uniqueDiffOn_Icc he) t ht).mono ?_
      intro r hr
      change lo ≤ |r| ∧ |r| ≤ hi
      rwa [abs_of_nonneg (hp.trans hr.1)]
    · rw [abs_of_nonpos ht₀] at ht
      have ht' : t ∈ Icc (-hi) (-lo) := ⟨neg_le.mp ht.2, le_neg.mp ht.1⟩
      refine ((uniqueDiffOn_Icc (neg_lt_neg he)) t ht').mono ?_
      intro r hr
      change lo ≤ |r| ∧ |r| ≤ hi
      rw [abs_of_nonpos (hr.2.trans (neg_nonpos.mpr hp))]
      exact ⟨le_neg.mpr hr.2, neg_le.mpr hr.1⟩

private theorem time_diff (ha : ansatz c Ω χ lam L N P) (ht : onStrip b t) {n : ℕ}
    (hn : n ∈ Finset.Icc 1 L) (θ : ℝ) :
    HasDerivAt (fun u => P.U b n (u,θ)) (profileTime P b n t θ) t := by
  obtain ⟨_, _, hd, _, _⟩ := (ha.2.2.2 b t ht).2.2.1 n hn
  exact (((hd θ).differentiableAt (by simp)).comp t
    (differentiableAt_id.prodMk (differentiableAt_const θ))).hasDerivAt

theorem first_profile_time_plane (hL : 2 ≤ L) (ha : ansatz c Ω χ lam L N P)
    (ht : onStrip b t) (θ : ℝ) : IndependentGraph.project (profileTime P b 1 t θ) = 0 := by
  let L₀ : Space →L[ℝ] Plane :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).prod (EuclideanSpace.proj 1)
  let f := fun u => L₀ (P.U b 1 (u,θ))
  have hd : HasDerivAt f (L₀ (profileTime P b 1 t θ)) t :=
    L₀.hasFDerivAt.comp_hasDerivAt t (time_diff ha ht (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩) θ)
  have he : EqOn f (fun _ => 0) {u | onStrip b u} :=
    fun _ hu => project_first_profile hL ha hu θ
  change L₀ (profileTime P b 1 t θ) = 0
  rw [← hd.deriv, ← hd.differentiableAt.derivWithin (onStrip_uniqueDiff ht),
    derivWithin_congr he (he ht), derivWithin_fun_const]
  rfl

theorem first_profile_orthogonal (hL : 2 ≤ L) (ha : ansatz c Ω χ lam L N P)
    (ht : onStrip b t) (θ : ℝ) : ⟪Y c t, profileTime P b 1 t θ⟫ = 0 := by
  have h := first_profile_time_plane hL ha ht θ
  have h₀ : profileTime P b 1 t θ 0 = 0 := congrArg Prod.fst h
  have h₁ : profileTime P b 1 t θ 1 = 0 := congrArg Prod.snd h
  simp [Y, basis, PiLp.inner_apply, EuclideanSpace.single_apply, Fin.sum_univ_four, h₀, h₁]

theorem firstWave_dt (hc : 0 < c) (hc1 : c < 1) (hL : 2 ≤ L)
    (ha : ansatz c Ω χ lam L N P) (ht : onStrip b t) (x : ℝ) :
    HasDerivAt (fun u => firstWave c N P b (u,x))
      (Y c t + z N b • profileTime P b 1 t (k N b*x)) t :=
  ((hasDerivAt_Γ hc hc1 t).add_const ((c*x) • basis 0)).fun_add
    ((time_diff ha ht (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩) (k N b * x)).fun_const_smul (z N b))

theorem firstWave_metric (hc : 0 < c) (hc1 : c < 1) (hL : 2 ≤ L) (hN : 1 ≤ N)
    (ha : ansatz c Ω χ lam L N P) (ht : onStrip b t) (x : ℝ) :
    let D := profileTime P b 1 t (k N b*x)
    let X := rulingVelocity c Ω χ lam b t (k N b*x)
    let e := error c (firstWave c N P b)
    e 0 0 (t,x) = z N b ^ 2 * ‖D‖ ^ 2 ∧
    e 0 1 (t,x) = z N b * ⟪X,D⟫ ∧
    e 1 0 (t,x) = z N b * ⟪X,D⟫ ∧
    e 1 1 (t,x) = 0 := by
  let D := profileTime P b 1 t (k N b*x)
  let X := rulingVelocity c Ω χ lam b t (k N b*x)
  have ht' : partialCoord 0 (firstWave c N P b) (t,x) = Y c t + z N b • D :=
    (firstWave_dt hc hc1 hL ha ht x).deriv
  have hx : partialCoord 1 (firstWave c N P b) (t,x) = X :=
    (firstWave_dx hL hN ha ht x).deriv
  have hp : ⟪Y c t,X⟫ = c * p c t := by
    have hv : ⟪Y c t,V c Ω χ lam b t (k N b*x)⟫ = 0 := by
      simp [Y,V,basis,PiLp.inner_apply,EuclideanSpace.single_apply,Fin.sum_univ_four]
    unfold X rulingVelocity
    rw [inner_add_right, hv, add_zero, real_inner_smul_right, p]
  have hd : ⟪Y c t,D⟫ = 0 := first_profile_orthogonal hL ha ht _
  have hs : ‖X‖ = a t := speed_ruling hc hc1 Ω χ lam b t _
  change error _ _ _ _ _ = z N b ^ 2 * ‖D‖ ^ 2 ∧
    error _ _ _ _ _ = z N b * ⟪X,D⟫ ∧ error _ _ _ _ _ = z N b * ⟪X,D⟫ ∧ _
  simp only [error, ht', hx, target]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [real_inner_self_eq_norm_sq, norm_add_sq_real, norm_smul,
      real_inner_smul_right, hd, seed_speed hc hc1, mul_pow]
  · rw [inner_add_left, real_inner_smul_left, hp, real_inner_comm D X]
    simp
  · rw [inner_add_right, real_inner_smul_right, real_inner_comm (Y c t) X, hp]
    simp
  · simp [real_inner_self_eq_norm_sq, hs]

theorem profileAngle_mean (ha : ansatz c Ω χ lam L N P) (ht : onStrip b t)
    {n : ℕ} (hn : n ∈ Finset.Icc 1 L) (w : Space) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ⟪w,profileAngle P b n t θ⟫) = 0 := by
  obtain ⟨_, _, hd, hp, _⟩ := (ha.2.2.2 b t ht).2.2.1 n hn
  let f := fun θ => P.U b n (t,θ)
  have hc : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.mpr fun θ =>
    (hd θ).comp θ (contDiffAt_const.prodMk contDiffAt_id)
  have hi := (hc.continuous_deriv (by simp)).intervalIntegrable (0 : ℝ) (2 * Real.pi)
    (μ := MeasureTheory.volume)
  have hint := (innerSL ℝ w).intervalIntegral_comp_comm hi
  rw [intervalIntegral.integral_deriv_eq_sub (fun y _ => hc.differentiable (by simp) y) hi,
    show f (2 * Real.pi) = f 0 by simpa [f] using hp 0, sub_self, map_zero] at hint
  exact hint

theorem secondWave_deriv (hc : 0 < c) (hc1 : c < 1) (hL : 2 ≤ L) (hN : 1 ≤ N)
    (ha : ansatz c Ω χ lam L N P) (ht : onStrip b t) (x : ℝ) :
    let θ := k N b*x
    let Z := z N b
    let X := rulingVelocity c Ω χ lam b t θ
    partialCoord 0 (secondWave c N P b) (t,x) =
        Y c t + Z • profileTime P b 1 t θ + (Z^2) • profileTime P b 2 t θ ∧
    partialCoord 1 (secondWave c N P b) (t,x) =
        X + Z • profileAngle P b 2 t θ := by
  have h₂ : 2 ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨by decide,hL⟩
  obtain ⟨_, _, hd, _, _⟩ := (ha.2.2.2 b t ht).2.2.1 2 h₂
  have hu (θ : ℝ) : HasDerivAt (fun r => P.U b 2 (t,r)) (profileAngle P b 2 t θ) θ :=
    (((hd θ).differentiableAt (by simp)).comp θ
      ((differentiableAt_const t).prodMk differentiableAt_id)).hasDerivAt
  have hv := (scaled_wave_deriv (x := x) (positive_k hN b) (hu _)).fun_const_smul (z N b)
  change HasDerivAt (fun y => z N b • z N b • P.U b 2 (t,k N b*y)) _ x at hv
  simp_rw [smul_smul, ← sq] at hv
  constructor
  · exact ((firstWave_dt hc hc1 hL ha ht x).fun_add
      ((time_diff ha ht h₂ (k N b*x)).fun_const_smul (z N b ^ 2))).deriv
  · exact ((firstWave_dx hL hN ha ht x).fun_add hv).deriv

/-- The coefficient at order z is the sum of the leading mixed
error and a term with zero mean by `profileAngle_mean`. -/
theorem secondWave_mixed (hc : 0 < c) (hc1 : c < 1) (hL : 2 ≤ L) (hN : 1 ≤ N)
    (ha : ansatz c Ω χ lam L N P) (ht : onStrip b t) (x : ℝ) :
    let θ := k N b*x
    let Z := z N b
    let X := rulingVelocity c Ω χ lam b t θ
    let D := profileTime P b 1 t θ
    let A := profileAngle P b 2 t θ
    let B := profileTime P b 2 t θ
    error c (secondWave c N P b) 0 1 (t,x) =
      Z * (⟪X,D⟫ + ⟪Y c t,A⟫) + Z^2 * (⟪D,A⟫ + ⟪B,X⟫ + Z * ⟪B,A⟫) := by
  obtain ⟨ht',hx⟩ := secondWave_deriv hc hc1 hL hN ha ht x
  have h := (firstWave_metric hc hc1 hL hN ha ht x).2.1
  have hdt : partialCoord 0 (firstWave c N P b) (t,x) = _ :=
    (firstWave_dt hc hc1 hL ha ht x).deriv
  have hdx : partialCoord 1 (firstWave c N P b) (t,x) = _ :=
    (firstWave_dx hL hN ha ht x).deriv
  rw [error, hdt, hdx] at h
  dsimp only
  rw [error, ht', hx]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at h ⊢
  linear_combination h

end IndependentApproximation
