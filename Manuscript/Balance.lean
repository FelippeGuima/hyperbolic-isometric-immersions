import HyperbolicSpace.Definitions
import Manuscript.SeriesInput
import HyperbolicPlane.AngleParam
import HyperbolicSpace.Angular

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The positive angular balance in §3, including the switch endpoints. -/

noncomputable section
open Set Real Filter MeasureTheory
open scoped ContDiff Topology
open HyperbolicPlane.Profiles (mean mean_param_smooth deriv_mean_time)

namespace IndependentApproximation

theorem balanceMean_eq_zero_iff (lam : ℝ → ℝ) (s : ℝ) :
    balanceMean s (lam s) = 0 ↔ (∫ θ in (0 : ℝ)..2*π, cos (ψ lam s θ)) = 0 := by
  change (2 * π)⁻¹ * (∫ θ in (0 : ℝ)..2*π, cos (ψ lam s θ)) = 0 ↔ _
  rw [mul_eq_zero, or_iff_right (by positivity : (2 * π)⁻¹ ≠ 0)]

theorem ψ_odd (lam : ℝ → ℝ) (s : ℝ) : Function.Odd (ψ lam s) := by
  intro θ
  unfold ψ
  rw [mul_neg _ θ, sin_neg, sin_neg, mul_neg, mul_neg, ← neg_add, mul_neg, arctan_neg, mul_neg]

theorem ψ_periodic (lam : ℝ → ℝ) (s : ℝ) : Function.Periodic (ψ lam s) (2 * π) := by
  intro θ
  simp only [ψ, sin_add_two_pi, show 2 * (θ + 2 * π) = 2 * θ + 2 * π + 2 * π by ring]

/-- Reflection gives the zero sine mean without using the balancing equation. -/
theorem integral_sin_ψ (lam : ℝ → ℝ) (s : ℝ) :
    (∫ θ in (0 : ℝ)..2*π, sin (ψ lam s θ)) = 0 := by
  apply HyperbolicSpace.Annulus.angularPrimitive_fullTurn
    (f := fun p => sin (ψ lam p.1 p.2)) _ _ s
  · intro u θ
    exact (congrArg sin (ψ_odd lam u θ)).trans (sin_neg _)
  · exact fun u => (ψ_periodic lam u).comp sin

theorem balanceRoot_spec (s : ℝ) : 0 < balanceRoot s ∧ balanceMean s (balanceRoot s) = 0 :=
  (balanceMean_existsUnique s).exists.choose_spec

theorem balanceRoot_balanced : balanced balanceRoot :=
  fun s _ => ⟨(balanceRoot_spec s).1, (balanceMean_eq_zero_iff balanceRoot s).mp
    (balanceRoot_spec s).2⟩

theorem exists_balanced : ∃ lam, balanced lam := ⟨balanceRoot, balanceRoot_balanced⟩

variable {lam : ℝ → ℝ}

theorem balanced.spec (h : balanced lam) (s : ℝ) (hs : s ∈ Icc 0 1) :
    0 < lam s ∧ balanceMean s (lam s) = 0 :=
  ⟨(h s hs).1, (balanceMean_eq_zero_iff lam s).mpr (h s hs).2⟩

theorem balanced.eqOn_balanceRoot (h : balanced lam) : EqOn lam balanceRoot (Icc 0 1) :=
  fun s hs => (balanceMean_existsUnique s).unique (h.spec s hs) (balanceRoot_spec s)

/-- The doubled wave has the same cosine mean at every amplitude. -/
theorem balanceMean_one (r : ℝ) : balanceMean 1 r = balanceMean 0 r := by
  let f := fun θ => cos (ψ (fun _ => r) 0 θ)
  have hc : Continuous f :=
    Real.continuous_cos.comp (ψ_contDiff_angle (fun _ => r) 0).continuous
  have hp : Function.Periodic f (2*π) := (ψ_periodic (fun _ => r) 0).comp cos
  have he (θ : ℝ) : cos (ψ (fun _ => r) 1 θ) = f (2*θ) := by simp [ψ, f]
  have hper := hp.intervalIntegral_add_zsmul_eq (2 : ℤ) 0 (fun a b => hc.intervalIntegrable a b)
  have h₂ : (∫ θ in (0:ℝ)..2*(2*π), f θ) = (2 : ℝ) • (∫ θ in (0:ℝ)..2*π, f θ) := by
    simpa [two_zsmul, two_smul, two_mul] using hper
  change mean (fun θ => cos (ψ (fun _ => r) 1 θ)) = mean f
  simp [mean, he, intervalIntegral.integral_comp_mul_left, h₂]

theorem balanced.endpoints (h : balanced lam) : lam 1 = lam 0 := by
  have h₀ := h.spec 0 (left_mem_Icc.mpr zero_le_one)
  have h₁ := h.spec 1 (right_mem_Icc.mpr zero_le_one)
  rw [balanceMean_one] at h₁
  exact (balanceMean_existsUnique 0).unique h₁ h₀

/-- Angular doubling as used when gluing two adjacent noncentral strips. -/
theorem balanced.ψ_doubles (h : balanced lam) (θ : ℝ) : ψ lam 1 θ = ψ lam 0 (2*θ) := by
  simp [ψ, h.endpoints]

/-! The local inverse of (s,r) ↦ (s,mean(s,r)) gives smooth dependence on s.
The vertical derivative is nonzero at every point of the positive branch. -/
private def balanceMap (p : Plane) : Plane := (p.1, balanceMean p.1 p.2)

private theorem balanceMap_contDiff : ContDiff ℝ ∞ balanceMap :=
  contDiff_fst.prodMk balanceMean_contDiff

private theorem balanceMap_deriv_bijective (s r : ℝ) (hr : 0 < r) :
    Function.Bijective (fderiv ℝ balanceMap (s,r)) := by
  let D := fderiv ℝ balanceMap (s,r)
  have hD := (balanceMap_contDiff.differentiable (by simp) (s,r)).hasFDerivAt
  have hfst (v : Plane) : (D v).1 = v.1 := by
    have he := hD.fst.unique (hasFDerivAt_fst (𝕜 := ℝ) (p := (s,r)))
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L v) he
  have hvertical : (D (0,1)).2 = deriv (balanceMean s) r := by
    have he := hD.snd.comp_hasDerivAt r ((hasDerivAt_const r s).prodMk (hasDerivAt_id' r))
    exact he.deriv.symm
  have hker : LinearMap.ker D.toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨u,v⟩ huv
    change D (u,v) = 0 at huv
    have hu : u = 0 := (hfst (u,v)).symm.trans (congrArg Prod.fst huv)
    subst u
    rw [show ((0,v) : Plane) = v • ((0,1) : Plane) by simp, map_smul] at huv
    have hv : v * (D (0,1)).2 = 0 := congrArg Prod.snd huv
    rw [hvertical] at hv
    have hv₀ := (mul_eq_zero.mp hv).resolve_right (balanceMean_deriv_neg s hr).ne
    simp [hv₀]
  have hi := LinearMap.ker_eq_bot.mp hker
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

theorem balanceRoot_contDiff : ContDiff ℝ ∞ balanceRoot := by
  rw [contDiff_iff_contDiffAt]
  intro s
  let p : Plane := (s, balanceRoot s)
  let D := fderiv ℝ balanceMap p
  have hbij := balanceMap_deriv_bijective s _ (balanceRoot_spec s).1
  let e := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hbij.1)
    (LinearMap.range_eq_top.mpr hbij.2)
  have hc : ContDiffAt ℝ ∞ balanceMap p := balanceMap_contDiff.contDiffAt
  have hder : HasFDerivAt balanceMap (e : Plane →L[ℝ] Plane) p := by
    rw [show (e : Plane →L[ℝ] Plane) = D from ContinuousLinearEquiv.coe_ofBijective ..]
    exact (balanceMap_contDiff.differentiable (by simp) p).hasFDerivAt
  have hp : balanceMap p = (s,0) := Prod.ext rfl (balanceRoot_spec s).2
  let I := hc.localInverse hder (by simp)
  have hI : ContDiffAt ℝ ∞ I (s,0) := hp ▸ hc.to_localInverse hder (by simp)
  have hright : ∀ᶠ z in 𝓝 (s,0), balanceMap (I z) = z := by
    rw [← hp]
    exact (hc.hasStrictFDerivAt' hder (by simp)).eventually_right_inverse
  have hnear : ∀ᶠ u in 𝓝 s, balanceMap (I (u,0)) = (u,0) :=
    (continuous_id.prodMk (continuous_const (y := (0 : ℝ)))).continuousAt.tendsto.eventually hright
  have hi : ContDiffAt ℝ ∞ (fun u => (I (u,0)).2) s :=
    (hI.comp s (contDiffAt_id.prodMk contDiffAt_const)).snd
  have hpos : 0 < (I (s,0)).2 := by
    rw [← hp, show I (balanceMap p) = p from hc.localInverse_apply_image hder (by simp)]
    exact (balanceRoot_spec s).1
  apply hi.congr_of_eventuallyEq
  filter_upwards [hnear, hi.continuousAt.eventually (lt_mem_nhds hpos)] with u hu hpos'
  have hfst : (I (u,0)).1 = u := congrArg Prod.fst hu
  have hz : balanceMean (I (u,0)).1 (I (u,0)).2 = 0 := congrArg Prod.snd hu
  rw [hfst] at hz
  exact (balanceMean_existsUnique u).unique (balanceRoot_spec u) ⟨hpos', hz⟩

/-- The original specification constrains a supplied amplitude only on [0,1]. -/
theorem balanced.contDiffOn (h : balanced lam) : ContDiffOn ℝ ∞ lam (Icc 0 1) :=
  balanceRoot_contDiff.contDiffOn.congr fun _ hs => h.eqOn_balanceRoot hs

theorem exists_smooth_balanced : ∃ lam : ℝ → ℝ, ContDiff ℝ ∞ lam ∧ balanced lam :=
  ⟨balanceRoot, balanceRoot_contDiff, balanceRoot_balanced⟩

end IndependentApproximation
