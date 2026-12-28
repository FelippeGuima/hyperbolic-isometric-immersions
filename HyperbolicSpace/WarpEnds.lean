import HyperbolicSpace.Warp
import HyperbolicSpace.Unshear

/-! The circular ends of the warped strip. The corrected seed already has
the target metric on both open collars. There the angular shear is the
identity, and the two radial derivatives have the prescribed speed. -/

noncomputable section
open Filter Set
open scoped ContDiff Real Topology Matrix

namespace HyperbolicSpace.Warp
open Annulus Ribbon Blocks

variable {t : Param} {B δ u : ℝ} {k : ℕ}

private def side (t : Param) (k : ℕ) (u : ℝ) : Prop :=
  (k = 0 ∧ u ∈ Ioo (-1) 1) ∨ (k = 1 ∧ u ∈ Ioo (width t - 1) (width t + 1))

private theorem side.mem (hu : side t k u) : u ∈ collars t :=
  hu.imp And.right And.right

private theorem side.near (hu : side t k u) : ∀ᶠ v in 𝓝 u, side t k v := by
  rcases hu with ⟨hk, h⟩ | ⟨hk, h⟩
  · filter_upwards [isOpen_Ioo.mem_nhds h] with v hv
    exact .inl ⟨hk, hv⟩
  · filter_upwards [isOpen_Ioo.mem_nhds h] with v hv
    exact .inr ⟨hk, hv⟩

private theorem side.in_window (hu : side t k u) (hT : 2 ≤ t.1) :
    u ∈ Icc (-1) (width t + 1) := by
  have hw : 0 < width t := by unfold width; linarith
  rcases hu with ⟨_, h₁, h₂⟩ | ⟨_, h₁, h₂⟩ <;> constructor <;> linarith

private theorem side.path_eq (hu : side t k u) (hT : 2 ≤ t.1) :
    (k = 0 ∧ path t u = 0) ∨ (k = 1 ∧ path t u = π / 2) := by
  have ht : 0 < t.1 := by linarith
  rcases hu with ⟨hk, _, h₂⟩ | ⟨hk, h₁, _⟩
  · have h : t.1⁻¹ * u ≤ 1 := (inv_mul_le_iff₀ ht).mpr (by linarith)
    left
    refine ⟨hk, ?_⟩
    rw [path, Real.smoothTransition.zero_of_nonpos (by linarith : t.1⁻¹ * u + -1 ≤ 0),
      mul_zero]
  · unfold width at h₁
    have h : 2 ≤ t.1⁻¹ * u := (le_inv_mul_iff₀ ht).mpr (by linarith)
    right
    refine ⟨hk, ?_⟩
    rw [path, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t.1⁻¹ * u + -1),
      mul_one]

private theorem side.weight (hu : side t k u) (hT : 2 ≤ t.1) :
    w t u = Real.exp (t.2 * u) := by
  rw [w, exponent_eq (hu.in_window hT) (by unfold width; linarith)]

private theorem side.phase_eq (hu : side t k u) (hT : 2 ≤ t.1) (δ θ : ℝ) :
    phase δ t (u, θ) = θ := by
  change theta δ (path t u) (u, θ) = _
  rcases hu.path_eq hT with ⟨_, h⟩ | ⟨_, h⟩
  · rw [h, theta_zero]
  · rw [h, theta_pi_div_two]

private theorem side.radicand_eq (hu : side t k u) (hT : 2 ≤ t.1) (B : ℝ) :
    radicand B t u = 1 - (B + ((1:ℝ)/3^k)^2) * t.2^2 * Real.exp (2*t.2*u) := by
  have hw : w t u ^ 2 = Real.exp (2*t.2*u) := by
    rw [hu.weight hT, mul_assoc 2, two_mul, Real.exp_add, sq]
  rw [radicand, hw]
  rcases hu.path_eq hT with ⟨hk, h⟩ | ⟨hk, h⟩ <;> norm_num [hk, h, ratio]

private def endH (B δ : ℝ) (t : Param) (k : ℕ) (u : ℝ) : ℝ :=
  (-1:ℝ)^k * (h δ u + displacement B (h₁ δ) t u)

private def endZ (B δ : ℝ) (t : Param) (u : ℝ) : ℝ :=
  z δ u + displacement B (z₁ δ) t u

private theorem side.seed_eq (hu : side t k u) (hT : 2 ≤ t.1) (B δ θ : ℝ) :
    (initial δ t + adjust B δ t) (u, θ) =
      circular t.2 k (endH B δ t k) (endZ B δ t) (u, θ) := by
  rcases hu.path_eq hT with ⟨hk, h⟩ | ⟨hk, h⟩
  · funext i
    fin_cases i <;> simp [initial, slow, adjust, hk, h, reference_zero, join4,
      gamma_zero, binormal_zero, circular, hu.weight hT, endH, endZ] <;> ring
  · funext i
    fin_cases i <;> simp [initial, slow, adjust, hk, h, reference_pi_div_two, join4,
      gamma_pi_div_two, binormal_pi_div_two, circular, hu.weight hT, endH, endZ] <;> ring

private theorem speedChange_continuous (B : ℝ) (t : Param) : Continuous (speedChange B t) := by
  have hw : Continuous (w t) :=
    (radial_smooth (width t) (contDiff_const (c := t.2))).continuous.rexp
  have hp := (path_smooth t).continuous
  unfold speedChange radicand ratio
  fun_prop

private theorem side.end_derivatives (hu : side t k u) (hT : 2 ≤ t.1) (hδ : 0 < δ) (B : ℝ) :
    HasDerivAt (endH B δ t k) ((-1:ℝ)^k * speed B t.2 k u * (-Real.sin (u/δ))) u ∧
    HasDerivAt (endZ B δ t) (speed B t.2 k u * Real.cos (u/δ)) u := by
  have hd (f : ℝ → ℝ) (hf : Continuous f) :
      HasDerivAt (displacement B f t) (speedChange B t u * f u) u :=
    radial_hasDerivAt_of_mem ((speedChange_continuous B t).mul hf) (hu.in_window hT)
  have he : speedChange B t u = speed B t.2 k u - 1 := by
    rw [speedChange, hu.radicand_eq hT, speed]
  constructor
  · have hh := ((hasDerivAt_h hδ u).add (hd (h₁ δ) (by unfold h₁; fun_prop))).const_mul
      ((-1:ℝ)^k)
    rw [he] at hh
    convert hh using 1
    unfold h₁
    ring
  · have hz := (hasDerivAt_z hδ u).add (hd (z₁ δ) (by unfold z₁; fun_prop))
    rw [he] at hz
    convert hz using 1
    unfold z₁
    ring

/-- On an end parallel every point is fixed by the shear, and every
preimage lies on the same parallel. No global Jacobian estimate is needed. -/
private theorem side.unshear_eq (hu : side t k u) (hT : 2 ≤ t.1) (δ θ : ℝ) :
    unshear (phase δ t) (u, θ) = (u, θ) := by
  have hex : ∃ q, shear (phase δ t) q = (u, θ) :=
    ⟨(u, θ), Prod.ext rfl (hu.phase_eq hT δ θ)⟩
  let q := unshear (phase δ t) (u, θ)
  have hy : shear (phase δ t) q = (u, θ) := Function.invFun_eq hex
  have he : q.1 = u := congrArg Prod.fst hy
  have hq : side t k q.1 := he.symm ▸ hu
  have hfix : shear (phase δ t) q = q := Prod.ext rfl (hq.phase_eq hT δ q.2)
  exact hfix.symm.trans hy

private theorem side.coreEnd (hu : side t k u) (hT : 2 ≤ t.1) (hδ : 0 < δ)
    {F : Surface} (he : ∀ v ∈ collars t, ∀ θ,
      F (v,θ) = (initial δ t + adjust B δ t) (v,θ)) :
    CoreEnd B t.2 δ u k (F ∘ unshear (phase δ t)) := by
  refine ⟨endH B δ t k, endZ B δ t, ?_⟩
  filter_upwards [hu.near] with v hv
  refine ⟨fun θ => ?_, hv.end_derivatives hT hδ B⟩
  rw [Function.comp_apply, hv.unshear_eq hT, he v hv.mem]
  exact hv.seed_eq hT B δ θ

/-- A map agreeing with the seed on the collars retains both circular
profiles after undoing the angular shear. -/
theorem core_ends (hT : 2 ≤ t.1) (hδ : 0 < δ)
    {F : Surface} (he : ∀ u ∈ collars t, ∀ θ,
      F (u,θ) = (initial δ t + adjust B δ t) (u,θ)) :
    CoreEnd B t.2 δ 0 0 (F ∘ unshear (phase δ t)) ∧
    CoreEnd B t.2 δ (width t) 1 (F ∘ unshear (phase δ t)) := by
  have hlo : side t 0 0 := .inl ⟨rfl, by norm_num⟩
  have hhi : side t 1 (width t) := .inr ⟨rfl, by constructor <;> linarith⟩
  exact ⟨hlo.coreEnd hT hδ he, hhi.coreEnd hT hδ he⟩

/-- Differentiate the circular parametrisation at a point where the two
real coordinates have the prescribed derivatives. -/
private theorem circular_derivatives {H Z : ℝ → ℝ} {H' Z' : ℝ}
    (hH : HasDerivAt H H' u) (hZ : HasDerivAt Z Z' u) (ε θ : ℝ) (k : ℕ) :
    du (circular ε k H Z) (u,θ) =
      ![(-1:ℝ)^k * (1/3^k) * Real.exp (ε*u) * ε * Real.cos (3^k*θ),
        (1/3^k) * Real.exp (ε*u) * ε * Real.sin (3^k*θ), H', Z'] ∧
    da (circular ε k H Z) (u,θ) =
      ![-((-1:ℝ)^k) * Real.exp (ε*u) * Real.sin (3^k*θ),
        Real.exp (ε*u) * Real.cos (3^k*θ), 0, 0] := by
  have hd : DifferentiableAt ℝ (circular ε k H Z) (u, θ) := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · simp [circular]; fun_prop
    · simp [circular]; fun_prop
    · change DifferentiableAt ℝ (H ∘ Prod.fst) (u, θ)
      exact hH.differentiableAt.comp (u,θ) differentiableAt_fst
    · change DifferentiableAt ℝ (Z ∘ Prod.fst) (u, θ)
      exact hZ.differentiableAt.comp (u,θ) differentiableAt_fst
  constructor
  · have hdu := hd.hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_id' u).prodMk (hasDerivAt_const u θ))
    apply hdu.unique
    apply hasDerivAt_pi.mpr
    intro i
    have hw := ((hasDerivAt_id' u).const_mul ε).exp
    fin_cases i
    · convert (hw.const_mul ((-1:ℝ)^k * (1/3^k))).mul_const (Real.cos (3^k*θ)) using 1
      simp [mul_assoc]
    · convert (hw.const_mul ((1:ℝ)/3^k)).mul_const (Real.sin (3^k*θ)) using 1
      simp [mul_assoc]
    · exact hH
    · exact hZ
  · have hda := hd.hasFDerivAt.comp_hasDerivAt θ
      ((hasDerivAt_const θ u).prodMk (hasDerivAt_id' θ))
    apply hda.unique
    apply hasDerivAt_pi.mpr
    intro i
    have hx := (hasDerivAt_id' θ).const_mul ((3:ℝ)^k)
    fin_cases i
    · convert hx.cos.const_mul ((-1:ℝ)^k * (1/3^k) * Real.exp (ε*u)) using 1
      simp
      field_simp
    · convert hx.sin.const_mul ((1:ℝ)/3^k * Real.exp (ε*u)) using 1
      simp
      field_simp
    · exact hasDerivAt_const θ (H u)
    · exact hasDerivAt_const θ (Z u)

private theorem circular_products (s r W ε x y d a b : ℝ)
    (hs : s^2 = 1) (hxy : x^2 + y^2 = 1) (hab : a^2 + b^2 = 1) :
    let U : Vec := ![s*r*W*ε*x, r*W*ε*y, s*d*a, d*b]
    let V : Vec := ![-s*W*y, W*x, 0, 0]
    U ⬝ᵥ U = r^2 * W^2 * ε^2 + d^2 ∧ U ⬝ᵥ V = 0 ∧ V ⬝ᵥ V = W^2 := by
  simp [dotProduct, Fin.sum_univ_four]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination ((r*W*ε*x)^2 + (d*a)^2) * hs + (r*W*ε)^2 * hxy + d^2 * hab
  · linear_combination -(r*W^2*ε*x*y) * hs
  · linear_combination (W*y)^2 * hs + W^2 * hxy

private theorem side.metric_eq (hu : side t k u) (hT : 2 ≤ t.1) (hδ : 0 < δ)
    (hr : ∀ v, 1/2 ≤ radicand B t v) (θ : ℝ) (i : Fin 3) :
    target B δ t i (u,θ) = Annulus.metric (initial δ t + adjust B δ t) i (u,θ) := by
  let J := initial δ t + adjust B δ t
  let P := circular t.2 k (endH B δ t k) (endZ B δ t)
  have hnear : ∀ᶠ p : Plane in 𝓝 (u,θ), side t k p.1 :=
    (continuous_fst.tendsto (u,θ)).eventually hu.near
  have he : J =ᶠ[𝓝 (u,θ)] P := hnear.mono fun p hp => hp.seed_eq hT B δ p.2
  have hθ : phase δ t =ᶠ[𝓝 (u,θ)] Prod.snd := hnear.mono fun p hp => hp.phase_eq hT δ p.2
  have hθ' := (hasFDerivAt_snd (𝕜 := ℝ) (p := (u,θ))).congr_of_eventuallyEq hθ
  have hθu : du (phase δ t) (u,θ) = 0 := by rw [du, hθ'.fderiv]; rfl
  have hθa : da (phase δ t) (u,θ) = 1 := by rw [da, hθ'.fderiv]; rfl
  have hJu : du J (u,θ) = du P (u,θ) := DFunLike.congr_fun he.fderiv_eq (1,0)
  have hJa : da J (u,θ) = da P (u,θ) := DFunLike.congr_fun he.fderiv_eq (0,1)
  obtain ⟨hH, hZ⟩ := hu.end_derivatives hT hδ B
  obtain ⟨hU, hV⟩ := circular_derivatives hH hZ t.2 θ k
  have hs : ((-1:ℝ)^k)^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, neg_one_sq, one_pow]
  have hprod := circular_products ((-1:ℝ)^k) (1/3^k) (Real.exp (t.2*u)) t.2
    (Real.cos (3^k*θ)) (Real.sin (3^k*θ)) (speed B t.2 k u)
    (-Real.sin (u/δ)) (Real.cos (u/δ)) hs (Real.cos_sq_add_sin_sq _)
    (by rw [neg_sq, Real.sin_sq_add_cos_sq])
  dsimp only at hprod
  rw [← hU, ← hV, ← hJu, ← hJa, ← hu.weight hT] at hprod
  have hspeed : speed B t.2 k u ^ 2 =
      1 - (B + ((1:ℝ)/3^k)^2) * t.2^2 * w t u ^ 2 := by
    have hw : w t u ^ 2 = Real.exp (2*t.2*u) := by
      rw [hu.weight hT, mul_assoc 2, two_mul, Real.exp_add, sq]
    rw [speed, hw, ← hu.radicand_eq hT B, Real.sq_sqrt (by linarith [hr u])]
  rw [hspeed] at hprod
  change target B δ t i (u,θ) = Annulus.metric J i (u,θ)
  fin_cases i
  · simp [target, Annulus.metric, hθu, hprod.1]
    ring
  · simp [target, Annulus.metric, hθu, hprod.2.1]
  · simp [target, Annulus.metric, hθa, hprod.2.2]

/-- On the two open collars the metric defect vanishes identically. -/
theorem collar_exact (hT : 2 ≤ t.1) (hδ : 0 < δ) (hr : ∀ u, 1/2 ≤ radicand B t u) :
    Vanishes (collars t) (target B δ t - Annulus.metric (initial δ t + adjust B δ t)) := by
  intro u hu i θ
  have hk : ∃ k, side t k u := by
    rcases hu with h | h
    · exact ⟨0, .inl ⟨rfl, h⟩⟩
    · exact ⟨1, .inr ⟨rfl, h⟩⟩
  obtain ⟨k, hs⟩ := hk
  exact sub_eq_zero.mpr (hs.metric_eq hT hδ hr θ i)

end HyperbolicSpace.Warp
