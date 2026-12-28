import HyperbolicPlane.Geometry
open scoped ContDiff Topology
/-! A direct coordinate proof of the obstruction from negative curvature in §7.
For a planar realization every second derivative would be tangent. The radial
unit tangent field would then be constant, contradicting the horizontal
stretching away from the central geodesic. -/

noncomputable section
namespace HyperbolicPlane

namespace Fermi

/-- Directional derivative of the surface in a constant coordinate direction. -/
def tangent (F : Surface) (u : Plane) : Surface := fun p => fderiv ℝ F p u

/-- Directional derivative of the radial unit field. -/
def radialDerivative (F : Surface) (p u : Plane) : Ambient :=
  fderiv ℝ (tangent F (1, 0)) p u

theorem tangent_differentiable {F : Surface} (ha : ∀ p, AnalyticAt ℝ F p)
    (u : Plane) : Differentiable ℝ (tangent F u) := by
  intro p
  have hc : ContDiffAt ℝ 2 F p := (ha p).contDiffAt
  have hd := (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  exact hd.clm_apply (differentiableAt_const _)

private theorem commute {F : Surface} (ha : ∀ p, AnalyticAt ℝ F p)
    (p u v : Plane) : tangent (tangent F u) v p = tangent (tangent F v) u p := by
  have hc : ContDiffAt ℝ 2 F p := (ha p).contDiffAt
  have hd := (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  unfold tangent
  simp only [fderiv_clm_apply hd (differentiableAt_const _), fderiv_const_apply,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact hc.isSymmSndFDerivAt (by simp) _ _

private theorem along_line {F : Surface} (h : Differentiable ℝ F) (p u : Plane) :
    HasDerivAt (fun t : ℝ => F (p + t • u)) (tangent F u p) 0 := by
  have hl := ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add p
  simpa only [Function.comp_def, zero_smul, one_smul, add_zero, tangent] using
    (h _).hasFDerivAt.comp_hasDerivAt 0 hl

/-- Differentiate the metric equality along an arbitrary coordinate line. -/
theorem metric_deriv {F : Surface} (ha : ∀ p, AnalyticAt ℝ F p) (hg : Induces F fermiMetric)
    (p u v w : Plane) :
    inner ℝ (tangent F u p) (tangent (tangent F v) w p) +
      inner ℝ (tangent (tangent F u) w p) (tangent F v p) =
      2 * Real.cosh p.1 * Real.sinh p.1 * w.1 * u.2 * v.2 := by
  have h := (along_line (tangent_differentiable ha u) p w).inner ℝ
    (along_line (tangent_differentiable ha v) p w)
  have heq (q : Plane) : inner ℝ (tangent F u q) (tangent F v q) = fermiMetric q u v :=
    hg q u v
  simp only [heq, zero_smul, add_zero] at h
  have ht := ((hasDerivAt_id' (0 : ℝ)).mul_const w.1).const_add p.1
  have hk := (((ht.cosh.pow 2).mul_const u.2).mul_const v.2).const_add (u.1 * v.1)
  apply (h.unique hk).trans
  simp only [Nat.cast_ofNat, one_mul, zero_mul, add_zero]
  ring

/-- The tangential projection of the radial field derivative is determined by
the Fermi metric, with no planarity assumption. -/
theorem radial_pairing {F : Surface} (ha : ∀ p, AnalyticAt ℝ F p) (hg : Induces F fermiMetric)
    (p u v : Plane) :
    inner ℝ (radialDerivative F p u) (tangent F v p) =
      Real.cosh p.1 * Real.sinh p.1 * u.2 * v.2 := by
  let e : Plane := (1, 0)
  have a := metric_deriv ha hg p u v e
  have b := metric_deriv ha hg p e v u
  have c := metric_deriv ha hg p e u v
  rw [commute ha p u e, commute ha p v e, real_inner_comm] at a
  rw [commute ha p v u] at b
  change inner ℝ (tangent (tangent F e) u p) (tangent F v p) = _
  simp only [e, mul_zero, zero_mul, mul_one] at a b c ⊢
  linarith only [a, b, c]

/-- All difference quotients lie in the closed direction space, so their
limits lie there too. -/
theorem tangent_mem {F : Surface} (h : Differentiable ℝ F) (V : Submodule ℝ Ambient)
    (hV : ∀ p q, F p - F q ∈ V) (p u : Plane) : tangent F u p ∈ V := by
  apply V.closed_of_finiteDimensional.mem_of_tendsto (along_line h p u).tendsto_slope_zero
  exact Filter.Eventually.of_forall fun t => V.smul_mem _ (hV _ _)

/-- An isometric immersion contained in an affine two-plane must use its
entire direction space at every point. -/
theorem tangent_range {F : Surface} (ha : ∀ p, AnalyticAt ℝ F p) (hg : Induces F fermiMetric)
    (V : Submodule ℝ Ambient) (hd : Module.finrank ℝ V = 2) (hV : ∀ p q, F p - F q ∈ V)
    (p : Plane) : LinearMap.range (fderiv ℝ F p).toLinearMap = V := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨u, rfl⟩
    exact tangent_mem (fun q => (ha q).differentiableAt) V hV p u
  · have hinj : Function.Injective (fderiv ℝ F p).toLinearMap :=
      injective_derivative_of_fermi F hg p
    rw [hd, LinearMap.finrank_range_of_inj hinj]
    norm_num [Plane, Module.finrank_prod]

/-- Under planarity the radial derivative vanishes on radial lines in their
own direction, and in every direction on the central geodesic. -/
theorem radial_zero {F : Surface} (ha : ∀ p, AnalyticAt ℝ F p) (hg : Induces F fermiMetric)
    (V : Submodule ℝ Ambient) (hd : Module.finrank ℝ V = 2) (hV : ∀ p q, F p - F q ∈ V)
    (p u : Plane) (hu : u.2 = 0 ∨ p.1 = 0) : radialDerivative F p u = 0 := by
  have hm : radialDerivative F p u ∈ V := by
    have hv (q : Plane) := tangent_mem (fun z => (ha z).differentiableAt) V hV q (1, 0)
    exact tangent_mem (tangent_differentiable ha (1, 0)) V
      (fun a b => V.sub_mem (hv a) (hv b)) p u
  rw [← tangent_range ha hg V hd hV p] at hm
  obtain ⟨v, hv⟩ := hm
  change tangent F v p = radialDerivative F p u at hv
  have h := radial_pairing ha hg p u v
  rw [hv] at h
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [h]
  rcases hu with hu | hu <;> simp [hu]

private theorem fixed_of_zero {f : ℝ → Ambient} (h : ∀ t, HasDerivAt f 0 t) (x : ℝ) :
    f x = f 0 :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) x 0

/-- First move radially to the central geodesic, then along it to the origin. -/
theorem radial_constant {F : Surface} (ha : ∀ p, AnalyticAt ℝ F p) (hg : Induces F fermiMetric)
    (V : Submodule ℝ Ambient) (hd : Module.finrank ℝ V = 2) (hV : ∀ p q, F p - F q ∈ V) :
    tangent F (1, 0) = fun _ => tangent F (1, 0) (0, 0) := by
  let X := tangent F (1, 0)
  have hx : Differentiable ℝ X := tangent_differentiable ha _
  funext p
  have hr (t : ℝ) : HasDerivAt (fun x => X (x, p.2)) 0 t := by
    rw [← radial_zero ha hg V hd hV (t, p.2) (1, 0) (Or.inl rfl)]
    exact (hx (t, p.2)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t p.2))
  have hs (s : ℝ) : HasDerivAt (fun x => X (0, x)) 0 s := by
    rw [← radial_zero ha hg V hd hV (0, s) (0, 1) (Or.inr rfl)]
    exact (hx (0, s)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id' s))
  exact (fixed_of_zero hr p.1).trans (fixed_of_zero hs p.2)

end Fermi

open Fermi

/-- The hyperbolic metric rules out confinement to any affine two-plane. -/
theorem nonplanar {F : Surface} (ha : ∀ p, AnalyticAt ℝ F p) (hg : Induces F fermiMetric)
    (V : Submodule ℝ Ambient) (hd : Module.finrank ℝ V = 2) (hV : ∀ p q, F p - F q ∈ V) :
    False := by
  have h := radial_pairing ha hg (1, 0) (0, 1) (0, 1)
  unfold radialDerivative at h
  rw [radial_constant ha hg V hd hV] at h
  simp only [fderiv_const_apply,
    ContinuousLinearMap.zero_apply, inner_zero_left, mul_one] at h
  exact (mul_pos (Real.cosh_pos 1) (Real.sinh_pos_iff.mpr zero_lt_one)).ne h

end HyperbolicPlane
