import Manuscript.Join.Extension
import HyperbolicSpace.LinearInverse

/-! # Geometric regularity and the two frame conditions

The range of the derivative carries the inner product of Euclidean space.
We transport its normal projection to the coordinate space with the sup norm
to compare the two definitions, including along the ends of a strip. -/

noncomputable section
open Set HyperbolicSpace.Annulus
open scoped ContDiff Matrix RealInnerProductSpace
namespace Manuscript.Relative

private def tangent (L : Plane →L[ℝ] Ambient) : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) :=
  LinearMap.range (((WithLp.linearEquiv 2 ℝ Ambient).symm.toLinearMap).comp L.toLinearMap)

private def normal (L : Plane →L[ℝ] Ambient) : Ambient →ₗ[ℝ] Ambient :=
  let e := WithLp.linearEquiv 2 ℝ Ambient
  LinearMap.id - e.toLinearMap.comp
    ((tangent L).starProjection.toLinearMap.comp e.symm.toLinearMap)

private theorem normal_apply (L : Plane →L[ℝ] Ambient) (z : Ambient) :
    normal L z = z - ((tangent L).starProjection (WithLp.toLp 2 z)).ofLp := rfl

private theorem normal_zero (L : Plane →L[ℝ] Ambient) (v : Plane) :
    normal L (L v) = 0 := by
  have hm : WithLp.toLp 2 (L v) ∈ tangent L := ⟨v,rfl⟩
  rw [normal_apply, Submodule.starProjection_eq_self_iff.mpr hm, WithLp.ofLp_toLp,sub_self]

private theorem normal_split (L : Plane →L[ℝ] Ambient) (z : Ambient) :
    ∃ v, z = L v + normal L z := by
  obtain ⟨v,hv⟩ := (tangent L).starProjection_apply_mem (WithLp.toLp 2 z)
  change WithLp.toLp 2 (L v) = _ at hv
  refine ⟨v,?_⟩
  rw [normal_apply, ← hv, WithLp.ofLp_toLp, add_sub_cancel]

private theorem normal_ortho (L : Plane →L[ℝ] Ambient) (w : Ambient) :
    WithLp.toLp 2 w ∈ (tangent L)ᗮ ↔ ∀ v, w ⬝ᵥ L v = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h v
    have he := h (WithLp.toLp 2 (L v)) ⟨v,rfl⟩
    simpa only [EuclideanSpace.inner_eq_star_dotProduct,WithLp.ofLp_toLp,star_trivial] using he
  · rintro h _ ⟨v,rfl⟩
    change ⟪WithLp.toLp 2 (L v),WithLp.toLp 2 w⟫ = 0
    simpa only [EuclideanSpace.inner_eq_star_dotProduct,WithLp.ofLp_toLp,star_trivial] using h v

private theorem normal_iff {L : Plane →L[ℝ] Ambient} {z w : Ambient} :
    ((∃ v, z = L v + w) ∧ ∀ v, w ⬝ᵥ L v = 0) ↔ w = normal L z := by
  constructor
  · rintro ⟨⟨v,rfl⟩,ho⟩
    rw [map_add, normal_zero, zero_add, normal_apply,
      (tangent L).starProjection_apply_eq_zero_iff.mpr ((normal_ortho L w).mpr ho)]
    simp
  · rintro rfl
    refine ⟨normal_split L z, (normal_ortho _ _).mp ?_⟩
    rw [normal_apply, WithLp.toLp_sub, WithLp.toLp_ofLp]
    exact Submodule.sub_starProjection_mem_orthogonal _

variable {J : Surface} {K : Plane → Ambient} {p : Plane} {a b : ℝ}

private theorem frame_mul (J : Surface) (p : Plane) (v : Ambient) :
    v ᵥ* frame J p = fderiv ℝ J p (v 0,v 1) +
      v 2 • du (du J) p + v 3 • da (da J) p := by
  have he : (v 0,v 1) = v 0 • ((1:ℝ),(0:ℝ)) + v 1 • ((0:ℝ),(1:ℝ)) := by ext <;> simp
  rw [Matrix.vecMul_eq_sum, Fin.sum_univ_four, he, map_add, map_smul, map_smul]
  rfl

private theorem frame_trivial :
    (frame J p).det ≠ 0 ↔ ∀ v : Ambient, v ᵥ* frame J p = 0 → v = 0 := by
  rw [ne_eq,← Matrix.exists_vecMul_eq_zero_iff]
  exact ⟨fun h v hv => by_contra fun hn => h ⟨v,hn,hv⟩,
    fun h ⟨v,hn,hv⟩ => hn (h v hv)⟩

private theorem frame_iff :
    (frame J p).det ≠ 0 ↔ Function.Injective (fderiv ℝ J p) ∧
      ∀ x y : ℝ, x • normal (fderiv ℝ J p) (du (du J) p) +
        y • normal (fderiv ℝ J p) (da (da J) p) = 0 → x = 0 ∧ y = 0 := by
  rw [frame_trivial]
  constructor
  · intro hd
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro v hv
      have he := hd ![v.1,v.2,0,0] (by rw [frame_mul]; simp [hv])
      exact Prod.ext (congrFun he 0) (congrFun he 1)
    · intro x y hxy
      obtain ⟨v,hv⟩ := normal_split (fderiv ℝ J p) (x • du (du J) p + y • da (da J) p)
      rw [map_add, map_smul, map_smul, hxy, add_zero] at hv
      have he := hd ![-v.1,-v.2,x,y] (by
        rw [frame_mul, add_assoc]
        change fderiv ℝ J p (-v) + (x • du (du J) p + y • da (da J) p) = 0
        rw [map_neg, hv, neg_add_cancel])
      exact ⟨congrFun he 2,congrFun he 3⟩
  · rintro ⟨hi,hn⟩ v hv
    rw [frame_mul] at hv
    have he := congrArg (normal (fderiv ℝ J p)) hv
    rw [map_add,map_add,map_smul,map_smul,normal_zero,zero_add,map_zero] at he
    obtain ⟨h₂,h₃⟩ := hn _ _ he
    rw [h₂,h₃,zero_smul,zero_smul,add_zero,add_zero] at hv
    have h01 := (injective_iff_map_eq_zero _).mp hi _ hv
    funext i
    fin_cases i
    · exact congrArg Prod.fst h01
    · exact congrArg Prod.snd h01
    · exact h₂
    · exact h₃

private theorem mixed_normal (hd : (frame J p).det ≠ 0) :
    normal (fderiv ℝ J p) (du (da J) p) =
      coefficient J 2 p • normal (fderiv ℝ J p) (du (du J) p) +
      coefficient J 3 p • normal (fderiv ℝ J p) (da (da J) p) := by
  have he := frame_mul J p (du (da J) p ᵥ* (frame J p)⁻¹)
  rw [Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.vecMul_one] at he
  have hn := congrArg (normal (fderiv ℝ J p)) he
  rw [map_add,map_add,map_smul,map_smul,normal_zero,zero_add] at hn
  exact hn

private theorem annihilator_iff {A B C : Ambient} {x y : ℝ}
    (hAC : ∀ s t : ℝ, s • A + t • C = 0 → s = 0 ∧ t = 0)
    (hB : B = x • A + y • C) :
    (∃ s t : ℝ, s • A + (2:ℝ) • B + t • C = 0 ∧ s*t - 1 ≠ 0) ↔
      1 - 4*x*y ≠ 0 := by
  have he (s t : ℝ) :
      s • A + (2:ℝ) • B + t • C = (s+2*x) • A + (t+2*y) • C := by
    rw [hB]
    module
  constructor
  · rintro ⟨s,t,hs,hn⟩ hz
    rw [he] at hs
    obtain ⟨h₁,h₂⟩ := hAC _ _ hs
    apply hn
    linear_combination t*h₁ - 2*x*h₂ - hz
  · intro hn
    refine ⟨-(2*x),-(2*y),?_,fun hz => hn ?_⟩
    · rw [he,neg_add_cancel,neg_add_cancel,zero_smul,zero_smul,add_zero]
    · linear_combination -hz

private theorem second_on_strip (hab : a < b) (h : ContDiff ℝ ∞ J)
    (he : EqOn K J (strip a b)) (hp : p ∈ strip a b) (v w : Plane) :
    iteratedFDerivWithin ℝ 2 K (strip a b) p ![v,w] =
      fderiv ℝ (fun x => fderiv ℝ J x w) p v := by
  have hd := (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p
  rw [iteratedFDerivWithin_congr he hp, iteratedFDerivWithin_eq_iteratedFDeriv
    (strip_uniqueDiff hab) ((h.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) hp,
    iteratedFDeriv_two_apply]
  simp only [fderiv_clm_apply hd (differentiableAt_const _), fderiv_const_apply,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  rfl

theorem regular_iff (hab : a < b) (hJ : ContDiff ℝ ∞ J) (he : EqOn K J (strip a b)) :
    (immersion a b K ∧ regular a b K) ↔
      ∀ p ∈ strip a b, (frame J p).det ≠ 0 ∧ denominator J p ≠ 0 := by
  have hd (p : Plane) (hp : p ∈ strip a b) :
      fderivWithin ℝ K (strip a b) p = fderiv ℝ J p := by
    rw [fderivWithin_congr he (he hp), fderivWithin_eq_fderiv
      (strip_uniqueDiff hab p hp) (hJ.differentiable (by simp) p)]
  unfold immersion regular
  rw [← forall_and]
  apply forall_congr'
  intro p
  rw [← forall_and]
  apply forall_congr'
  intro hp
  simp only [normalPart,second_on_strip hab hJ he hp, hd p hp,normal_iff]
  constructor
  · rintro ⟨hi,A,B,C,rfl,rfl,rfl,hac,hq⟩
    have hdet := (frame_iff (J := J) (p := p)).mpr ⟨hi,hac⟩
    exact ⟨hdet,(annihilator_iff hac (mixed_normal hdet)).mp hq⟩
  · rintro ⟨hdet,hq⟩
    obtain ⟨hi,hac⟩ := frame_iff.mp hdet
    exact ⟨hi,_,_,_,rfl,rfl,rfl,hac,(annihilator_iff hac (mixed_normal hdet)).mpr hq⟩

end Manuscript.Relative
