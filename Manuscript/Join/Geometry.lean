import HyperbolicSpace.Definitions
import Manuscript.Lemma91
import Manuscript.Annulus.FlatJoin
import Manuscript.Join.Extension

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Agreement of the flat orthogonal projections in §9 with the normal
parts characterized by the metric in §8. All comparisons include the boundary. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open Set Filter Topology
open scoped ContDiff Real
open HyperbolicSpace.Annulus HyperbolicSpace.Ribbon

namespace Manuscript.Join

variable {J K : Surface} {p : Plane} {a b δ : ℝ}

theorem reference_valid (h : flatReference δ J) (p : Plane) : validAt J p := by
  obtain ⟨hm,_,hi,x,y,hk,hd⟩ := h.2.2.2.2 p
  exact ⟨hm,hi,x,y,hk,by rw [hd]; norm_num⟩

theorem validAt.congr (h : validAt J p) (hK : K =ᶠ[𝓝 p] J) : validAt K p := by
  have hu : du K =ᶠ[𝓝 p] du J := hK.fderiv.mono (fun _ e => DFunLike.congr_fun e _)
  have ha : da K =ᶠ[𝓝 p] da J := hK.fderiv.mono (fun _ e => DFunLike.congr_fun e _)
  unfold validAt flatMetric independentForms killsForm radialForm mixedForm angleForm flatNormal
  rw [hK.fderiv_eq, hu.eq_of_nhds, ha.eq_of_nhds]
  have huu : du (du K) p = du (du J) p := DFunLike.congr_fun (hu.fderiv_eq (𝕜 := ℝ)) _
  have hua : du (da K) p = du (da J) p := DFunLike.congr_fun (ha.fderiv_eq (𝕜 := ℝ)) _
  have haa : da (da K) p = da (da J) p := DFunLike.congr_fun (ha.fderiv_eq (𝕜 := ℝ)) _
  rw [huu,hua,haa]
  exact h

theorem validAt.translate (q : Plane) (h : validAt J (p-q)) :
    validAt (fun x => J (x-q)) p := by
  have hu (J : Surface) : du (fun x => J (x-q)) = fun x => du J (x-q) :=
    funext fun x => by unfold du; rw [fderiv_comp_sub]
  have ha (J : Surface) : da (fun x => J (x-q)) = fun x => da J (x-q) :=
    funext fun x => by unfold da; rw [fderiv_comp_sub]
  unfold validAt flatMetric independentForms killsForm radialForm mixedForm angleForm flatNormal
  simp only [hu, ha, fderiv_comp_sub]
  exact h

def gram (J : Surface) (p : Plane) : Relative.Tensor :=
  fun i j => fderiv ℝ J p (Relative.axis i) ⬝ᵥ fderiv ℝ J p (Relative.axis j)

def unitMetric : Relative.Tensor := fun i j => if i = j then 1 else 0

theorem gram_eq_unit_iff : gram J p = unitMetric ↔ flatMetric J p := by
  constructor
  · intro h
    have hu : du J p ⬝ᵥ du J p = 1 := congrFun (congrFun h 0) 0
    have ha : da J p ⬝ᵥ da J p = 1 := congrFun (congrFun h 1) 1
    have hm : du J p ⬝ᵥ da J p = 0 := congrFun (congrFun h 0) 1
    intro v w
    simp only [fderiv_decompose, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, dotProduct_comm (da J p) (du J p), hu, ha, hm, smul_eq_mul]
    ring
  · intro h
    funext i j
    unfold gram
    rw [h]
    fin_cases i <;> fin_cases j <;> simp [Relative.axis, unitMetric]

theorem within_deriv (hab : a < b) (h : ContDiff ℝ ∞ J) (he : EqOn K J (Relative.strip a b))
    (hp : p ∈ Relative.strip a b) :
    fderivWithin ℝ K (Relative.strip a b) p = fderiv ℝ J p := by
  rw [fderivWithin_congr he (he hp), fderivWithin_eq_fderiv
    (Relative.strip_uniqueDiff hab p hp) (h.differentiable (by simp) p)]

theorem metric_eq_gram (hab : a < b) (h : ContDiff ℝ ∞ J) (he : EqOn K J (Relative.strip a b))
    (hp : p ∈ Relative.strip a b) : Relative.metric a b K p = gram J p := by
  simp only [Relative.metric, within_deriv hab h he hp]
  rfl

theorem normalPart_iff (hab : a < b) (h : ContDiff ℝ ∞ J) (he : EqOn K J (Relative.strip a b))
    (hp : p ∈ Relative.strip a b) (hm : flatMetric J p) (v w : Vec) :
    Relative.normalPart K (Relative.strip a b) p v w ↔ w = flatNormal J p v := by
  simp only [Relative.normalPart, within_deriv hab h he hp]
  constructor
  · rintro ⟨⟨x,rfl⟩,ho⟩
    have hu : (fderiv ℝ J p x + w) ⬝ᵥ du J p = x.1 := by
      simp [du,add_dotProduct,hm _ _,ho]
    have ha : (fderiv ℝ J p x + w) ⬝ᵥ da J p = x.2 := by
      simp [da,add_dotProduct,hm _ _,ho]
    rw [flatNormal,hu,ha,fderiv_decompose]
    abel
  · rintro rfl
    constructor
    · refine ⟨(v ⬝ᵥ du J p, v ⬝ᵥ da J p), ?_⟩
      rw [fderiv_decompose,flatNormal]
      dsimp only
      abel
    · intro x
      have hx : v ⬝ᵥ fderiv ℝ J p x =
          x.1 * (v ⬝ᵥ du J p) + x.2 * (v ⬝ᵥ da J p) := by
        rw [fderiv_decompose,dotProduct_add,dotProduct_smul,dotProduct_smul]
        rfl
      simp only [flatNormal, sub_dotProduct, hx, smul_dotProduct, smul_eq_mul]
      unfold du da
      rw [hm,hm]
      ring

theorem second_deriv (hab : a < b) (h : ContDiff ℝ ∞ J) (he : EqOn K J (Relative.strip a b))
    (hp : p ∈ Relative.strip a b) (v w : Plane) :
    iteratedFDerivWithin ℝ 2 K (Relative.strip a b) p ![v,w] =
      fderiv ℝ (fun x => fderiv ℝ J x w) p v := by
  have hd := (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p
  rw [iteratedFDerivWithin_congr he hp, iteratedFDerivWithin_eq_iteratedFDeriv
    (Relative.strip_uniqueDiff hab) ((h.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) hp,
    iteratedFDeriv_two_apply]
  simp only [fderiv_clm_apply hd (differentiableAt_const _), fderiv_const_apply,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  rfl

theorem regular_iff (hab : a < b) (h : ContDiff ℝ ∞ J) (he : EqOn K J (Relative.strip a b))
    (hm : ∀ p ∈ Relative.strip a b, flatMetric J p) :
    Relative.regular a b K ↔ ∀ p ∈ Relative.strip a b, validAt J p := by
  unfold Relative.regular
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  simp only [second_deriv hab h he hp, normalPart_iff hab h he hp (hm p hp),
    validAt, hm p hp, true_and]
  constructor
  · rintro ⟨_,_,_,rfl,rfl,rfl,h'⟩
    exact h'
  · exact fun h' => ⟨_,_,_,rfl,rfl,rfl,h'⟩

end Manuscript.Join
