import HyperbolicSpace.Definitions
import Manuscript.Preliminaries.Compatibility
import Manuscript.Relative.Regular

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! # The normalized annihilator in the coordinates of §2 -/

noncomputable section
open scoped ContDiff RealInnerProductSpace Matrix
open HyperbolicSpace.Annulus HyperbolicPlane.Preliminaries
open HyperbolicPlane (partialD)
namespace Manuscript.Relative
open private frame_mul frame_iff from Manuscript.Relative.Regular
namespace Normalization

variable {J : Surface} {p : Plane}

private theorem d_euclidean (J : Surface) (p v : Plane) :
    fderiv ℝ (euclidean J) p v = e (fderiv ℝ J p v) := by
  rw [euclidean,e.comp_fderiv]
  rfl

private theorem radial_map (J : Surface) :
    partialD 0 (euclidean J) = euclidean (du J) :=
  funext fun p => d_euclidean J p (1,0)

private theorem angular_map (J : Surface) :
    partialD 1 (euclidean J) = euclidean (da J) :=
  funext fun p => d_euclidean J p (0,1)

private theorem mixed (hd : (frame J p).det ≠ 0) :
    partialD 0 (partialD 1 (euclidean J)) p =
      fderiv ℝ (euclidean J) p (coefficient J 0 p,coefficient J 1 p) +
      coefficient J 2 p • partialD 0 (partialD 0 (euclidean J)) p +
      coefficient J 3 p • partialD 1 (partialD 1 (euclidean J)) p := by
  have he := frame_mul J p (du (da J) p ᵥ* (frame J p)⁻¹)
  rw [Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.vecMul_one] at he
  simp only [radial_map,angular_map,d_euclidean]
  unfold euclidean
  simp only [Function.comp_apply]
  rw [he,map_add,map_add,map_smul,map_smul]
  rfl

private theorem no_normal_tangent {F : HyperbolicPlane.Surface} {v : Plane}
    (hi : Function.Injective (fderiv ℝ F p))
    (hn : fderiv ℝ F p v ∈ HyperbolicPlane.Preliminaries.normal F p) : v = 0 := by
  have ho := (mem_normal F p _).mp hn
  apply (injective_iff_map_eq_zero _).mp hi
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  conv_lhs => arg 3; rw [differential_apply]
  simp only [inner_add_right,real_inner_smul_right,ho,mul_zero,add_zero]

theorem christoffel_mixed (hJ : ContDiff ℝ ∞ J) (hd : (frame J p).det ≠ 0) :
    christoffel (euclidean J) p 0 1 = (coefficient J 0 p,coefficient J 1 p) +
      coefficient J 2 p • christoffel (euclidean J) p 0 0 +
      coefficient J 3 p • christoffel (euclidean J) p 1 1 := by
  let F := euclidean J
  have hs : ContDiff ℝ ∞ F := e.contDiff.comp hJ
  have hi : Function.Injective (fderiv ℝ F p) := by
    intro v w hvw
    unfold F at hvw
    rw [d_euclidean,d_euclidean] at hvw
    exact (frame_iff.mp hd).1 (e.injective hvw)
  have he := mixed hd
  rw [gauss_formula hs.contDiffAt,gauss_formula hs.contDiffAt,
    gauss_formula hs.contDiffAt] at he
  apply sub_eq_zero.mp
  apply no_normal_tangent hi
  let N := HyperbolicPlane.Preliminaries.normal F p
  have hn : coefficient J 2 p • forms F p 0 + coefficient J 3 p • forms F p 2 -
      forms F p 1 ∈ N :=
    N.sub_mem (N.add_mem (N.smul_mem _ (forms_mem hi 0)) (N.smul_mem _ (forms_mem hi 2)))
      (forms_mem hi 1)
  refine Eq.mpr (congrArg (· ∈ N) ?_) hn
  rw [map_sub,map_add,map_add,map_smul,map_smul]
  simp [forms,F]
  unfold F at he
  rw [eq_sub_of_add_eq he]
  module

theorem christoffel_symm (hJ : ContDiff ℝ ∞ J) :
    christoffel (euclidean J) p 1 0 = christoffel (euclidean J) p 0 1 := by
  have hs : ContDiff ℝ ∞ (euclidean J) := e.contDiff.comp hJ
  unfold christoffel
  congr 1
  funext k
  rw [HyperbolicPlane.Gauss.lower_induced hs.contDiffAt,
    HyperbolicPlane.Gauss.lower_induced hs.contDiffAt,
    HyperbolicPlane.DifferentialInverse.partial_commute hs.contDiffAt 1 0]

theorem annihilates (hJ : ContDiff ℝ ∞ J) (hd : (frame J p).det ≠ 0) :
    shape (euclidean J) p (S J p) = 0 := by
  have hs : ContDiff ℝ ∞ (euclidean J) := e.contDiff.comp hJ
  have he := mixed hd
  rw [gauss_formula hs.contDiffAt,gauss_formula hs.contDiffAt,
    gauss_formula hs.contDiffAt,christoffel_mixed hJ hd,
    map_add,map_add,map_smul,map_smul] at he
  simp [shape,S,forms]
  rw [eq_sub_of_add_eq' he]
  module

theorem inverse_pair (hd : (frame J p).det ≠ 0) (h : HyperbolicSpace.Annulus.Tensor) :
    paired (euclidean J) (euclidean (linearInverse J h)) p =
      ![scalarV J h p, scalarWeight J p * scalarV J h p] := by
  have hdot (x y : Ambient) : ⟪e x,e y⟫ = y ⬝ᵥ x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    rfl
  funext i
  fin_cases i
  · change ⟪e (linearInverse J h p),partialD 0 (euclidean J) p⟫ = scalarV J h p
    rw [radial_map]
    exact (hdot _ _).trans (congrFun (linearInverse_pairings hd h) 0)
  · change ⟪e (linearInverse J h p),partialD 1 (euclidean J) p⟫ =
      scalarWeight J p * scalarV J h p
    rw [angular_map]
    exact (hdot _ _).trans (congrFun (linearInverse_pairings hd h) 1)

end Normalization
end Manuscript.Relative
