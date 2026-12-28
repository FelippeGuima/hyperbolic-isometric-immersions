import Manuscript.Representation.Metric

/-! Subtract the variation in the first component. The difference of
the two first variations is the variation with base equal to the flat
field V, so it has vanishing boundary jets. -/
noncomputable section
namespace Manuscript.Relative
open Set Hamilton
open scoped ContDiff
open HyperbolicSpace.Annulus (Surface du da du_smooth da_smooth frame denominator
  IsPeriodic IsEquivariant IsInvariant metricVariation linearInverse)

variable {a b : ℝ}

def residual (h : a < b) (q : Point a b) (d : Data a b) : Entries :=
  tensorExt h d.2 - metricVariation (displacement h q) (fieldExt h d.1)

theorem variation_symm (J K : Surface) : metricVariation J K = metricVariation K J := by
  funext i p
  fin_cases i
  · exact congrArg (fun t : ℝ => 2*t) (dotProduct_comm (du J p) (du K p))
  · change du J p ⬝ᵥ da K p + da J p ⬝ᵥ du K p =
      du K p ⬝ᵥ da J p + da K p ⬝ᵥ du J p
    rw [dotProduct_comm (du J p),dotProduct_comm (da J p),add_comm]
  · exact congrArg (fun t : ℝ => 2*t) (dotProduct_comm (da J p) (da K p))

theorem dot_smooth {J K : Surface} (hj : ContDiff ℝ ∞ J) (hk : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ (fun p => J p ⬝ᵥ K p) := by
  unfold dotProduct
  exact ContDiff.sum (fun i _ => (contDiff_pi.mp hj i).mul (contDiff_pi.mp hk i))

theorem variation_smooth {J K : Surface} (hj : ContDiff ℝ ∞ J) (hk : ContDiff ℝ ∞ K)
    (i : Fin 3) : ContDiff ℝ ∞ (metricVariation J K i) := by
  fin_cases i
  · exact contDiff_const.mul (dot_smooth (du_smooth hj) (du_smooth hk))
  · exact (dot_smooth (du_smooth hj) (da_smooth hk)).add
      (dot_smooth (da_smooth hj) (du_smooth hk))
  · exact contDiff_const.mul (dot_smooth (da_smooth hj) (da_smooth hk))

theorem residual_smooth (h : a < b) (q : Point a b) (d : Data a b) (i : Fin 3) :
    ContDiff ℝ ∞ (residual h q d i) :=
  (tensorExt_smooth h d.2 i).sub (variation_smooth (displacement_smooth h q)
    (fieldExt_smooth h d.1) i)

theorem residual_invariant (h : a < b) (q : Point a b) (d : Data a b) :
    IsInvariant (residual h q d) :=
  invariant_sub (tensorExt_invariant h d.2) (variation_invariant (displacement_smooth h q)
    (displacement_equiv h q) (fieldExt_smooth h d.1) (fieldExt_equivariant h d.1))

theorem residual_linear (h : a < b) (q : Point a b) (d e : Data a b) (t : ℝ) :
    residual h q (t • d + e) = t • residual h q d + residual h q e := by
  simp only [residual,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    map_add,map_smul,variation_linear _ (fieldExt_smooth h d.1) (fieldExt_smooth h e.1),
    smul_sub]
  abel

def solution (h : a < b) (q : Point a b) (d : Data a b) :=
  linearInverse (moved h q) (residual h q d)

theorem solution_equiv (h : a < b) {q : Point a b} {δ : ℝ} (hδ : 0 < δ)
    (hm : Margin a b δ (moved h q)) (d : Data a b) {p : Plane} (hp : p ∈ strip a b) (i : Fin 4) :
    solution h q d (reflect p) i = (if i = 1 then -1 else 1) * solution h q d p i :=
  linearInverse_equivariant_on (moved_smooth h q) (moved_periodic h q)
    (residual_smooth h q d) (moved_equiv h q) (residual_invariant h q d) (hm.good hδ) hp i

theorem solution_linear (h : a < b) {q : Point a b} {δ : ℝ} (hδ : 0 < δ)
    (hm : Margin a b δ (moved h q)) (d e : Data a b) {p : Plane} (hp : p ∈ strip a b) (t : ℝ) :
    solution h q (t • d + e) p = t • solution h q d p + solution h q e p := by
  rw [solution,residual_linear]
  exact linearInverse_linear_on (moved_smooth h q) (moved_periodic h q)
    (residual_smooth h q d) (residual_smooth h q e) (hm.good hδ) hp t

end Manuscript.Relative
