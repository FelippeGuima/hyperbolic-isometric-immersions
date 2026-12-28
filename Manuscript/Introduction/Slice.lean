import HyperbolicSpace.Definitions
import HyperbolicSpace.FrameSanity

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! A horizontal coordinate slice of horospherical space is a totally
geodesic copy of H². The differential identifies the orthonormal frames
and their covariant derivatives, with no ambient normal component. -/
noncomputable section
open scoped ContDiff
open HyperbolicSpace
namespace Manuscript.Slice

variable {r : ℕ}

def inclusion (i : Fin r) : Point 1 →L[ℝ] Point r :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (p.1,fun j => if i = j then p.2 0 else 0)
      map_add' := by intro p q; ext j <;> simp [ite_add_ite]
      map_smul' := by intro t p; ext j <;> simp [mul_ite] }

theorem embed_eq (i : Fin r) (c : Fin r → ℝ) :
    embed i c = fun p => inclusion i p + embed i c 0 := by
  funext p
  ext j
  · exact (add_zero p.1).symm
  · change (if i = j then p.2 0 else c j) =
      (if i = j then p.2 0 else 0) + (if i = j then 0 else c j)
    split <;> simp

theorem smooth (i : Fin r) (c : Fin r → ℝ) : ContDiff ℝ ∞ (embed i c) := by
  rw [embed_eq]
  exact (inclusion i).contDiff.add contDiff_const

theorem isEmbedding (i : Fin r) (c : Fin r → ℝ) : Topology.IsEmbedding (embed i c) := by
  let g : Point r → Point 1 := fun q => (q.1,fun _ => q.2 i)
  have hg : Continuous g := by unfold g; fun_prop
  have hl : Function.LeftInverse g (embed i c) := by
    intro p
    ext j
    · rfl
    · fin_cases j; simp [g,embed]
  exact hl.isEmbedding hg (smooth i c).continuous

theorem derivative (i : Fin r) (c : Fin r → ℝ) (p : Point 1) :
    fderiv ℝ (embed i c) p = inclusion i := by
  rw [embed_eq]
  exact ((inclusion i).hasFDerivAt.add_const _).fderiv

theorem induced_metric (i : Fin r) (c : Fin r → ℝ) (p v w : Point 1) :
    metric (embed i c p) (fderiv ℝ (embed i c) p v) (fderiv ℝ (embed i c) p w) =
    metric p v w := by
  rw [derivative]
  change v.1*w.1 + Real.exp (2*p.1) * ∑ j : Fin r,
      (if i = j then v.2 0 else 0) * (if i = j then w.2 0 else 0) = _
  simp [metric,ite_mul]

theorem frame (i : Fin r) (c : Fin r → ℝ) (p : Point 1) (a : Axis 1) :
    fderiv ℝ (embed i c) p (basisVector p a) = basisVector (embed i c p) (axis i a) := by
  rw [derivative]
  cases a with
  | none =>
    ext j
    · rfl
    · change (if i = j then (0:ℝ) else 0) = 0
      simp
  | some k =>
    fin_cases k
    ext j
    · rfl
    · change (if i = j then (if (0 : Fin 1) = 0 then Real.exp (-p.1) else 0) else 0) = _
      simp [basisVector,axis,embed]

theorem totally_geodesic (i : Fin r) (c : Fin r → ℝ) (p : Point 1) (a b : Axis 1) :
    frameDerivative (embed i c p) (axis i a) (axis i b) =
      fderiv ℝ (embed i c) p (frameDerivative p a b) := by
  simp only [frameDerivative,map_sum,map_smul,frame]
  cases a with
  | none => simp [axis,connection]
  | some j =>
    fin_cases j
    cases b with
    | none => simp [Fintype.sum_option,axis,connection,ite_smul]
    | some k => fin_cases k; simp [Fintype.sum_option,axis,connection]

end Manuscript.Slice
