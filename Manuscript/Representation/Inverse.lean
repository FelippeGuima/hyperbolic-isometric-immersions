import Manuscript.Representation.Coefficients
import Manuscript.Relative.LocalInverse

/-! The inverse is built from smooth substitutions, derivatives and
one-dimensional integration. Every term depending on flat data retains
vanishing jets, even when derivatives fall on its coefficients. -/
noncomputable section
namespace Manuscript.Relative
open Set Hamilton
open scoped ContDiff
attribute [local instance high] scalar_top

variable {a b : ℝ} [UniformSpace ↥(scalars a b)]
  {E : Type} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
open HyperbolicSpace.Annulus (Surface du da du_apply da_apply du_smooth da_smooth
  frame coefficient scalarWeight denominator scalarQ scalarF scalarV frameData linearInverse
  metricVariation IsPeriodic IsEquivariant IsInvariant)
variable {C : Chart a b E} {J K : E → Surface} {P : Prop}
namespace RegularFamily
variable {δ : ℝ} {D : E → Entries}

theorem scalar_solution (h : RegularFamily C J δ) (hd : TensorRep C D P)
    (hi : ∀ x, IsInvariant (D x)) :
    Rep C (fun x => scalarV (J x) (D x)) P :=
  (h.forcing hd).angular h.drift
    (fun x hx p hp => scalarF_odd_on (h.smooth x) (h.equiv x) (hi x)
      (h.valid x hx) (u := p.1) hp p.2)
    (fun x hx p hp => scalarQ_odd_on (h.smooth x) (h.periodic x) (h.equiv x)
      (h.valid x hx) (u := p.1) hp p.2)

theorem pairings (h : RegularFamily C J δ) (hd : TensorRep C D P)
    (hs : ∀ x i, ContDiff ℝ ∞ (D x i)) (hi : ∀ x, IsInvariant (D x)) (i : Fin 4) :
    Rep C (fun x p => frameData (J x) (D x) p i) P := by
  have hv := h.scalar_solution hd hi
  have hw := h.weight.mulRight hv
  have hv' (x : E) (hx : x ∈ C.region) (p : Plane) (hp : p ∈ strip a b) :=
    scalarV_smoothAt_on (h.smooth x) (h.periodic x) (hs x) (h.valid x hx) hp
  fin_cases i
  · exact hv
  · exact hw
  · exact (hv.diff (1,0) (fun x hx p hp => (hv' x hx p hp).differentiableAt
      (by simp))).sub ((hd 0).div_const 2)
  · exact (hw.diff (0,1) (fun x hx p hp =>
      ((h.weight_smooth x hx p hp).mul (hv' x hx p hp)).differentiableAt
        (by simp))).sub ((hd 2).div_const 2)

theorem solve (h : RegularFamily C J δ) (hd : TensorRep C D P)
    (hs : ∀ x i, ContDiff ℝ ∞ (D x i)) (hi : ∀ x, IsInvariant (D x)) :
    SurfaceRep C (fun x => linearInverse (J x) (D x)) P := by
  intro i
  simp only [linearInverse,Matrix.mulVec,dotProduct]
  apply Rep.sum
  exact fun j => (h.rep.frame_inv h.smooth h.pos h.frame_margin i j).mulRight
    (h.pairings hd hs hi j)

end RegularFamily
end Manuscript.Relative
