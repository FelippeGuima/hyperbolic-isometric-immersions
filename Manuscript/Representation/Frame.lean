import Manuscript.Representation.Calculus
import Manuscript.Representation.Matrix
import HyperbolicSpace.LinearSymmetry

/-! The annular metric variation and the four-row frame. -/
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

def SurfaceRep (C : Chart a b E) (J : E → Surface) (P : Prop := False) :=
  ∀ i, Rep C (fun x p => J x p i) P

namespace SurfaceRep

theorem forget (h : SurfaceRep C J P) : SurfaceRep C J := fun i => (h i).forget

theorem restrict (h : SurfaceRep C J P) {V : Set E} (hv : V ⊆ C.region) :
    SurfaceRep {C with region := V} J P := fun i => (h i).restrict hv

theorem radial (h : SurfaceRep C J P) (hj : ∀ x, ContDiff ℝ ∞ (J x)) :
    SurfaceRep C (fun x => du (J x)) P := by
  intro i
  apply ((h i).diff (1,0) (fun x _ p _ => differentiableAt_pi.mp
    ((hj x).differentiable (by simp) p) i)).congr
  exact fun x _ p _ => (du_apply (hj x) p i).symm

theorem angular (h : SurfaceRep C J P) (hj : ∀ x, ContDiff ℝ ∞ (J x)) :
    SurfaceRep C (fun x => da (J x)) P := by
  intro i
  apply ((h i).diff (0,1) (fun x _ p _ => differentiableAt_pi.mp
    ((hj x).differentiable (by simp) p) i)).congr
  exact fun x _ p _ => (da_apply (hj x) p i).symm

theorem dot (h : SurfaceRep C J) (h' : SurfaceRep C K P) :
    Rep C (fun x p => J x p ⬝ᵥ K x p) P :=
  Rep.sum Finset.univ (u := fun i x p => J x p i * K x p i) fun i => (h i).mulRight (h' i)

theorem variation (h : SurfaceRep C J) (h' : SurfaceRep C K P)
    (hj : ∀ x, ContDiff ℝ ∞ (J x)) (hk : ∀ x, ContDiff ℝ ∞ (K x)) (i : Fin 3) :
    Rep C (fun x => metricVariation (J x) (K x) i) P := by
  have hu := h.radial hj
  have ha := h.angular hj
  have hv := h'.radial hk
  have hb := h'.angular hk
  fin_cases i
  · exact (Rep.const C 2).mulRight (hu.dot hv)
  · exact (hu.dot hb).add (ha.dot hv)
  · exact (Rep.const C 2).mulRight (ha.dot hb)

theorem row (h : SurfaceRep C J) (hj : ∀ x, ContDiff ℝ ∞ (J x)) (i j : Fin 4) :
    Rep C (fun x p => frame (J x) p i j) := by
  have hu := h.radial hj
  have ha := h.angular hj
  fin_cases i
  · exact hu j
  · exact ha j
  · exact hu.radial (fun x => du_smooth (hj x)) j
  · exact ha.angular (fun x => da_smooth (hj x)) j

theorem frame_det (h : SurfaceRep C J) (hj : ∀ x, ContDiff ℝ ∞ (J x)) :
    Rep C (fun x p => (frame (J x) p).det) := Rep.det (h.row hj)

variable {δ : ℝ}

theorem frame_inv (h : SurfaceRep C J) (hj : ∀ x, ContDiff ℝ ∞ (J x))
    (hδ : 0 < δ) (hd : ∀ x ∈ C.region, ∀ p ∈ strip a b, δ ≤ |(frame (J x) p).det|)
    (i j : Fin 4) : Rep C (fun x p => (frame (J x) p)⁻¹ i j) :=
  Rep.matrix_inv (n := 3) (h.row hj) hδ hd i j

theorem coeff (h : SurfaceRep C J) (hj : ∀ x, ContDiff ℝ ∞ (J x))
    (hδ : 0 < δ) (hd : ∀ x ∈ C.region, ∀ p ∈ strip a b, δ ≤ |(frame (J x) p).det|)
    (i : Fin 4) : Rep C (fun x => coefficient (J x) i) := by
  have hm := (h.angular hj).radial fun x => da_smooth (hj x)
  change Rep C (fun x p => coefficient (J x) i p)
  simp only [coefficient,Matrix.vecMul,dotProduct]
  apply Rep.sum
  exact fun j => (hm j).mul (h.frame_inv hj hδ hd j i)

theorem denom (h : SurfaceRep C J) (hj : ∀ x, ContDiff ℝ ∞ (J x))
    (hδ : 0 < δ) (hd : ∀ x ∈ C.region, ∀ p ∈ strip a b, δ ≤ |(frame (J x) p).det|) :
    Rep C (fun x => denominator (J x)) :=
  (Rep.const C 1).sub (((Rep.const C 4).mul (h.coeff hj hδ hd 2)).mul (h.coeff hj hδ hd 3))

end SurfaceRep
end Manuscript.Relative
