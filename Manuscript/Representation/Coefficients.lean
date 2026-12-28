import Manuscript.Representation.Margins

/-! Smooth tame coefficients on a common determinant neighborhood. -/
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

abbrev Entries := HyperbolicSpace.Annulus.Tensor

def TensorRep (C : Chart a b E) (D : E → Entries) (P : Prop := False) :=
  ∀ i, Rep C (fun x => D x i) P

structure RegularFamily (C : Chart a b E) (J : E → Surface) (δ : ℝ) : Prop where
  rep : SurfaceRep C J
  smooth : ∀ x, ContDiff ℝ ∞ (J x)
  periodic : ∀ x, IsPeriodic (J x)
  equiv : ∀ x, IsEquivariant (J x)
  pos : 0 < δ
  margins : ∀ x ∈ C.region, Margin a b δ (J x)

namespace RegularFamily

variable {δ : ℝ} {D : E → Entries}

theorem frame_margin (h : RegularFamily C J δ) :
    ∀ x ∈ C.region, ∀ p ∈ strip a b, δ ≤ |(frame (J x) p).det| :=
  fun x hx p hp => (h.margins x hx p hp).1

theorem denom_margin (h : RegularFamily C J δ) :
    ∀ x ∈ C.region, ∀ p ∈ strip a b, δ ≤ |denominator (J x) p| :=
  fun x hx p hp => (h.margins x hx p hp).2

theorem valid (h : RegularFamily C J δ) (x : E) (hx : x ∈ C.region) :
    ∀ p ∈ strip a b, (frame (J x) p).det ≠ 0 ∧ denominator (J x) p ≠ 0 :=
  (h.margins x hx).good h.pos

theorem coeff (h : RegularFamily C J δ) (i : Fin 4) :
    Rep C (fun x => coefficient (J x) i) :=
  h.rep.coeff h.smooth h.pos h.frame_margin i

theorem denom (h : RegularFamily C J δ) : Rep C (fun x => denominator (J x)) :=
  h.rep.denom h.smooth h.pos h.frame_margin

theorem weight (h : RegularFamily C J δ) : Rep C (fun x => scalarWeight (J x)) :=
  (Rep.const C 2).mul (h.coeff 2)

theorem weight_smooth (h : RegularFamily C J δ) (x : E) (hx : x ∈ C.region)
    (p : Plane) (hp : p ∈ strip a b) : ContDiffAt ℝ ∞ (scalarWeight (J x)) p :=
  HyperbolicSpace.Annulus.scalarWeight_smoothAt (h.smooth x).contDiffAt (h.valid x hx p hp).1

theorem drift (h : RegularFamily C J δ) : Rep C (fun x => scalarQ (J x)) := by
  have hd (v : Plane) := h.weight.diff v (fun x hx p hp =>
    (h.weight_smooth x hx p hp).differentiableAt (by simp))
  have he := ((h.coeff 0).add ((h.coeff 1).mul h.weight)).add ((h.coeff 3).mul (hd (0,1)))
  exact ((hd (1,0)).sub ((Rep.const C 2).mul he)).div h.denom h.pos h.denom_margin

theorem forcing (h : RegularFamily C J δ) (hd : TensorRep C D P) :
    Rep C (fun x => scalarF (J x) (D x)) P :=
  (((hd 1).sub ((h.coeff 2).mulRight (hd 0))).sub
    ((h.coeff 3).mulRight (hd 2))).div h.denom h.pos h.denom_margin

end RegularFamily
end Manuscript.Relative
