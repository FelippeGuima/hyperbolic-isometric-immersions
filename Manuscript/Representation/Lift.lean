import Manuscript.Representation.Inverse
import Manuscript.Relative.Symmetry

/-! The lifted scalar formulas give smooth tame maps with values in the
closed equivariant subspaces. The value outside the chosen open
neighborhood is irrelevant and is set to zero. -/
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

variable {m : ℕ} [NeZero m]

abbrev FlatParity (a b : ℝ) (m : ℕ) [NeZero m] := paritySpace a b (flatFields a b) m

def parityInclusion (a b : ℝ) (m : ℕ) [NeZero m] :
    FlatParity a b m →ₗ[ℝ] (Fin m → scalars a b) where
  toFun f i := flatInclusion a b (f.val i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def parityGrade (h : a < b) (m : ℕ) [NeZero m] (k : ℕ) :
    Seminorm ℝ (FlatParity a b m) :=
  (piGrade (Fin m) (scale h) k).comp (parityInclusion a b m)

local instance (priority := high) parity_top [uS : UniformSpace ↥(FlatParity a b m)] :
    TopologicalSpace ↥(FlatParity a b m) := uS.toTopologicalSpace

theorem lift_parity [UniformSpace ↥(FlatParity a b m)]
    (ht : tameSpace.{0,0} (parityGrade C.lt m)) (hu : IsOpen C.region)
    {f : Fin m → E → Plane → ℝ} (hf : ∀ i, Rep C (f i) True)
    (he : ∀ x ∈ C.region, ∀ p ∈ strip a b, ∀ i,
      f i x (reflect p) = (if i = 1 then -1 else 1) * f i x p) :
    ∃ L : E → FlatParity a b m,
      (∀ n, SmoothTo n (fun k x => C.grade k x) (fun k y => parityGrade C.lt m k y) C.region L) ∧
      ∀ x ∈ C.region, ∀ p ∈ strip a b, ∀ i, ((L x).val i).val p = f i x p := by
  classical
  haveI := C.source.2.1
  haveI := C.source.2.2.2.1
  unfold Rep at hf
  choose A ha hb using hf
  let w (x : E) (hx : x ∈ C.region) : Fin m → flatFields a b := fun i =>
    ⟨(A i x).val,mem_flatFields.mpr ⟨(A i x).property,(hb i x hx).2 trivial⟩⟩
  have hw (x : E) (hx : x ∈ C.region) : w x hx ∈ FlatParity a b m := by
    intro i p hp
    change (A i x).val (reflect p) = if i = 1 then -(A i x).val p else (A i x).val p
    rw [(hb i x hx).1 hp,(hb i x hx).1 (show reflect p ∈ strip a b from hp),he x hx p hp]
    split <;> simp
  let L : E → FlatParity a b m := fun x => if hx : x ∈ C.region then ⟨w x hx,hw x hx⟩ else 0
  refine ⟨L,fun n => ?_,fun x hx p hp i => ?_⟩
  · refine SmoothTo.lift C.source ht (C.target.pi (Fin m)) (parityInclusion a b m)
      (fun _ _ => rfl) ?_
    apply SmoothTo.pi _ C.source.grading C.target
    intro i
    refine ((ha i n).mono hu (subset_univ _)).congr ?_
    intro x hx
    simp only [L,dif_pos hx]
    rfl
  · simp only [L,dif_pos hx]
    exact (hb i x hx).1 hp

end Manuscript.Relative
