import Manuscript.Hamilton.Calculus.Lift
import Manuscript.Relative.FlatTame

/-! The two vector spaces and the space of symmetric tensors in the relative
annulus problem. In each case precisely component 1 is odd in the angle.
The tensor coordinates are (00,01,11). -/

noncomputable section
namespace Manuscript.Relative
open Hamilton

def paritySpace (a b : ℝ) (S : Submodule ℝ (Plane → ℝ)) (n : ℕ) [NeZero n] :
    Submodule ℝ (Fin n → S) where
  carrier := {f | ∀ (i : Fin n) (p : Plane), p ∈ strip a b →
    (f i).val (reflect p) = if i = 1 then -(f i).val p else (f i).val p}
  zero_mem' := by intro i p hp; simp
  add_mem' := by
    intro f g hf hg i p hp
    change (f i).val _ + (g i).val _ = if _ then -((f i).val p + (g i).val p)
      else (f i).val p + (g i).val p
    rw [hf i p hp, hg i p hp]
    split <;> ring
  smul_mem' := by
    intro c f hf i p hp
    change c * (f i).val _ = if _ then -(c * (f i).val p) else c * (f i).val p
    rw [hf i p hp]
    split <;> ring

def equivariantFields (a b : ℝ) := paritySpace a b (scalars a b) 4
def flatEquivariant (a b : ℝ) := paritySpace a b (flatFields a b) 4
def flatTensors (a b : ℝ) := paritySpace a b (flatFields a b) 3

variable {a b : ℝ}

theorem mem_equivariantFields {f : Fin 4 → scalars a b} :
    f ∈ equivariantFields a b ↔ ∀ i p, p ∈ strip a b →
      (f i).val (reflect p) = if i = 1 then -(f i).val p else (f i).val p := Iff.rfl

theorem mem_flatEquivariant {f : Fin 4 → flatFields a b} :
    f ∈ flatEquivariant a b ↔ ∀ i p, p ∈ strip a b →
      (f i).val (reflect p) = if i = 1 then -(f i).val p else (f i).val p := Iff.rfl

theorem mem_flatTensors {f : Fin 3 → flatFields a b} :
    f ∈ flatTensors a b ↔ ∀ i p, p ∈ strip a b →
      (f i).val (reflect p) = if i = 1 then -(f i).val p else (f i).val p := Iff.rfl

def equivariantFieldsGrade (h : a < b) (k : ℕ) : Seminorm ℝ (equivariantFields a b) :=
  (piGrade (Fin 4) (scalarGrading h).norm k).comp (equivariantFields a b).subtype

def flatEquivariantGrade (h : a < b) (k : ℕ) : Seminorm ℝ (flatEquivariant a b) :=
  (piGrade (Fin 4) (flatGrading h).norm k).comp (flatEquivariant a b).subtype

def flatTensorsGrade (h : a < b) (k : ℕ) : Seminorm ℝ (flatTensors a b) :=
  (piGrade (Fin 3) (flatGrading h).norm k).comp (flatTensors a b).subtype

def flatEquivariantInclusion (a b : ℝ) : flatEquivariant a b →ₗ[ℝ] (Fin 4 → scalars a b) where
  toFun f i := flatInclusion a b (f.val i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def flatTensorsInclusion (a b : ℝ) : flatTensors a b →ₗ[ℝ] (Fin 3 → scalars a b) where
  toFun f i := flatInclusion a b (f.val i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem equivariantFieldsInclusion_norm (h : a < b) (k : ℕ) (f : equivariantFields a b) :
    equivariantFieldsGrade h k f = piGrade (Fin 4) (scalarGrading h).norm k f.val := rfl

theorem flatEquivariantInclusion_norm (h : a < b) (k : ℕ) (f : flatEquivariant a b) :
    flatEquivariantGrade h k f =
      piGrade (Fin 4) (scalarGrading h).norm k (flatEquivariantInclusion a b f) := rfl

theorem flatTensorsInclusion_norm (h : a < b) (k : ℕ) (f : flatTensors a b) :
    flatTensorsGrade h k f =
      piGrade (Fin 3) (scalarGrading h).norm k (flatTensorsInclusion a b f) := rfl

end Manuscript.Relative
