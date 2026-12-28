import Manuscript.Join.Extension
import Manuscript.Torus.Grade
import Manuscript.Seeley.Cylinder

/-! # Scalar fields on the closed annulus

We represent a field by the function which vanishes off its strip.
Only derivatives within the strip enter its grading. -/

noncomputable section
open Set
open scoped ContDiff
namespace Manuscript.Relative

def scalars (a b : ℝ) : Submodule ℝ (Plane → ℝ) where
  carrier := {f | smoothCylinder a b f ∧ ∀ p ∉ strip a b, f p = 0}
  zero_mem' := ⟨⟨contDiffOn_const,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨⟨hf,hp⟩,hz⟩ ⟨⟨hg,hq⟩,hw⟩
    exact ⟨⟨hf.add hg,fun p h => congrArg₂ (·+·) (hp p h) (hq p h)⟩,
      fun p h => by simp [hz p h,hw p h]⟩
  smul_mem' := by
    rintro r f ⟨⟨hf,hp⟩,hz⟩
    exact ⟨⟨hf.const_smul r,fun p h => congrArg (r • ·) (hp p h)⟩,
      fun p h => by simp [hz p h]⟩

variable {a b : ℝ}

theorem mem_scalars {f : Plane → ℝ} :
    f ∈ scalars a b ↔ smoothCylinder a b f ∧ ∀ p ∉ strip a b, f p = 0 := Iff.rfl

theorem strip_eq_band (a b : ℝ) : strip a b = Seeley.band a b :=
  Set.ext fun _ => Seeley.mem_band.symm

theorem scalar_smooth (f : scalars a b) : smoothCylinder a b (f : Plane → ℝ) :=
  (mem_scalars.mp f.property).1

theorem scalar_seeley (f : scalars a b) : Seeley.Smooth a b (f : Plane → ℝ) := by
  have h := scalar_smooth f
  rw [smoothCylinder,strip_eq_band] at h
  exact h

theorem scalar_zero (f : scalars a b) (p : Plane) (hp : p ∉ strip a b) : f.val p = 0 :=
  (mem_scalars.mp f.property).2 p hp

theorem scalar_ext {f g : scalars a b} (h : EqOn f.val g.val (strip a b)) : f = g := by
  apply Subtype.ext
  funext p
  by_cases hp : p ∈ strip a b
  · exact h hp
  · exact (scalar_zero f p hp).trans (scalar_zero g p hp).symm

theorem scalarGrading (h : a < b) : Grading.OnSpace (strip a b) (scalars a b) := by
  refine ⟨strip_uniqueDiff h,fun f => (scalar_smooth f).1,?_⟩
  intro k f
  rw [strip_eq_band]
  exact Seeley.Smooth.bounded h (scalar_seeley f) k

end Manuscript.Relative
