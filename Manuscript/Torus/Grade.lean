import Mathlib

/-! Finite Cᵏ gradings on subspaces of smooth functions with bounded derivatives.
The upper bound formulation includes the zero seminorm, including on an empty set. -/
noncomputable section
namespace Manuscript.Grading
open Set
open scoped ContDiff

abbrev Plane := ℝ × ℝ
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {s : Set Plane} {k : ℕ} {f : Plane → Y} {C : ℝ}

def upper (s : Set Plane) (k : ℕ) (f : Plane → Y) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ i ≤ k, ∀ p ∈ s, ‖iteratedFDerivWithin ℝ i f s p‖ ≤ C

def value (s : Set Plane) (k : ℕ) (f : Plane → Y) : ℝ := sInf {C | upper s k f C}

theorem upper.le (h : upper s k f C) : value s k f ≤ C :=
  csInf_le (show BddBelow {C | upper s k f C} from ⟨0,fun _ hu => hu.1⟩) h

theorem upper_value (h : ∃ C, upper s k f C) : upper s k f (value s k f) :=
  ⟨le_csInf h (fun _ hc => hc.1),fun i hi p hp => le_csInf h (fun _ hc => hc.2 i hi p hp)⟩

structure OnSpace (s : Set Plane) (V : Submodule ℝ (Plane → Y)) : Prop where
  unique : UniqueDiffOn ℝ s
  smooth : ∀ f : V, ContDiffOn ℝ ∞ (f : Plane → Y) s
  bounded : ∀ (k : ℕ) (f : V), ∃ C, upper s k (f : Plane → Y) C

namespace OnSpace
variable {V : Submodule ℝ (Plane → Y)} (h : OnSpace s V)

def norm (k : ℕ) : Seminorm ℝ V := by
  refine Seminorm.ofSMulLE (fun f : V => value s k (f : Plane → Y)) ?_ ?_ ?_
  · apply le_antisymm _ (upper_value (h.bounded k 0)).1
    exact upper.le ⟨le_rfl,fun i hi p hp => by
      change ‖iteratedFDerivWithin ℝ i (fun _ => (0:Y)) s p‖ ≤ 0
      simp [iteratedFDerivWithin_zero_fun]⟩
  · intro f g
    have hf := upper_value (h.bounded k f)
    have hg := upper_value (h.bounded k g)
    refine upper.le ⟨add_nonneg hf.1 hg.1,fun i hi p hp => ?_⟩
    change ‖iteratedFDerivWithin ℝ i ((f : Plane → Y) + (g : Plane → Y)) s p‖ ≤ _
    rw [iteratedFDerivWithin_add_apply (contDiffOn_infty.mp (h.smooth f) i p hp)
      (contDiffOn_infty.mp (h.smooth g) i p hp) h.unique hp]
    exact (norm_add_le _ _).trans (add_le_add (hf.2 i hi p hp) (hg.2 i hi p hp))
  · intro r f
    have hf := upper_value (h.bounded k f)
    refine upper.le ⟨mul_nonneg (norm_nonneg _) hf.1,fun i hi p hp => ?_⟩
    change ‖iteratedFDerivWithin ℝ i (r • (f : Plane → Y)) s p‖ ≤ _
    rw [iteratedFDerivWithin_const_smul_apply (contDiffOn_infty.mp (h.smooth f) i p hp)
      h.unique hp,norm_smul]
    exact mul_le_mul_of_nonneg_left (hf.2 _ hi p hp) (norm_nonneg _)

theorem bound (k : ℕ) (f : V) : upper s k (f : Plane → Y) (h.norm k f) :=
  upper_value (h.bounded k f)

theorem mono (f : V) : Monotone (fun k => h.norm k f) := by
  intro i j hij
  have hu := h.bound j f
  exact upper.le ⟨hu.1,fun l hl => hu.2 l (hl.trans hij)⟩

end OnSpace
end Manuscript.Grading
