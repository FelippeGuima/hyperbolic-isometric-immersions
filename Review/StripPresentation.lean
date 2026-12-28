import HyperbolicSpace.Definitions
noncomputable section
open Set Filter Topology
open scoped ContDiff Real
open HyperbolicSpace HyperbolicSpace.Blocks
namespace Manuscript.Cyclic

/-- The explicit case eliminator used in the frozen type gives precisely
the coordinate expression in the independent review. -/
theorem strip_presentation (n : ℕ) : (
    let L := width (n+1)
    ∃ η > (0:ℝ), 2*η < L ∧ ∃ a > (0:ℝ), ∃ (G : Point (n+1) → Target (n+1)) (v : Target (n+1)),
      (∃ V : HyperbolicSpace.Annulus.Surface, ∀ p, G p =
        blockMap (n+1) (fun i => match i with
        | none => ![V (p.1,p.2 0) 2, V (p.1,p.2 0) 3]
        | some j => if j = 0 then ![V (p.1,p.2 0) 0,V (p.1,p.2 0) 1]
          else circle (a * scale j) 0 p.1 (p.2 j))) ∧
      ContDiff ℝ ∞ (glue L G (P (Q n) v)) ∧ Isometric (glue L G (P (Q n) v)) ∧
      BoundedForm (glue L G (P (Q n) v)) ∧ Periods (periods a) G ∧
      (∀ p, p.1 ∈ Ioo (-η) (L+η) → onStrip G p) ∧
      (∀ p, |p.1| < η → G (D (n+1) L p) = P (Q n) v (G p)) ∧
      (∀ (k : ℤ) p, p.1 ∈ Ioo (-η) (L+η) →
        glue L G (P (Q n) v) ((D (n+1) L ^ k) p) = (P (Q n) v ^ k) (G p)) ∧
      ∀ j : ℕ, ∃ C : ℝ, ∀ p, p.1 ∈ Icc 0 L → ∑ I, ‖formJet G j I p‖^2 ≤ C) ↔ (
    let L := width (n+1)
    ∃ η > (0:ℝ), 2*η < L ∧ ∃ a > (0:ℝ), ∃ (G : Point (n+1) → Target (n+1)) (v : Target (n+1)),
      (∃ V : HyperbolicSpace.Annulus.Surface, ∀ p, G p =
        blockMap (n+1) (fun i => Option.casesOn (motive := fun _ => Pair) i
          ![V (p.1,p.2 0) 2, V (p.1,p.2 0) 3]
          (fun j => if j = 0 then ![V (p.1,p.2 0) 0,V (p.1,p.2 0) 1]
            else circle (a * scale j) 0 p.1 (p.2 j)))) ∧
      ContDiff ℝ ∞ (glue L G (P (Q n) v)) ∧ Isometric (glue L G (P (Q n) v)) ∧
      BoundedForm (glue L G (P (Q n) v)) ∧ Periods (periods a) G ∧
      (∀ p, p.1 ∈ Ioo (-η) (L+η) → onStrip G p) ∧
      (∀ p, |p.1| < η → G (D (n+1) L p) = P (Q n) v (G p)) ∧
      (∀ (k : ℤ) p, p.1 ∈ Ioo (-η) (L+η) →
        glue L G (P (Q n) v) ((D (n+1) L ^ k) p) = (P (Q n) v ^ k) (G p)) ∧
      ∀ j : ℕ, ∃ C : ℝ, ∀ p, p.1 ∈ Icc 0 L → ∑ I, ‖formJet G j I p‖^2 ≤ C) := by
  constructor <;> rintro ⟨η,hη,hl,a,ha,G,v,⟨V,hV⟩,rest⟩ <;>
    refine ⟨η,hη,hl,a,ha,G,v,⟨V,?_⟩,rest⟩ <;> intro p <;> rw [hV p] <;>
    apply congrArg (blockMap (n+1)) <;> funext i <;> cases i <;> rfl

end Manuscript.Cyclic
