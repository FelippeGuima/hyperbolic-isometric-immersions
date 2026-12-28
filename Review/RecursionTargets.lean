import Review.RecursionSeeds

/-! Comparison for the full quantified targets. The two sides each use
the same family for every truncation L and all positive frequencies N.
The proof transports witnesses in both directions. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Filter Set Topology
open scoped ContDiff Real RealInnerProductSpace Matrix
open HyperbolicPlane.Profiles
open HyperbolicPlane.Profiles.Planar
namespace IndependentInverse.Recursion
variable {c Ω : ℝ} {χ root : ℝ → ℝ} {b L i N : ℕ} {t : ℝ}



open Planar.CollarRecursion
open IndependentApproximation (extendCutoff balanceRoot)

theorem seed_fixed (s : Planar.Seed) (hc : 0 < c) (hc1 : c < 1) :
    fixedData c (extendCutoff s.χ) balanceRoot :=
  fixed_from_cutoff hc hc1 ⟨s.χ_smooth.contDiffOn,fun u hu => s.χ_ranges u hu,s.χ_left,s.χ_right⟩
    IndependentApproximation.balanceRoot_balanced

theorem seed_agrees (s : Planar.Seed) (hc : 0 < c) (hc1 : c < 1) :
    EqOn s.χ (seed (seed_fixed s hc hc1)).χ (Icc 0 1) := by
  change EqOn s.χ (extendCutoff (extendCutoff s.χ)) (Icc 0 1)
  rw [ext_eq (seed_fixed s hc hc1)]
  exact IndependentApproximation.eqOn_extendCutoff s.χ

theorem seed_family (s : Planar.Seed) (hc : 0 < c) (hc1 : c < 1) (hΩ : 0 < Ω) :
    (constructed s Ω c normalFrame).F = family (seed_fixed s hc hc1) Ω :=
  family_eq_of_cutoff (seed_agrees s hc hc1) hc hc1 hΩ

theorem seed_section_iff (s : Planar.Seed) (hc : 0 < c) (hc1 : c < 1) (hΩ : 0 < Ω) (F : Family) :
    sectionThree c (extendCutoff s.χ) balanceRoot Ω F ↔
      ∀ L ≥ 2, ∀ N ≥ 1, F L N = (constructed s Ω c normalFrame).F L N := by
  rw [section_iff (seed_fixed s hc hc1) hΩ,seed_family s hc hc1 hΩ]

theorem seed_twist_iff (s : Planar.Seed) (hc : 0 < c) (hc1 : c < 1) (hΩ : 0 < Ω) :
    twistBound c (extendCutoff s.χ) balanceRoot Ω ↔ StrongTwist (Data s c Ω) :=
  (twist_iff (seed_fixed s hc hc1) hΩ).trans
    (strongTwist_eq_of_cutoff (seed_agrees s hc hc1) c Ω).symm

end IndependentInverse.Recursion

namespace Manuscript
open IndependentInverse.Recursion

theorem agreementProposition51 :
    Planar.Proposition51 ↔ ∀ c χ root F, IndependentInverse.proposition51 c χ root F := by
  constructor
  · intro H c χ root F h hF
    obtain ⟨Ω,hΩ,hi⟩ := H (seed h) c h.1 h.2.1
    have he := (section_iff h hΩ (F Ω)).mp (hF Ω hΩ)
    exact ⟨Ω,hΩ,inverse_transfer he ((agreementInverse _).mp hi)⟩
  · intro H s c hc hc1
    let F := fun Ω => (constructed s Ω c normalFrame).F
    have hF (Ω : ℝ) (hΩ : 0 < Ω) :
        IndependentInverse.sectionThree c (IndependentApproximation.extendCutoff s.χ)
          IndependentApproximation.balanceRoot Ω (F Ω) :=
      (seed_section_iff s hc hc1 hΩ _).mpr (fun _ _ _ _ => rfl)
    obtain ⟨Ω,hΩ,hi⟩ := H _ _ _ F (seed_fixed s hc hc1) hF
    exact ⟨Ω,hΩ,(agreementInverse _).mpr hi⟩

theorem agreementLemma52 :
    Planar.Lemma52 ↔ ∀ c χ root Ω F, IndependentInverse.lemma52 c χ root Ω F := by
  constructor
  · intro H c χ root Ω F h hΩ hT hF
    have he := (section_iff h hΩ F).mp hF
    exact type_transfer he ((agreementFinite _).mp
      (H (seed h) c Ω h.1 h.2.1 hΩ ((twist_iff h hΩ).mp hT)))
  · intro H s c Ω hc hc1 hΩ ht
    let F := (constructed s Ω c normalFrame).F
    exact (agreementFinite F).mpr (H _ _ _ Ω F (seed_fixed s hc hc1) hΩ
      ((seed_twist_iff s hc hc1 hΩ).mpr ht)
      ((seed_section_iff s hc hc1 hΩ _).mpr (fun _ _ _ _ => rfl)))

end Manuscript
