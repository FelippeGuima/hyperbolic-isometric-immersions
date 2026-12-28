import Review.RibbonMaps

/-! Direct comparison of the statements of Lemma 9.1. The metric and
second fundamental form comparisons work for any common surface. -/
noncomputable section
open scoped Real ContDiff
open HyperbolicSpace.Annulus HyperbolicSpace.Ribbon

namespace Manuscript
namespace RibbonReview

variable (J : Surface)

theorem periodic_iff : IsPeriodic J ↔ IndependentRibbons.angularPeriod Set.univ J := by
  simp [IsPeriodic, IndependentRibbons.angularPeriod]

theorem reflection_eq (x : Vec) (i : Fin 4) :
    IndependentRibbons.reflect x i = reflectionSign i * x i := by
  fin_cases i <;> simp [IndependentRibbons.reflect, reflectionSign]

theorem symmetry_iff : IsEquivariant J ↔ IndependentRibbons.symmetry Set.univ J := by
  constructor
  · intro he u _ θ
    funext i
    rw [reflection_eq]
    exact he (u, θ) i
  · intro he p i
    exact (congrFun (he p.1 (Set.mem_univ _) p.2) i).trans (reflection_eq _ _)

theorem du_eq : IndependentRibbons.du Set.univ J = du J := by
  funext p
  rw [IndependentRibbons.du, fderivWithin_univ, du]

theorem dθ_eq : IndependentRibbons.dθ Set.univ J = da J := by
  funext p
  rw [IndependentRibbons.dθ, fderivWithin_univ, da]

/-- Equality of the three metric coefficients recovers the full bilinear identity. -/
theorem metric_iff (p : Plane) :
    flatMetric J p ↔ du J p ⬝ᵥ du J p = 1 ∧ du J p ⬝ᵥ da J p = 0 ∧
      da J p ⬝ᵥ da J p = 1 := by
  constructor
  · intro hm
    exact ⟨by simpa [du] using hm (1, 0) (1, 0),
      by simpa [du, da] using hm (1, 0) (0, 1),
      by simpa [da] using hm (0, 1) (0, 1)⟩
  · rintro ⟨hu, hua, ha⟩ v w
    simp only [fderiv_decompose, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hu, hua, ha, dotProduct_comm (da J p) (du J p)]
    ring

theorem flat_iff :
    IndependentRibbons.flat Set.univ J ↔
      ContDiff ℝ ∞ J ∧ ∀ p, flatMetric J p ∧ Function.Injective (fderiv ℝ J p) := by
  simp only [IndependentRibbons.flat, IndependentRibbons.isometric, contDiffOn_univ,
    Set.mem_univ, forall_const, fderivWithin_univ, du_eq, dθ_eq, one_pow, metric_iff]
  exact and_congr_right fun _ => forall_congr' fun _ => and_comm

theorem normal_eq (p : Plane) :
    IndependentRibbons.normalComponent Set.univ J p = flatNormal J p := by
  funext v
  rw [IndependentRibbons.normalComponent, du_eq, dθ_eq, flatNormal]

/-- Both readings use the very same two diagonal coefficients and mixed entry one. -/
theorem normal_iff (P : ℝ → Prop) :
    IndependentRibbons.normalConditions Set.univ J P ↔
      ∀ p, independentForms J p ∧ ∃ a b, killsForm J p a b ∧ P (a*b - 1) := by
  simp only [IndependentRibbons.normalConditions, Set.mem_univ, forall_const,
    normal_eq, du_eq, dθ_eq, LinearIndependent.pair_iff, independentForms, killsForm,
    radialForm, mixedForm, angleForm]

theorem reference_iff (δ : ℝ) :
    flatReference δ J ↔
      IndependentRibbons.angularPeriod Set.univ J ∧
      (∀ θ, Function.Periodic (fun u => J (u, θ)) (IndependentRibbons.period δ)) ∧
      IndependentRibbons.symmetry Set.univ J ∧ IndependentRibbons.flat Set.univ J ∧
      IndependentRibbons.normalConditions Set.univ J (fun d => d = -1) := by
  rw [← periodic_iff, ← symmetry_iff, flat_iff, normal_iff]
  constructor
  · rintro ⟨hs, hp, he, hr, h⟩
    exact ⟨hp, hr, he, ⟨hs, fun p => ⟨(h p).1, (h p).2.1⟩⟩, fun p => (h p).2.2⟩
  · rintro ⟨hp, hr, he, ⟨hs, hm⟩, hn⟩
    exact ⟨hs, hp, he, hr, fun p => ⟨(hm p).1, (hm p).2, hn p⟩⟩

end RibbonReview

open RibbonReview

/-- The same width, bending radius, curve parameter, map and normalized
annihilator witnesses satisfy both formulations of Lemma 9.1. -/
theorem agreementRibbon : Lemma91 ↔ IndependentRibbons.lemma91 := by
  constructor
  · intro H v₀ hw δ hδ hsmall l hl
    have hv := (width_iff v₀).mpr hw
    have hJ := H v₀ hv δ hδ hsmall l hl
    rw [bent_eq (jac_pos hv hδ hsmall hl)] at hJ
    exact (reference_iff _ δ).mp hJ
  · intro H v₀ hv δ hδ hsmall l hl
    rw [bent_eq (jac_pos hv hδ hsmall hl)]
    exact (reference_iff _ δ).mpr (H v₀ ((width_iff v₀).mp hv) δ hδ hsmall l hl)

end Manuscript
