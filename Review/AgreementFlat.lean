import Manuscript.Annulus.Loop
import Review.AgreementRibbon

/-! Comparison for each candidate annulus, including the two boundary
circles and traces of the within derivatives. -/
noncomputable section
open scoped ContDiff Real
open HyperbolicSpace.Annulus HyperbolicSpace.Ribbon

namespace Manuscript
open Annular
namespace FlatReview

variable (T : ℝ) (J : Surface)

theorem decompose (p v : Plane) :
    fderivWithin ℝ J (strip T) p v = v.1 • radial T J p + v.2 • angular T J p := by
  unfold radial angular
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

theorem metric_iff (p : Plane) :
    flatMetricOn T J p ↔ radial T J p ⬝ᵥ radial T J p = 1 ∧
      radial T J p ⬝ᵥ angular T J p = 0 ∧ angular T J p ⬝ᵥ angular T J p = 1 := by
  constructor
  · intro hm
    exact ⟨by simpa [radial] using hm (1,0) (1,0),
      by simpa [radial,angular] using hm (1,0) (0,1),
      by simpa [angular] using hm (0,1) (0,1)⟩
  · rintro ⟨hu,hua,ha⟩ v w
    simp only [decompose, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hu, hua, ha, dotProduct_comm (angular T J p) (radial T J p)]
    ring

theorem flat_iff :
    flatOn T J ↔ IndependentRibbons.flat (IndependentRibbons.strip T) J := by
  simp only [flatOn, metric_iff, IndependentRibbons.flat, IndependentRibbons.isometric, one_pow]
  exact and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ => and_comm

theorem nondegenerate_iff :
    nondegenerateOn T J ↔ IndependentRibbons.normalConditions (IndependentRibbons.strip T) J
      (fun d => d ≠ 0) := by
  simp only [IndependentRibbons.normalConditions, LinearIndependent.pair_iff]
  rfl

theorem first_end (δ u θ : ℝ) : firstEnd δ u θ = IndependentRibbons.firstEnd δ (u,θ) := by
  funext i
  fin_cases i <;> simp [firstEnd,IndependentRibbons.firstEnd,IndependentRibbons.ζ₁,
    IndependentRibbons.e₃,IndependentRibbons.e₄,IndependentRibbons.h,IndependentRibbons.z,h,z]

theorem last_end (δ u θ : ℝ) : lastEnd δ u θ = IndependentRibbons.lastEnd δ (u,θ) := by
  funext i
  fin_cases i <;> simp [lastEnd,IndependentRibbons.lastEnd,IndependentRibbons.ζ₃,
    IndependentRibbons.e₃,IndependentRibbons.e₄,IndependentRibbons.h,IndependentRibbons.z,h,z]

theorem join_iff (δ : ℝ) :
    flatJoin δ T J ↔ IndependentRibbons.flatJoin δ T J := by
  simp only [flatJoin, matchesEnds, first_end, last_end, flat_iff, nondegenerate_iff]
  rfl

theorem first_loop (δ : ℝ) : firstLoop δ = IndependentRibbons.firstLoop δ := by
  funext s i
  fin_cases i <;> simp [firstLoop,IndependentRibbons.firstLoop,IndependentRibbons.ζ₁,
    IndependentRibbons.e₃]

theorem last_loop (δ : ℝ) : lastLoop δ = IndependentRibbons.lastLoop δ := by
  funext s i
  fin_cases i <;> simp [lastLoop,IndependentRibbons.lastLoop,IndependentRibbons.ζ₃,
    IndependentRibbons.e₃]

theorem regular_loops (δ : ℝ) :
    IndependentRibbons.regularLoop (IndependentRibbons.firstLoop δ) ∧
    IndependentRibbons.regularLoop (IndependentRibbons.lastLoop δ) := by
  rw [← first_loop,← last_loop]
  exact ⟨first_regular δ,last_regular δ⟩

end FlatReview

theorem agreementFlat : Lemma101 ↔ IndependentRibbons.lemma101 := by
  simp only [Lemma101, RibbonReview.width_iff, FlatReview.join_iff]
  rfl

theorem agreementCylinder : Remark102 ↔ IndependentRibbons.remark102 := by
  simp only [Remark102, RibbonReview.width_iff, FlatReview.flat_iff,
    FlatReview.first_loop, FlatReview.last_loop]
  rfl

end Manuscript
