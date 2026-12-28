import Review.AgreementFlat
import Manuscript.Annulus.Warped

/-! Comparison with the independently specified annulus of §10. The same
map, constants, height functions and collar width witness the two conclusions. -/
noncomputable section
open scoped ContDiff Real
open HyperbolicSpace.Annulus
namespace Manuscript
open Annular
namespace WarpedReview
variable (U : ℝ) (ρ w : ℝ → ℝ) (G : Surface)

theorem near_iff (N : ℕ) (τ : ℝ) :
    nearOne U N τ w ↔ IndependentRibbons.nearOne U N τ w := by
  simp only [nearOne,IndependentRibbons.nearOne,Real.norm_eq_abs]

theorem metric_iff (p : Plane) :
    warpedMetric U ρ w G p ↔ radial U G p ⬝ᵥ radial U G p = (ρ p.1)^2 ∧
      radial U G p ⬝ᵥ angular U G p = 0 ∧ angular U G p ⬝ᵥ angular U G p = (w p.1)^2 := by
  constructor
  · intro hm
    exact ⟨by simpa [radial] using hm (1,0) (1,0),
      by simpa [radial,angular] using hm (1,0) (0,1),
      by simpa [angular] using hm (0,1) (0,1)⟩
  · rintro ⟨hu,hua,ha⟩ v z
    simp only [FlatReview.decompose, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hu, hua, ha, dotProduct_comm (angular U G p) (radial U G p)]
    ring

theorem warped_iff :
    warpedOn U ρ w G ↔ IndependentRibbons.isometric (IndependentRibbons.strip U) G ρ w := by
  simp only [warpedOn, metric_iff, IndependentRibbons.isometric]
  exact and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ => and_comm

theorem end_zero (b : ℝ) (Z : ℝ → ℝ) (u : ℝ) :
    warpedEnd U ρ w G 0 b Z u ↔
      IndependentRibbons.warpedEnd U G ρ w 1 IndependentRibbons.ζ₁ b Z u := by
  simp only [warpedEnd, IndependentRibbons.warpedEnd, pow_zero]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro θ
  apply Eq.congr rfl
  funext i
  fin_cases i <;> simp [IndependentRibbons.ζ₁, IndependentRibbons.e₃, IndependentRibbons.e₄]

theorem end_one (b : ℝ) (Z : ℝ → ℝ) (u : ℝ) :
    warpedEnd U ρ w G 1 b Z u ↔
      IndependentRibbons.warpedEnd U G ρ w 3 IndependentRibbons.ζ₃ b Z u := by
  simp only [warpedEnd, IndependentRibbons.warpedEnd, pow_one]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro θ
  apply Eq.congr rfl
  funext i
  fin_cases i <;> simp [IndependentRibbons.ζ₃, IndependentRibbons.e₃, IndependentRibbons.e₄] <;> ring

theorem join_iff : warpedJoin U ρ w G ↔ IndependentRibbons.warpedJoin U ρ w G := by
  simp only [warpedJoin, IndependentRibbons.warpedJoin, warped_iff, warpedCollars, end_zero,
    end_one, IndependentRibbons.collars]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨r,hr,hU,b,c,Y,Z,hL,hR⟩
    exact ⟨b,c,Y,Z,r,hr,hU,hL,hR⟩
  · rintro ⟨b,c,Y,Z,r,hr,hU,hL,hR⟩
    exact ⟨r,hr,hU,b,c,Y,Z,hL,hR⟩

theorem claim_iff (extra : ℝ → Surface → Prop) :
    warpedClaim extra ↔ IndependentRibbons.warpedClaim extra := by
  simp only [warpedClaim,IndependentRibbons.warpedClaim,near_iff,join_iff]

end WarpedReview

theorem agreementWarped : Proposition103 ↔ IndependentRibbons.proposition103 :=
  WarpedReview.claim_iff _

theorem agreementWarpedEquivariant :
    Proposition103Equivariant ↔ IndependentRibbons.proposition103Equivariant :=
  WarpedReview.claim_iff _

end Manuscript
