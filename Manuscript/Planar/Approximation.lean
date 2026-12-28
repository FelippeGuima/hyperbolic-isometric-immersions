import Manuscript.Planar.ProfileInduction
import Manuscript.Planar.MapBounds
import Manuscript.Planar.ConversionBounds
import Manuscript.Planar.Strip
import Manuscript.ProjectionEstimate
import Manuscript.Statements

/-! The full estimates and stability of the graphs constructed in §3. -/
noncomputable section
namespace Manuscript
open HyperbolicPlane.Profiles.Planar

theorem planeEstimates {χ lam : ℝ → ℝ} {c Ω : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hχ : IndependentApproximation.cutoff χ) (hl : IndependentApproximation.balanced lam)
    (hΩ : 0 < Ω) :
    MeetsEstimates c Ω χ lam (convertExpansion (constructed (makeSeed hχ) Ω c normalFrame)) := by
  intro L hL
  let s := makeSeed hχ
  let A := constructed s Ω c normalFrame
  obtain ⟨ha,hb⟩ := constructed_approximates s Ω c normalFrame (admissible s hΩ hc hc1) L hL
  exact ⟨fun N hN => ansatz_of_expansion hχ hl hc hc1 hΩ A L N (ha N hN)
      (constructed_planar s Ω c normalFrame L N),
    profileBounds_of_bounds ha hb, defect_bound_transfer ha hb (target_smooth s hc hc1) (fun _ => rfl),
    positive_bound_transfer ha hb (fun _ => rfl), slowBounds_of_bounds hc hc1 ha hb⟩

theorem approximation : Proposition31 :=
  fun _ hc hc1 _ hχ _ hl _ hΩ => ⟨_,planeEstimates hc hc1 hχ hl hΩ⟩

theorem projection : Proposition41 := by
  intro c hc hc1 χ _ lam _ Ω _ P hP
  apply (agreementGraph _).mpr
  apply IndependentApproximation.proposition4_1_of_expansion (Ω := Ω) (χ := χ) (lam := lam) hc hc1 P
  intro L hL
  obtain ⟨ha,hb,_,_,hs⟩ := hP L hL
  exact ⟨ha,hb,hs⟩

theorem stable_constructed {χ : ℝ → ℝ} {c Ω : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hχ : IndependentApproximation.cutoff χ) (hΩ : 0 < Ω) :
    IndependentGraph.Proposition4_1 (constructed (makeSeed hχ) Ω c normalFrame).F :=
  (agreementGraph _).mp (projection c hc hc1 χ hχ _ IndependentApproximation.balanceRoot_balanced Ω hΩ _
    (planeEstimates hc hc1 hχ IndependentApproximation.balanceRoot_balanced hΩ))

end Manuscript
