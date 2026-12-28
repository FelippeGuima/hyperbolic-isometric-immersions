import HyperbolicSpace.Definitions
import HyperbolicPlane.SmoothingAnalytic

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Polynomial reproduction on the full strip used for (6.5) and (6.6). -/
noncomputable section
open MeasureTheory Metric Complex Set
namespace HyperbolicPlane.Gaussian
open private variable_strip_connected from HyperbolicPlane.ComplexContinuation

theorem atComplexPoint_real (B : Bivariate) (p : Plane) :
    atComplexPoint B (realPlaneInclusion p) = (atPoint B p : ℂ) := by
  rw [atPoint,← JetStability.ceval_real]
  apply congrArg (JetStability.ceval B)
  funext i; fin_cases i <;> rfl

theorem atComplexPoint_analytic (B : Bivariate) (z : ℂ × ℂ) : AnalyticAt ℂ (atComplexPoint B) z := by
  apply AnalyticAt.aeval_mvPolynomial (f := fun p : ℂ × ℂ => ![p.1,p.2])
  intro i; fin_cases i <;> first | exact analyticAt_fst | exact analyticAt_snd

theorem atPoint_exp_growth (B : Bivariate) :
    ∃ D ≥ (0:ℝ), ∃ k ≥ (0:ℝ), ∀ u, ‖atPoint B u‖ ≤ D*Real.exp (k*‖u‖) := by
  obtain ⟨D,hD,n,HB⟩ := JetStability.polynomial_ballBound B
  refine ⟨D,hD.le,n,Nat.cast_nonneg _,fun u => ?_⟩
  let X : Fin 2 → ℂ := ![(u.1:ℂ),(u.2:ℂ)]
  have hx (i : Fin 2) : ‖X i‖ ≤ 1+‖u‖ := by
    have h₁ := norm_fst_le u
    have h₂ := norm_snd_le u
    simp only [Real.norm_eq_abs] at h₁ h₂
    fin_cases i <;> simp [X] <;> linarith
  have hh := (HB (1+‖u‖) 0 (by linarith [norm_nonneg u]) le_rfl X X hx hx (fun i => by simp)).1
  have he := atComplexPoint_real B u
  change JetStability.ceval B X = _ at he
  rw [he,Complex.norm_real] at hh
  apply hh.trans (mul_le_mul_of_nonneg_left _ hD.le)
  rw [Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  linarith [Real.add_one_le_exp ‖u‖]

/-- One polynomial kernel reproduces every test polynomial of the prescribed
degree on a strip independent of its coefficients, its center and N. -/
theorem smoothing_reproduces_complex (m b : ℕ) :
    ∃ H : Bivariate, H.totalDegree ≤ m ∧ ∃ ρ > (0:ℝ), ∀ N : ℕ, 0 < N →
      ∀ B : Bivariate, B.totalDegree ≤ m →
      EqOn (gaussianSmoothing N b H (atPoint B)) (atComplexPoint B) {z | |z.1.im| < ρ} := by
  obtain ⟨H,hH,hreal⟩ := smoothing_reproduces_real m
  obtain ⟨ρ,hρ,HS⟩ := gaussianSmoothing_analytic b H
  refine ⟨H,hH,ρ,hρ,fun N hN B hB => ?_⟩
  let D := {z : ℂ | |z.im| < ρ}
  have hs := (HS N hN (atPoint B) (atPoint_continuous B) (atPoint_exp_growth B)).1
  have hc : IsPreconnected D := variable_strip_connected (fun _ => ρ) continuous_const (fun _ => hρ)
  have he : EqOn (gaussianSmoothing N b H (atPoint B)) (atComplexPoint B) (D ×ˢ univ) :=
    continuation_from_real_plane hc isPreconnected_univ (fun x => by simpa [D] using hρ)
      (fun _ => mem_univ _) (fun z hz => hs z hz.1) (fun z _ => atComplexPoint_analytic B z)
      (fun x y => (hreal B hB N hN b (x,y)).trans (atComplexPoint_real B (x,y)).symm)
  exact fun z hz => he ⟨hz,mem_univ _⟩

end HyperbolicPlane.Gaussian
