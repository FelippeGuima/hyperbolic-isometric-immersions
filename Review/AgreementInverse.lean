import Review.IndependentInverse
import Review.InverseJets
import Review.CorrectionCoordinates

/-! Two readings of Proposition 5.1 for the same family of approximations.
Reindexing below acts polynomial by polynomial, before taking any quotients. -/
noncomputable section
open scoped ContDiff
open HyperbolicPlane
namespace Manuscript
namespace InverseReview

variable {q j : ℕ} {f : Surface} {h : Tensor}

def variableEquiv (j : ℕ) : JetVar j ≃ IndependentInverse.JetIndex j where
  toFun u := (⟨u.1.val.val, u.1.property, u.1.val.property⟩, u.2)
  invFun u := (⟨⟨u.1.val, u.1.property.2⟩, u.1.property.1⟩, u.2)
  left_inv _ := rfl
  right_inv _ := rfl

def operatorEquiv (q j : ℕ) : RationalOperator q j ≃ IndependentInverse.Coefficients q j where
  toFun R := fun s i k =>
    ⟨MvPolynomial.renameEquiv ℝ (variableEquiv j) (R.num s k i),
     MvPolynomial.renameEquiv ℝ (variableEquiv j) (R.den s k i)⟩
  invFun A := {
    num := fun s k i => (MvPolynomial.renameEquiv ℝ (variableEquiv j)).symm (A s i k).numerator
    den := fun s k i => (MvPolynomial.renameEquiv ℝ (variableEquiv j)).symm (A s i k).denominator }
  left_inv R := by simp
  right_inv A := by simp

theorem eval_eq (P : MvPolynomial (JetVar j) ℝ) (f : Surface) (p : Plane) :
    MvPolynomial.eval (IndependentInverse.jet j f p)
      (MvPolynomial.renameEquiv ℝ (variableEquiv j) P) = MvPolynomial.eval (jet j f p) P := by
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename]
  rfl

theorem divisor_eq (R : RationalOperator q j) (f : Surface) (p : Plane)
    (s : Multi q) (k : Fin 3) (i : Fin 4) :
    IndependentInverse.divisor (operatorEquiv q j R) (IndependentInverse.jet j f p) s i k =
      MvPolynomial.eval (jet j f p) (R.den s k i) := eval_eq _ _ _

theorem regular_iff (R : RationalOperator q j) (f : Surface) (p : Plane) :
    IndependentInverse.regular (operatorEquiv q j R) (IndependentInverse.jet j f p) ↔
      regular R f p := by
  simp only [IndependentInverse.regular, regular, JetAlgebra.value, divisor_eq]
  exact ⟨fun h s k i => h s i k, fun h s i k => h s k i⟩

theorem operator_eq (R : RationalOperator q j) (f : Surface) (hh : ContDiff ℝ ∞ h) :
    IndependentInverse.operator (operatorEquiv q j R) f h = R.run f h := by
  funext p
  apply congrArg (WithLp.toLp 2)
  funext i
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro k _
  have hd := contDiffAt_infty.mp (hh.contDiffAt (x := p)) (s.val.1.val+s.val.2.val)
  have he := (congrArg (fun y : Fin 3 → ℝ => y k)
    (CorrectionReview.mixed_array _ _ hd)).symm.trans (CorrectionReview.mixed_component _ _ hd k)
  exact congrArg₂ (· * ·)
    (congrArg₂ (· / ·) (eval_eq (R.num s k i) f p) (divisor_eq R f p s k i)) he

theorem rightInverse_iff (R : RationalOperator q j) :
    IndependentInverse.isRightInverse (operatorEquiv q j R) ↔ R.RightInverse := by
  constructor
  · intro H
    apply rightInverse_of_global
    intro f h hf hh p hd
    have he := H f h hf hh p ((regular_iff R f p).mpr hd)
    rw [operator_eq R f hh] at he
    exact he
  · intro H f h hf hh p hd
    rw [operator_eq R f hh]
    exact H f h p hf.contDiffAt hh.contDiffAt ((regular_iff R f p).mp hd)

theorem divisorBound_iff (R : RationalOperator q j) (F : Family) (D : ℝ) :
    IndependentInverse.divisorBound (operatorEquiv q j R) F D ↔
      ∀ L ≥ 4, ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, R.DenominatorBound D c N (F L N) := by
  constructor
  · intro H L hL
    obtain ⟨c,hc,N₀,_,hN⟩ := H L hL
    refine ⟨c,hc,N₀,fun N hn p s k i => ?_⟩
    rw [← divisor_eq R]
    exact hN N hn p s i k
  · intro H L hL
    obtain ⟨c,hc,N₀,hN⟩ := H L hL
    refine ⟨c,hc,max 1 N₀,le_max_left ..,fun N hn p s i k => ?_⟩
    rw [divisor_eq]
    exact hN N ((le_max_right ..).trans hn) p s k i

end InverseReview
open InverseReview

/-- The right inverse, its order, its positive jet order, exponent, and
all denominator estimates agree for each family, with no extra regularity
required of the family. -/
theorem agreementInverse (F : Family) :
    HasUniformInverse F ↔ IndependentInverse.inverseConclusion F := by
  constructor
  · rintro ⟨q,j,hj,R,hR,D,hD,hd⟩
    exact ⟨q,j,hj,D,hD,operatorEquiv q j R,(rightInverse_iff R).mpr hR,
      (divisorBound_iff R F D).mpr hd⟩
  · rintro ⟨q,j,hj,D,hD,A,hA,hd⟩
    obtain ⟨R,rfl⟩ := (operatorEquiv q j).surjective A
    exact ⟨q,j,hj,R,(rightInverse_iff R).mp hA,D,hD,(divisorBound_iff R F D).mp hd⟩

end Manuscript
