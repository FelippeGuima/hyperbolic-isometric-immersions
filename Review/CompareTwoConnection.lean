import Review.CompareTwoGeometry

/-! The inverse Gram matrix, connection, and pointwise tangential criterion in §2. -/

noncomputable section
open scoped RealInnerProductSpace ContDiff Matrix
namespace HyperbolicPlane.Preliminaries.TwoComparison
open IndependentTwo (Domain Frame pd symMat)
open Gauss (induced normalPart secondForm)

variable {F V : Surface} {x : Domain}

theorem omega_eq (F V : Surface) :
    IndependentTwo.omega (F ∘ xy) (V ∘ xy) = paired F V ∘ xy := by
  funext x i
  simp [IndependentTwo.omega, paired, lowerVec, pd_eq]

theorem raiseIndex_eq (F : Surface) (w : OneForm) (x : Domain) :
    xy (IndependentTwo.raiseIndex (IndependentTwo.metric (F ∘ xy)) (w ∘ xy) x) =
      raised F (xy x) (w (xy x)) := by
  have e := raised_inverse F (xy x) (w (xy x))
  rw [IndependentTwo.raiseIndex, metric_eq]
  simp only [Fin.sum_univ_two, map_add, map_smul, xy_frame, Function.comp_apply]
  have e₀ := congrFun e 0
  have e₁ := congrFun e 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e₀ e₁
  ext <;> simp [e₀, e₁]

theorem lift_eq (F : Surface) (w : OneForm) (x : Domain) :
    fderiv ℝ (F ∘ xy) x
        (IndependentTwo.raiseIndex (IndependentTwo.metric (F ∘ xy)) (w ∘ xy) x) =
      lift F (xy x) (w (xy x)) := by
  rw [differential, raiseIndex_eq]; rfl

theorem metric_pd (F : Surface) (x : Domain) (i j l : Fin 2) :
    pd i (fun y => IndependentTwo.metric (F ∘ xy) y j l) x =
      partialD i (induced F j l) (xy x) := by
  have h : (fun y => IndependentTwo.metric (F ∘ xy) y j l) = induced F j l ∘ xy := by
    funext y
    simp [IndependentTwo.metric, pd_eq, induced]
  rw [h, pd_eq]

def coord (z : Plane) (k : Fin 2) : ℝ := ![z.1, z.2] k

theorem gamma_eq (F : Surface) (x : Domain) (k i j : Fin 2) :
    IndependentTwo.gamma (IndependentTwo.metric (F ∘ xy)) x k i j =
      coord (christoffel F (xy x) i j) k := by
  rw [coord, christoffel, raised_inverse, IndependentTwo.gamma, metric_eq]
  simp only [metric_pd, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Gauss.lower]
  ring

theorem gaussFormula_iff (hi : Function.Injective (fderiv ℝ F (xy x))) (i j : Fin 2) :
    (pd i (pd j (F ∘ xy)) x =
        (∑ k : Fin 2, IndependentTwo.gamma (IndependentTwo.metric (F ∘ xy)) x k i j •
            pd k (F ∘ xy) x) + IndependentTwo.alpha (F ∘ xy) x i j) ↔
    (partialD i (partialD j F) (xy x) =
        fderiv ℝ F (xy x) (christoffel F (xy x) i j) + secondForm F (xy x) i j) := by
  have he : pd j (F ∘ xy) = partialD j F ∘ xy := funext (pd_eq j F)
  rw [he, pd_eq, Fin.sum_univ_two, gamma_eq, gamma_eq, pd_eq, pd_eq, alpha_eq hi, differential_apply]
  rfl

theorem nabla_eq (F : Surface) (w : OneForm) (x : Domain) (i j : Fin 2) :
    IndependentTwo.nabla (IndependentTwo.metric (F ∘ xy)) (w ∘ xy) x i j =
      nabla F w (xy x) i j := by
  have h : (fun y => (w ∘ xy) y j) = (fun q => w q j) ∘ xy := rfl
  rw [IndependentTwo.nabla, h, pd_eq, Fin.sum_univ_two, gamma_eq, gamma_eq]
  rfl

theorem compatible_iff (F : Surface) (x : Domain) (Q h : SymEntries ℝ) (w : OneForm) :
    IndependentTwo.Compatible (F ∘ xy) x Q h (w ∘ xy) ↔ Compatible F w h Q (xy x) := by
  simp [IndependentTwo.Compatible, Fin.sum_univ_two, symMat, nabla_eq, contract_eq, Compatible]
  ring_nf

theorem residual_eq (F : Surface) (x : Domain) (h : SymEntries ℝ) (w : OneForm) :
    IndependentTwo.residual (F ∘ xy) x h (w ∘ xy) = h - symNabla F w (xy x) := by
  ext i
  fin_cases i <;>
    simp [IndependentTwo.residual, nabla_eq, symNabla] <;> ring

theorem normalSolve_iff (hi : Function.Injective (fderiv ℝ F (xy x)))
    (h : SymEntries ℝ) (w : OneForm) :
    (∃! ν : IndependentTwo.normal (F ∘ xy) x,
      IndependentTwo.B (F ∘ xy) x ν = IndependentTwo.residual (F ∘ xy) x h (w ∘ xy)) ↔
    (∃! ν : normal F (xy x), symNabla F w (xy x) + normalVariation F (xy x) ν = h) := by
  apply (normalEquiv F x).toEquiv.existsUnique_congr
  intro ν
  rw [B_eq hi, residual_eq, eq_sub_iff_add_eq']
  rfl

theorem compatibilityCriterion_iff (hi : Function.Injective (fderiv ℝ F (xy x)))
    (Q h : SymEntries ℝ) (w : OneForm) :
    (IndependentTwo.Compatible (F ∘ xy) x Q h (w ∘ xy) ↔
      ∃! ν : IndependentTwo.normal (F ∘ xy) x,
        IndependentTwo.B (F ∘ xy) x ν = IndependentTwo.residual (F ∘ xy) x h (w ∘ xy)) ↔
    (Compatible F w h Q (xy x) ↔
      ∃! ν : normal F (xy x), symNabla F w (xy x) + normalVariation F (xy x) ν = h) := by
  rw [compatible_iff, normalSolve_iff hi]

end HyperbolicPlane.Preliminaries.TwoComparison
