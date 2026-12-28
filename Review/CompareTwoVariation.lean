import Review.CompareTwoConnection

/-! Compare a full symmetric matrix with its 00, 01, 11 entries. The derivative
statement is transferred in both directions before it is used to identify
the value of the directional derivative in subsequent identities. -/

noncomputable section
open scoped RealInnerProductSpace ContDiff Matrix
namespace HyperbolicPlane.Preliminaries.TwoComparison
open IndependentTwo (Domain pd symMat)
open Gauss (normalPart secondForm)

variable {F V : Surface} {x : Domain}

theorem symMat_eq_iff {a b : SymEntries ℝ} : symMat a = symMat b ↔ a = b := by
  constructor
  · intro e
    ext i
    fin_cases i
    · exact congrArg (fun m : IndependentTwo.Mat => m 0 0) e
    · exact congrArg (fun m : IndependentTwo.Mat => m 0 1) e
    · exact congrArg (fun m : IndependentTwo.Mat => m 1 1) e
  · exact congrArg symMat

theorem symMat_sub (a b : SymEntries ℝ) : symMat (a - b) = symMat a - symMat b := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem symMat_neg (a : SymEntries ℝ) : symMat (-a) = -symMat a := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The metric tensor in the Euclidean chart with the same coordinate coefficients. -/
def pullMetric (g : Tensor) : IndependentTwo.Metric := fun x => symMat (g (xy x))

private theorem symHasDerivAt (f : ℝ → SymEntries ℝ) (z : SymEntries ℝ) :
    (∀ i j : Fin 2, HasDerivAt (fun t => symMat (f t) i j) (symMat z i j) 0) ↔
      HasDerivAt f z 0 := by
  rw [hasDerivAt_pi]
  constructor
  · intro h k
    fin_cases k
    · exact h 0 0
    · exact h 0 1
    · exact h 1 1
  · intro h i j
    fin_cases i <;> fin_cases j
    · exact h 0
    · exact h 1
    · exact h 1
    · exact h 2

private theorem path_eq (F V : Surface) (x : Domain) (t : ℝ) :
    IndependentTwo.metric (F ∘ xy + t • (V ∘ xy)) x =
      symMat (metricEntries (F + t • V) (xy x)) :=
  metric_sym (F + t • V) x

private theorem entry_eq (F V : Surface) (p : Plane) (i j : Fin 2) :
    ⟪partialD i F p, partialD j V p⟫ + ⟪partialD j F p, partialD i V p⟫ =
      symMat (metricVariation F V p) i j := by
  fin_cases i <;> fin_cases j <;> simp [symMat, metricVariation, two_mul, add_comm]

theorem firstVariation_iff (F V : Surface) (x : Domain) :
    (∀ i j : Fin 2,
      HasDerivAt (fun t : ℝ => IndependentTwo.metric (F ∘ xy + t • (V ∘ xy)) x i j)
        (⟪pd i (F ∘ xy) x, pd j (V ∘ xy) x⟫ + ⟪pd j (F ∘ xy) x, pd i (V ∘ xy) x⟫) 0) ↔
    HasDerivAt (fun t : ℝ => metricEntries (F + t • V) (xy x))
      (metricVariation F V (xy x)) 0 := by
  simp only [path_eq, pd_eq, entry_eq]
  exact symHasDerivAt (fun t : ℝ => metricEntries (F + t • V) (xy x)) _

theorem variation_eq (hF : DifferentiableAt ℝ F (xy x)) (hV : DifferentiableAt ℝ V (xy x)) :
    IndependentTwo.variation (F ∘ xy) (V ∘ xy) x = symMat (metricVariation F V (xy x)) := by
  ext i j
  have h := ((firstVariation_iff F V x).mpr (first_variation hF hV) i j).deriv
  rw [pd_eq, pd_eq, pd_eq, pd_eq, entry_eq] at h
  exact h

theorem quadraticError_iff (g : Tensor) (hF : DifferentiableAt ℝ F (xy x))
    (hV : DifferentiableAt ℝ V (xy x)) :
    (IndependentTwo.variation (F ∘ xy) (V ∘ xy) x =
        pullMetric g x - IndependentTwo.metric (F ∘ xy) x →
      pullMetric g x - IndependentTwo.metric (F ∘ xy + V ∘ xy) x =
        -IndependentTwo.metric (V ∘ xy) x) ↔
    (metricVariation F V (xy x) = g (xy x) - metricEntries F (xy x) →
      g (xy x) - metricEntries (F + V) (xy x) = -metricEntries V (xy x)) := by
  have e : F ∘ xy + V ∘ xy = (F + V) ∘ xy := rfl
  simp only [variation_eq hF hV, e, pullMetric, metric_sym, ← symMat_sub, ← symMat_neg,
    symMat_eq_iff]

private theorem normalEntry_eq {p : Plane} (hF : ContDiffAt ℝ ∞ F p) (w : OneForm)
    (v : Ambient) (i j : Fin 2) :
    nabla F w p i j + nabla F w p j i - 2 * ⟪secondForm F p i j, v⟫ =
      symMat (symNabla F w p + normalPairing F p v) i j := by
  have hs : secondForm F p 1 0 = secondForm F p 0 1 := by
    rw [secondForm, DifferentialInverse.partial_commute hF 1 0]
    rfl
  fin_cases i <;> fin_cases j <;>
    simp [symMat, symNabla, normalPairing, forms, hs] <;> ring

theorem normalMetricVariation_iff (hF : ContDiffAt ℝ ∞ F (xy x))
    (hi : Function.Injective (fderiv ℝ F (xy x))) (hV : DifferentiableAt ℝ V (xy x)) :
    (let D := IndependentTwo.nabla (IndependentTwo.metric (F ∘ xy))
       (IndependentTwo.omega (F ∘ xy) (V ∘ xy)) x
     let ν := (IndependentTwo.normal (F ∘ xy) x).starProjection ((V ∘ xy) x)
     ∀ i j : Fin 2, IndependentTwo.variation (F ∘ xy) (V ∘ xy) x i j =
       D i j + D j i - 2 * ⟪IndependentTwo.alpha (F ∘ xy) x i j, ν⟫) ↔
    metricVariation F V (xy x) = symNabla F (paired F V) (xy x) +
      normalPairing F (xy x) (normalPart F (xy x) (V (xy x))) := by
  simp only [variation_eq (hF.differentiableAt (by simp)) hV, omega_eq, nabla_eq,
    alpha_eq hi, normalProjection_eq hi, Function.comp_apply, normalEntry_eq hF]
  constructor
  · intro h
    exact symMat_eq_iff.mp (Matrix.ext h)
  · intro h i j
    rw [h]

theorem compatibilityNecessary_iff (hi : Function.Injective (fderiv ℝ F (xy x)))
    (hF : DifferentiableAt ℝ F (xy x)) (hV : DifferentiableAt ℝ V (xy x))
    (Q h : SymEntries ℝ) :
    (IndependentTwo.Relation (F ∘ xy) x Q →
      IndependentTwo.variation (F ∘ xy) (V ∘ xy) x = symMat h →
      IndependentTwo.Compatible (F ∘ xy) x Q h (IndependentTwo.omega (F ∘ xy) (V ∘ xy))) ↔
    (shape F (xy x) Q = 0 → metricVariation F V (xy x) = h →
      Compatible F (paired F V) h Q (xy x)) := by
  rw [relation_iff hi, variation_eq hF hV, symMat_eq_iff, omega_eq, compatible_iff]

theorem symMat_psd_iff (g : SymEntries ℝ) :
    (symMat g).PosSemidef ↔ ∀ v : Plane, 0 ≤ quadraticForm g v := by
  have hh : (symMat g).IsHermitian := by
    unfold Matrix.IsHermitian
    ext i j
    fin_cases i <;> fin_cases j <;> simp [symMat]
  have e (z : Fin 2 → ℝ) :
      star z ⬝ᵥ (symMat g *ᵥ z) = quadraticForm g (z 0, z 1) := by
    simp [Matrix.mulVec, dotProduct, symMat, Fin.sum_univ_two, quadraticForm]
    ring
  constructor
  · intro h v
    have hv := h.2 ![v.1, v.2]
    rw [e] at hv
    exact hv
  · intro h
    refine ⟨hh, fun z => ?_⟩
    rw [e]
    exact h _

theorem shortness_iff (U : Set Plane) (F : Surface) (g : Tensor) :
    IndependentTwo.ShortOn (xy ⁻¹' U) (F ∘ xy) (pullMetric g) ↔ ShortOn U F g := by
  rw [shortOn_iff]
  simp only [IndependentTwo.ShortOn, Set.mem_preimage, pullMetric, metric_sym,
    ← symMat_sub, symMat_psd_iff]
  constructor
  · intro h p hp
    obtain ⟨x,rfl⟩ := xy.surjective p
    exact h x hp
  · exact fun h x hx => h (xy x) hx

end HyperbolicPlane.Preliminaries.TwoComparison
