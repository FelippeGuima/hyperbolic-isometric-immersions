import Review.CompareTwoCurvature
import Review.CompareTwoVariation

/-! Transfer of the quantified independent §2 statements to the product chart.
These compare the two statements on their common smooth immersed inputs.
Several manuscript results apply under weaker differentiability hypotheses. -/

noncomputable section
open scoped RealInnerProductSpace ContDiff Matrix
open Module
namespace HyperbolicPlane.Preliminaries.TwoComparison
open IndependentTwo (Domain Frame pd symMat)
open Gauss (induced normalPart secondForm)

private theorem forImmersed {P : IndependentTwo.Field → Domain → Prop}
    {Q : Surface → Plane → Prop}
    (agree : ∀ (F : Surface) (x : Domain), ContDiffAt ℝ ∞ F (xy x) →
      Function.Injective (fderiv ℝ F (xy x)) → (P (F ∘ xy) x ↔ Q F (xy x))) :
    (∀ F x, IndependentTwo.Immersed F x → P F x) ↔
    (∀ F p, ContDiffAt ℝ ∞ F p → Function.Injective (fderiv ℝ F p) → Q F p) := by
  constructor
  · intro h F p hF hi
    obtain ⟨x,rfl⟩ := xy.surjective p
    exact (agree F x hF hi).mp (h _ x ((immersed_iff F x).mpr ⟨hF,hi⟩))
  · intro h f x hf
    obtain ⟨F,rfl⟩ := pull_surjective f
    obtain ⟨hF,hi⟩ := (immersed_iff F x).mp hf
    exact (agree F x hF hi).mpr (h F (xy x) hF hi)

private theorem forVariation {P : IndependentTwo.Field → IndependentTwo.Field → Domain → Prop}
    {Q : Surface → Surface → Plane → Prop}
    (agree : ∀ (F V : Surface) (x : Domain), ContDiffAt ℝ ∞ F (xy x) →
      Function.Injective (fderiv ℝ F (xy x)) → ContDiffAt ℝ ∞ V (xy x) →
        (P (F ∘ xy) (V ∘ xy) x ↔ Q F V (xy x))) :
    (∀ F V x, IndependentTwo.Immersed F x → ContDiffAt ℝ ∞ V x → P F V x) ↔
    (∀ F V p, ContDiffAt ℝ ∞ F p → Function.Injective (fderiv ℝ F p) →
      ContDiffAt ℝ ∞ V p → Q F V p) := by
  constructor
  · intro h F V p hF hi hV
    obtain ⟨x,rfl⟩ := xy.surjective p
    exact (agree F V x hF hi hV).mp (h _ _ x ((immersed_iff F x).mpr ⟨hF,hi⟩)
      ((smooth_iff V x).mpr hV))
  · intro h f v x hf hv
    obtain ⟨F,rfl⟩ := pull_surjective f
    obtain ⟨V,rfl⟩ := pull_surjective v
    obtain ⟨hF,hi⟩ := (immersed_iff F x).mp hf
    have hV := (smooth_iff V x).mp hv
    exact (agree F V x hF hi hV).mpr (h F V (xy x) hF hi hV)

theorem gramRegularity : IndependentTwo.GramRegularity ↔
    ∀ (F : Surface) (p : Plane), ContDiffAt ℝ ∞ F p → Function.Injective (fderiv ℝ F p) →
      (gram F p).PosDef ∧ 0 < Gauss.det (induced F) p := by
  unfold IndependentTwo.GramRegularity
  apply forImmersed
  intro F x _ _
  rw [metric_eq, gram_det]

theorem firstVariation : IndependentTwo.FirstVariation ↔
    ∀ (F V : Surface) (p : Plane), ContDiffAt ℝ ∞ F p → Function.Injective (fderiv ℝ F p) →
      ContDiffAt ℝ ∞ V p →
        HasDerivAt (fun t : ℝ => metricEntries (F + t • V) p) (metricVariation F V p) 0 := by
  unfold IndependentTwo.FirstVariation
  apply forVariation
  exact fun F V x _ _ _ => firstVariation_iff F V x

private theorem raise_coord (F : Surface) (w : OneForm) (x : Domain) (j : Fin 2) :
    IndependentTwo.raiseIndex (IndependentTwo.metric (F ∘ xy)) (w ∘ xy) x j =
      coord (raised F (xy x) (w (xy x))) j := by
  rw [← raiseIndex_eq]
  fin_cases j <;> rfl

private theorem sum_inverse (F : Surface) (p : Plane) (w : Covector) :
    (∑ i : Fin 2, ∑ j : Fin 2, ((gram F p)⁻¹ i j * w j) • partialD i F p) =
      ∑ i : Fin 2, ((gram F p)⁻¹ *ᵥ w) i • partialD i F p := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_smul]

theorem tangentialRecovery : IndependentTwo.TangentialRecovery ↔
    ∀ (F : Surface) (p : Plane), ContDiffAt ℝ ∞ F p → Function.Injective (fderiv ℝ F p) →
      ∀ v : Ambient, let w := lowerVec F p v
                     let z := raised F p w
                     v = lift F p w + normalPart F p v ∧
                     w = gram F p *ᵥ ![z.1,z.2] ∧
                     lift F p w = ∑ i, ((gram F p)⁻¹ *ᵥ w) i • partialD i F p := by
  have agree (F V : Surface) (x : Domain) (hi : Function.Injective (fderiv ℝ F (xy x))) :
      (let Z := IndependentTwo.raiseIndex (IndependentTwo.metric (F ∘ xy))
         (IndependentTwo.omega (F ∘ xy) (V ∘ xy)) x
       let ν := (IndependentTwo.normal (F ∘ xy) x).starProjection ((V ∘ xy) x)
       (V ∘ xy) x = fderiv ℝ (F ∘ xy) x Z + ν ∧
       (∀ i : Fin 2, IndependentTwo.omega (F ∘ xy) (V ∘ xy) x i =
         ∑ j : Fin 2, IndependentTwo.metric (F ∘ xy) x i j * Z j) ∧
       (IndependentTwo.tangent (F ∘ xy) x).starProjection ((V ∘ xy) x) =
         ∑ i : Fin 2, ∑ j : Fin 2, ((IndependentTwo.metric (F ∘ xy) x)⁻¹ i j *
           IndependentTwo.omega (F ∘ xy) (V ∘ xy) x j) • pd i (F ∘ xy) x) ↔
      (let p := xy x
       let w := lowerVec F p (V p)
       let z := raised F p w
       V p = lift F p w + normalPart F p (V p) ∧ w = gram F p *ᵥ ![z.1,z.2] ∧
         lift F p w = ∑ i, ((gram F p)⁻¹ *ᵥ w) i • partialD i F p) := by
    simp only [omega_eq, lift_eq, raise_coord, normalProjection_eq hi, tangentProjection_eq hi,
      Function.comp_apply, pd_eq, metric_eq, sum_inverse]
    apply and_congr Iff.rfl
    apply and_congr _ Iff.rfl
    exact funext_iff.symm
  constructor
  · intro h F p hF hf v
    obtain ⟨x,rfl⟩ := xy.surjective p
    exact (agree F (fun _ => v) x hf).mp
      (h (F ∘ xy) ((fun _ : Plane => v) ∘ xy) x ((immersed_iff F x).mpr ⟨hF,hf⟩))
  · intro h f v x hf
    obtain ⟨F,rfl⟩ := pull_surjective f
    obtain ⟨V,rfl⟩ := pull_surjective v
    obtain ⟨hF,hi⟩ := (immersed_iff F x).mp hf
    exact (agree F V x hi).mpr (h F (xy x) hF hi (V (xy x)))

theorem normalRank : IndependentTwo.NormalRank ↔
    ∀ (F : Surface) (p : Plane), ContDiffAt ℝ ∞ F p → Function.Injective (fderiv ℝ F p) →
      finrank ℝ (normal F p) = 2 ∧
      finrank ℝ (LinearMap.range (normalVariation F p)) = finrank ℝ (firstNormal F p) ∧
      finrank ℝ (LinearMap.range (normalVariation F p)) ≤ 2 := by
  unfold IndependentTwo.NormalRank
  apply forImmersed
  exact fun _ _ _ hi => rank_iff hi

theorem uniqueRelation : IndependentTwo.UniqueRelation ↔
    ∀ (F : Surface) (p : Plane), ContDiffAt ℝ ∞ F p → Function.Injective (fderiv ℝ F p) →
      FullRank F p → ∃ q : SymEntries ℝ, q ≠ 0 ∧ shape F p q = 0 ∧
        ∀ r : SymEntries ℝ, shape F p r = 0 → ∃ c : ℝ, c • q = r := by
  unfold IndependentTwo.UniqueRelation
  apply forImmersed
  intro F x _ hi
  rw [fullRank_iff hi, uniqueRelation_iff hi]

theorem gaussFormula : IndependentTwo.GaussFormula ↔
    ∀ (F : Surface) (p : Plane), ContDiffAt ℝ ∞ F p → Function.Injective (fderiv ℝ F p) →
      ∀ i j : Fin 2, partialD i (partialD j F) p =
        fderiv ℝ F p (christoffel F p i j) + secondForm F p i j := by
  unfold IndependentTwo.GaussFormula
  apply forImmersed
  intro F x _ hi
  exact forall_congr' fun i => forall_congr' fun j => gaussFormula_iff hi i j

theorem normalMetricVariation : IndependentTwo.NormalMetricVariation ↔
    ∀ (F V : Surface) (p : Plane), ContDiffAt ℝ ∞ F p → Function.Injective (fderiv ℝ F p) →
      ContDiffAt ℝ ∞ V p →
        metricVariation F V p = symNabla F (paired F V) p +
          normalPairing F p (normalPart F p (V p)) := by
  unfold IndependentTwo.NormalMetricVariation
  apply forVariation
  exact fun _ _ _ hF hi hV => normalMetricVariation_iff hF hi (hV.differentiableAt (by simp))

theorem gaussEquation : IndependentTwo.GaussEquation ↔
    ∀ (F : Surface) (p : Plane), ContDiffAt ℝ ∞ F p → Function.Injective (fderiv ℝ F p) →
      gaussianCurvature (induced F) p * (gram F p).det =
        ⟪secondForm F p 0 0, secondForm F p 1 1⟫ - ‖secondForm F p 0 1‖^2 := by
  unfold IndependentTwo.GaussEquation
  apply forImmersed
  exact fun _ _ hF hi => gaussEquation_iff hF hi

end HyperbolicPlane.Preliminaries.TwoComparison
