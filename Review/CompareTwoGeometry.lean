import Review.IndependentTwo
import Manuscript.Preliminaries.Smooth
import Manuscript.Preliminaries.Gauss

/-! Identification of the independent coordinate model in §2 with the manuscript chart. -/

noncomputable section
open scoped RealInnerProductSpace ContDiff Matrix
open Module
namespace HyperbolicPlane.Preliminaries.TwoComparison
open IndependentTwo (Domain Frame pd symMat)
open Gauss (induced normalPart secondForm)

/-- The point (x₀,x₁) in the product-norm chart. -/
def xy : Domain ≃L[ℝ] Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans
    (LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F V : Surface} {x : Domain}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem pull_surjective (f : Domain → E) : ∃ g : Plane → E, g ∘ xy = f :=
  ⟨f ∘ xy.symm, funext fun _ => congrArg f (xy.symm_apply_apply _)⟩

theorem smooth_iff (g : Plane → E) (x : Domain) :
    ContDiffAt ℝ ∞ (g ∘ xy) x ↔ ContDiffAt ℝ ∞ g (xy x) := by
  constructor
  · intro h
    have ha : ContDiffAt ℝ ∞ (g ∘ xy) (xy.symm (xy x)) := by simpa using h
    have hb := ha.comp (xy x) xy.symm.toContinuousLinearMap.contDiff.contDiffAt
    have he : g ∘ xy ∘ xy.symm = g :=
      funext fun _ => congrArg g (xy.apply_symm_apply _)
    rw [Function.comp_assoc, he] at hb
    exact hb
  · exact fun h => h.comp x xy.toContinuousLinearMap.contDiff.contDiffAt

theorem differential (g : Plane → E) (x v : Domain) :
    fderiv ℝ (g ∘ xy) x v = fderiv ℝ g (xy x) (xy v) := by
  rw [xy.comp_right_fderiv]
  rfl

theorem immersed_iff (F : Surface) (x : Domain) :
    IndependentTwo.Immersed (F ∘ xy) x ↔
      ContDiffAt ℝ ∞ F (xy x) ∧ Function.Injective (fderiv ℝ F (xy x)) := by
  rw [IndependentTwo.Immersed, smooth_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h u v huv
    obtain ⟨a,rfl⟩ := xy.surjective u
    obtain ⟨b,rfl⟩ := xy.surjective v
    exact congrArg xy (h (by rw [differential, differential, huv]))
  · intro h u v huv
    rw [differential, differential] at huv
    exact xy.injective (h huv)

theorem xy_frame (i : Fin 2) :
    xy (Frame i) = if i = 0 then (1,0) else (0,1) := by
  change ((Frame i) 0, (Frame i) 1) = _
  fin_cases i <;> simp [Frame, EuclideanSpace.single_apply]

theorem pd_eq (i : Fin 2) (g : Plane → E) (x : Domain) :
    pd i (g ∘ xy) x = partialD i g (xy x) := by
  rw [pd, differential, xy_frame]; rfl

theorem metric_eq (F : Surface) (x : Domain) :
    IndependentTwo.metric (F ∘ xy) x = gram F (xy x) := by
  ext i j
  simp [IndependentTwo.metric, gram, Matrix.gram_apply, pd_eq]

theorem metric_sym (F : Surface) (x : Domain) :
    IndependentTwo.metric (F ∘ xy) x = symMat (metricEntries F (xy x)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [IndependentTwo.metric, symMat, metricEntries, pd_eq, real_inner_comm]

theorem range_eq (F : Surface) (p : Plane) :
    LinearMap.range (fderiv ℝ F p).toLinearMap = tangent F p := by
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    have hm (i : Fin 2) : partialD i F p ∈ tangent F p :=
      Submodule.subset_span (Set.mem_range_self i)
    change fderiv ℝ F p z ∈ tangent F p
    rw [differential_apply]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hm 0)) (Submodule.smul_mem _ _ (hm 1))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_, rfl⟩

theorem tangent_eq (F : Surface) (x : Domain) :
    IndependentTwo.tangent (F ∘ xy) x = tangent F (xy x) := by
  rw [← range_eq]
  ext v
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨xy z, (differential F x z).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨a,rfl⟩ := xy.surjective z
    exact ⟨a, differential F x a⟩

theorem normal_eq (F : Surface) (x : Domain) :
    IndependentTwo.normal (F ∘ xy) x = normal F (xy x) := by
  rw [IndependentTwo.normal, tangent_eq]; rfl

theorem tangentProjection_eq (hi : Function.Injective (fderiv ℝ F (xy x))) (v : Ambient) :
    (IndependentTwo.tangent (F ∘ xy) x).starProjection v =
      lift F (xy x) (lowerVec F (xy x) v) := by
  rw [tangent_eq]
  apply Submodule.eq_starProjection_of_mem_orthogonal'
    (z := normalPart F (xy x) v) _ (normalPart_mem hi v) (normal_decomposition F (xy x) v)
  rw [← range_eq]
  exact ⟨_, rfl⟩

theorem normalProjection_eq (hi : Function.Injective (fderiv ℝ F (xy x))) (v : Ambient) :
    (IndependentTwo.normal (F ∘ xy) x).starProjection v = normalPart F (xy x) v := by
  rw [IndependentTwo.normal, Submodule.starProjection_orthogonal_val, tangentProjection_eq hi]
  exact sub_eq_iff_eq_add'.mpr (normal_decomposition F (xy x) v)

theorem alpha_eq (hi : Function.Injective (fderiv ℝ F (xy x))) (i j : Fin 2) :
    IndependentTwo.alpha (F ∘ xy) x i j = secondForm F (xy x) i j := by
  have he : pd j (F ∘ xy) = partialD j F ∘ xy := funext (pd_eq j F)
  rw [IndependentTwo.alpha, normalProjection_eq hi, he, pd_eq]; rfl

theorem firstNormal_eq (hi : Function.Injective (fderiv ℝ F (xy x))) :
    IndependentTwo.firstNormal (F ∘ xy) x = firstNormal F (xy x) := by
  simp only [IndependentTwo.firstNormal, alpha_eq hi, firstNormal]
  congr 1
  ext v
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem fullRank_iff (hi : Function.Injective (fderiv ℝ F (xy x))) :
    IndependentTwo.firstNormal (F ∘ xy) x = IndependentTwo.normal (F ∘ xy) x ↔
      FullRank F (xy x) := by
  rw [firstNormal_eq hi, normal_eq]; rfl

def normalEquiv (F : Surface) (x : Domain) :
    IndependentTwo.normal (F ∘ xy) x ≃ₗ[ℝ] normal F (xy x) :=
  LinearEquiv.ofEq _ _ (normal_eq F x)

theorem B_eq (hi : Function.Injective (fderiv ℝ F (xy x)))
    (ν : IndependentTwo.normal (F ∘ xy) x) :
    IndependentTwo.B (F ∘ xy) x ν = normalVariation F (xy x) (normalEquiv F x ν) := by
  ext i
  fin_cases i <;>
    simp only [IndependentTwo.B, LinearMap.pi_apply,
      IndependentTwo.normalComponent, alpha_eq hi] <;> rfl

theorem B_range (hi : Function.Injective (fderiv ℝ F (xy x))) :
    LinearMap.range (IndependentTwo.B (F ∘ xy) x) =
      LinearMap.range (normalVariation F (xy x)) := by
  ext h
  constructor
  · rintro ⟨ν, rfl⟩
    exact ⟨normalEquiv F x ν, (B_eq hi ν).symm⟩
  · rintro ⟨ν, rfl⟩
    obtain ⟨w,rfl⟩ := (normalEquiv F x).surjective ν
    exact ⟨w, B_eq hi w⟩

theorem rank_iff (hi : Function.Injective (fderiv ℝ F (xy x))) :
    (finrank ℝ (IndependentTwo.normal (F ∘ xy) x) = 2 ∧
     finrank ℝ (LinearMap.range (IndependentTwo.B (F ∘ xy) x)) =
       finrank ℝ (IndependentTwo.firstNormal (F ∘ xy) x) ∧
     finrank ℝ (LinearMap.range (IndependentTwo.B (F ∘ xy) x)) ≤ 2) ↔
    (finrank ℝ (normal F (xy x)) = 2 ∧
     finrank ℝ (LinearMap.range (normalVariation F (xy x))) = finrank ℝ (firstNormal F (xy x)) ∧
     finrank ℝ (LinearMap.range (normalVariation F (xy x))) ≤ 2) := by
  rw [B_range hi, firstNormal_eq hi, normal_eq]

theorem contract_eq (Q : SymEntries ℝ) : IndependentTwo.contract Q = contract Q := by
  ext h
  rfl

theorem relation_iff (hi : Function.Injective (fderiv ℝ F (xy x))) (Q : SymEntries ℝ) :
    IndependentTwo.Relation (F ∘ xy) x Q ↔ shape F (xy x) Q = 0 := by
  simp only [IndependentTwo.Relation, alpha_eq hi]
  rfl

theorem uniqueRelation_iff (hi : Function.Injective (fderiv ℝ F (xy x))) :
    (∃ Q : IndependentTwo.Sym, Q ≠ 0 ∧ IndependentTwo.Relation (F ∘ xy) x Q ∧
       ∀ Q' : IndependentTwo.Sym, Q' ≠ 0 → IndependentTwo.Relation (F ∘ xy) x Q' →
         ∃ c : ℝ, c ≠ 0 ∧ Q' = c • Q) ↔
    (∃ q : SymEntries ℝ, q ≠ 0 ∧ shape F (xy x) q = 0 ∧
       ∀ r : SymEntries ℝ, shape F (xy x) r = 0 → ∃ c : ℝ, c • q = r) := by
  simp only [relation_iff hi]
  constructor
  · rintro ⟨q,hq,hQ,h⟩
    refine ⟨q,hq,hQ,fun r hr => ?_⟩
    by_cases hz : r = 0
    · exact ⟨0, (zero_smul ℝ q).trans hz.symm⟩
    obtain ⟨c,_,hc⟩ := h r hz hr
    exact ⟨c,hc.symm⟩
  · rintro ⟨q,hq,hQ,h⟩
    refine ⟨q,hq,hQ,fun r hz hr => ?_⟩
    obtain ⟨c,hc⟩ := h r hr
    exact ⟨c, fun h0 => hz (hc.symm.trans (by rw [h0, zero_smul])), hc.symm⟩

theorem imageKernel_iff (hi : Function.Injective (fderiv ℝ F (xy x))) (Q : SymEntries ℝ) :
    (LinearMap.range (IndependentTwo.B (F ∘ xy) x) = LinearMap.ker (IndependentTwo.contract Q) ∧
      finrank ℝ (LinearMap.ker (IndependentTwo.contract Q)) = 2) ↔
    (LinearMap.range (normalVariation F (xy x)) = LinearMap.ker (contract Q) ∧
      finrank ℝ (LinearMap.ker (contract Q)) = 2) := by
  rw [B_range hi, contract_eq]

end HyperbolicPlane.Preliminaries.TwoComparison
