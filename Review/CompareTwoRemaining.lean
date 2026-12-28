import Review.CompareTwoVariation
import Review.CompareTwoCurvature

/-! Quantifiers over metrics, one-forms, and open coordinate patches in §2. -/

noncomputable section
open scoped RealInnerProductSpace ContDiff Matrix
open Module
namespace HyperbolicPlane.Preliminaries.TwoComparison
open IndependentTwo (Domain symMat)
open Gauss (induced secondForm)

/-- Only the value of the prescribed metric at the point occurs in the quadratic
error. Every positive definite value admits a constant smooth extension. -/
private theorem encode_metric {m : IndependentTwo.Mat} (hm : m.PosDef) :
    symMat ![m 0 0, m 0 1, m 1 1] = m := by
  have he : mᴴ = m := hm.1
  have h : m 0 1 = m 1 0 := by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using
      congrArg (fun a : IndependentTwo.Mat => a 1 0) he
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact h
  · rfl

theorem quadraticError : IndependentTwo.QuadraticError ↔
    ∀ (F V : Surface) (g : Tensor) (p : Plane), ContDiffAt ℝ ∞ F p →
      Function.Injective (fderiv ℝ F p) → ContDiffAt ℝ ∞ V p → (symMat (g p)).PosDef →
      metricVariation F V p = g p - metricEntries F p →
        g p - metricEntries (F + V) p = -metricEntries V p := by
  constructor
  · intro h F V g p hF hi hV hg
    obtain ⟨x,rfl⟩ := xy.surjective p
    apply (quadraticError_iff g (hF.differentiableAt (by simp))
      (hV.differentiableAt (by simp))).mp
    exact h (F ∘ xy) (V ∘ xy) (fun _ => symMat (g (xy x))) x
      ((immersed_iff F x).mpr ⟨hF,hi⟩) ((smooth_iff V x).mpr hV)
      ⟨fun _ _ => contDiffAt_const, hg⟩
  · intro h f v m x hf hv hm
    obtain ⟨F,rfl⟩ := pull_surjective f
    obtain ⟨V,rfl⟩ := pull_surjective v
    obtain ⟨hF,hi⟩ := (immersed_iff F x).mp hf
    have hV := (smooth_iff V x).mp hv
    let g : Tensor := fun _ => ![m x 0 0, m x 0 1, m x 1 1]
    have he : symMat (g (xy x)) = m x := encode_metric hm.2
    have hg : (symMat (g (xy x))).PosDef := he.symm ▸ hm.2
    have hq := (quadraticError_iff g (hF.differentiableAt (by simp))
      (hV.differentiableAt (by simp))).mpr (h F V g (xy x) hF hi hV hg)
    have e : pullMetric g x = m x := he
    rw [e] at hq
    exact hq

theorem compatibilityNecessary : IndependentTwo.CompatibilityNecessary ↔
    ∀ (F V : Surface) (p : Plane) (Q h : SymEntries ℝ), ContDiffAt ℝ ∞ F p →
      Function.Injective (fderiv ℝ F p) → ContDiffAt ℝ ∞ V p → shape F p Q = 0 →
      metricVariation F V p = h → Compatible F (paired F V) h Q p := by
  constructor
  · intro t F V p Q h hF hi hV
    obtain ⟨x,rfl⟩ := xy.surjective p
    exact (compatibilityNecessary_iff hi (hF.differentiableAt (by simp))
      (hV.differentiableAt (by simp)) Q h).mp
        (t _ _ x Q h ((immersed_iff F x).mpr ⟨hF,hi⟩) ((smooth_iff V x).mpr hV))
  · intro t f v x Q h hf hv
    obtain ⟨F,rfl⟩ := pull_surjective f
    obtain ⟨V,rfl⟩ := pull_surjective v
    obtain ⟨hF,hi⟩ := (immersed_iff F x).mp hf
    have hV := (smooth_iff V x).mp hv
    exact (compatibilityNecessary_iff hi (hF.differentiableAt (by simp))
      (hV.differentiableAt (by simp)) Q h).mpr (t F V (xy x) Q h hF hi hV)

theorem imageEqualsKernel : IndependentTwo.ImageEqualsKernel ↔
    ∀ (F : Surface) (p : Plane) (Q : SymEntries ℝ),
      ContDiffAt ℝ ∞ F p → Function.Injective (fderiv ℝ F p) → FullRank F p →
      Q ≠ 0 → shape F p Q = 0 →
        LinearMap.range (normalVariation F p) = LinearMap.ker (contract Q) ∧
        finrank ℝ (LinearMap.ker (contract Q)) = 2 := by
  constructor
  · intro t F p Q hF hi hr hq hQ
    obtain ⟨x,rfl⟩ := xy.surjective p
    exact (imageKernel_iff hi Q).mp (t _ x Q ((immersed_iff F x).mpr ⟨hF,hi⟩)
      ((fullRank_iff hi).mpr hr) hq ((relation_iff hi Q).mpr hQ))
  · intro t f x Q hf hr hq hQ
    obtain ⟨F,rfl⟩ := pull_surjective f
    obtain ⟨hF,hi⟩ := (immersed_iff F x).mp hf
    exact (imageKernel_iff hi Q).mpr (t F (xy x) Q hF hi
      ((fullRank_iff hi).mp hr) hq ((relation_iff hi Q).mp hQ))

theorem compatibilityCriterion : IndependentTwo.CompatibilityCriterion ↔
    ∀ (F : Surface) (p : Plane) (Q h : SymEntries ℝ) (w : OneForm),
      ContDiffAt ℝ ∞ F p → Function.Injective (fderiv ℝ F p) → FullRank F p →
      Q ≠ 0 → shape F p Q = 0 → ContDiffAt ℝ ∞ w p →
        (Compatible F w h Q p ↔ ∃! ν : normal F p, symNabla F w p + normalVariation F p ν = h) := by
  constructor
  · intro t F p Q h w hF hi hr hq hQ hw
    obtain ⟨x,rfl⟩ := xy.surjective p
    exact (compatibilityCriterion_iff hi Q h w).mp
      (t _ x Q h _ ((immersed_iff F x).mpr ⟨hF,hi⟩) ((fullRank_iff hi).mpr hr) hq
        ((relation_iff hi Q).mpr hQ) ((smooth_iff w x).mpr hw))
  · intro t f x Q h u hf hr hq hQ hu
    obtain ⟨F,rfl⟩ := pull_surjective f
    obtain ⟨w,rfl⟩ := pull_surjective u
    obtain ⟨hF,hi⟩ := (immersed_iff F x).mp hf
    exact (compatibilityCriterion_iff hi Q h w).mpr
      (t F (xy x) Q h w hF hi ((fullRank_iff hi).mp hr) hq ((relation_iff hi Q).mp hQ)
        ((smooth_iff w x).mp hu))

private theorem smoothPatch_iff {U : Set Plane} (ho : IsOpen U) (F : Surface) :
    ContDiffOn ℝ ∞ (F ∘ xy) (xy ⁻¹' U) ↔ ContDiffOn ℝ ∞ F U := by
  constructor
  · intro h p hp
    obtain ⟨x,rfl⟩ := xy.surjective p
    have hx : x ∈ xy ⁻¹' U := hp
    exact ((smooth_iff F x).mp (h.contDiffAt ((ho.preimage xy.continuous).mem_nhds hx))).contDiffWithinAt
  · intro h x hx
    have hp : xy x ∈ U := hx
    exact ((smooth_iff F x).mpr (h.contDiffAt (ho.mem_nhds hp))).contDiffWithinAt

/-- The open-patch version of the curvature comparison retains the manuscript
theorem's exact locality assumption in both coordinate representations. -/
theorem gaussEquationOn :
    (∀ (f : IndependentTwo.Field) (W : Set Domain) (x : Domain),
      IsOpen W → x ∈ W → ContDiffOn ℝ ∞ f W → Function.Injective (fderiv ℝ f x) →
      IndependentTwo.gaussianCurvature (IndependentTwo.metric f) x *
          (IndependentTwo.metric f x).det =
        ⟪IndependentTwo.alpha f x 0 0, IndependentTwo.alpha f x 1 1⟫ -
          ‖IndependentTwo.alpha f x 0 1‖ ^ 2) ↔
    (∀ (F : Surface) (U : Set Plane) (p : Plane),
      IsOpen U → p ∈ U → ContDiffOn ℝ ∞ F U → Function.Injective (fderiv ℝ F p) →
      gaussianCurvature (induced F) p * (gram F p).det =
        ⟪secondForm F p 0 0, secondForm F p 1 1⟫ - ‖secondForm F p 0 1‖^2) := by
  constructor
  · intro t F U p ho hp hF hi
    obtain ⟨x,rfl⟩ := xy.surjective p
    have ha := hF.contDiffAt (ho.mem_nhds hp)
    exact (gaussEquation_iff ha hi).mp (t (F ∘ xy) (xy ⁻¹' U) x (ho.preimage xy.continuous)
      hp ((smoothPatch_iff ho F).mpr hF) ((immersed_iff F x).mpr ⟨ha,hi⟩).2)
  · intro t f W x ho hx hf hi
    obtain ⟨F,rfl⟩ := pull_surjective f
    obtain ⟨ha,hj⟩ := (immersed_iff F x).mp ⟨hf.contDiffAt (ho.mem_nhds hx),hi⟩
    let U := xy.symm ⁻¹' W
    have hu : IsOpen U := ho.preimage xy.symm.continuous
    have he : xy ⁻¹' U = W := by ext y; simp [U]
    have hF := (smoothPatch_iff hu F).mp (by rw [he]; exact hf)
    have hp : xy x ∈ U := by simpa [U] using hx
    exact (gaussEquation_iff ha hj).mpr (t F U (xy x) hu hp hF hj)

end HyperbolicPlane.Preliminaries.TwoComparison
