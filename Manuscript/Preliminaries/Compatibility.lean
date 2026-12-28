import HyperbolicSpace.Definitions
import Manuscript.Preliminaries.Annihilator
import Manuscript.Preliminaries.Variation

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-!
The Levi-Civita covariant derivative of a one-form in §2, the normal
metric variation identity and the tangential compatibility criterion.
-/

noncomputable section
open scoped RealInnerProductSpace ContDiff
namespace HyperbolicPlane.Preliminaries

open Gauss (induced normalPart secondForm)
open DifferentialInverse (smooth_partial partial_commute)

variable {F V : Surface} {p : Plane} {Q : SymEntries ℝ}

/-- The tangential component of the coordinate second derivative is dF(Γᵢⱼ). -/
theorem gauss_formula (hF : ContDiffAt ℝ ∞ F p) (i j : Fin 2) :
    partialD i (partialD j F) p =
      fderiv ℝ F p (christoffel F p i j) + secondForm F p i j := by
  have hl : (fun k => Gauss.lower (induced F) i j k p) =
      lowerVec F p (partialD i (partialD j F) p) :=
    funext (Gauss.lower_induced hF i j)
  rw [christoffel, hl]
  exact normal_decomposition F p _

private theorem second_normal (hi : Function.Injective (fderiv ℝ F p))
    (v : Ambient) (i j : Fin 2) :
    ⟪secondForm F p i j, normalPart F p v⟫ = ⟪v, secondForm F p i j⟫ := by
  have hn (k : Fin 2) : ⟪secondForm F p i j, partialD k F p⟫ = 0 :=
    Gauss.normalPart_orthogonal (gram_det_pos hi).ne' _ k
  conv_lhs => arg 3; unfold normalPart
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right, hn, mul_zero,
    add_zero, sub_zero]
  exact real_inner_comm _ _

theorem nabla_paired (hF : ContDiffAt ℝ ∞ F p) (hi : Function.Injective (fderiv ℝ F p))
    (hV : DifferentiableAt ℝ V p) (i j : Fin 2) :
    nabla F (paired F V) p i j = ⟪partialD i V p, partialD j F p⟫ +
      ⟪secondForm F p i j, normalPart F p (V p)⟫ := by
  have hd : partialD i (fun q => paired F V q j) p =
      ⟪V p, partialD i (partialD j F) p⟫ + ⟪partialD i V p, partialD j F p⟫ :=
    fderiv_inner_apply ℝ hV ((smooth_partial hF j).differentiableAt (by simp)) _
  rw [nabla, hd, gauss_formula hF i j, differential_apply, second_normal hi]
  simp only [inner_add_right, real_inner_smul_right, paired, lowerVec]
  ring

/-- The metric variation splits into the symmetrized covariant derivative
and the contribution of the normal component of V. -/
theorem normal_metric_variation (hF : ContDiffAt ℝ ∞ F p)
    (hi : Function.Injective (fderiv ℝ F p)) (hV : DifferentiableAt ℝ V p) :
    metricVariation F V p = symNabla F (paired F V) p +
      normalPairing F p (normalPart F p (V p)) := by
  have hs : secondForm F p 1 0 = secondForm F p 0 1 := by
    rw [secondForm, partial_commute hF 1 0]
    rfl
  ext i
  fin_cases i <;>
    simp [symNabla, normalPairing, metricVariation, forms, nabla_paired hF hi hV, hs,
      real_inner_comm] <;> ring

theorem compatible_iff_contract (F : Surface) (w : OneForm) (h Q : SymEntries ℝ) (p : Plane) :
    Compatible F w h Q p ↔ contract Q (h - symNabla F w p) = 0 := by
  rw [map_sub]
  have hs : contract Q (symNabla F w p) =
      2 * (Q 0 * nabla F w p 0 0 + Q 1 * (nabla F w p 0 1 + nabla F w p 1 0) +
        Q 2 * nabla F w p 1 1) := by
    simp [contract, symNabla]
    ring
  rw [hs]
  unfold Compatible
  dsimp
  constructor <;> intro hx <;> linarith

/-- Necessity uses the annihilating relation alone, even at a drop in normal rank. -/
theorem tangential_compatibility (hF : ContDiffAt ℝ ∞ F p)
    (hi : Function.Injective (fderiv ℝ F p)) (hV : DifferentiableAt ℝ V p)
    (hQ : shape F p Q = 0) (h : SymEntries ℝ) (he : metricVariation F V p = h) :
    Compatible F (paired F V) h Q p := by
  rw [compatible_iff_contract, ← he, normal_metric_variation hF hi hV, add_sub_cancel_left,
    contract_normalPairing, hQ, inner_zero_left, mul_zero]

/-- Converse at a point of full first normal rank, with uniqueness of ν. -/
theorem tangential_compatibility_iff (hi : Function.Injective (fderiv ℝ F p))
    (hr : FullRank F p) (hq : Q ≠ 0) (hQ : shape F p Q = 0)
    (w : OneForm) (h : SymEntries ℝ) :
    Compatible F w h Q p ↔
      ∃! ν : normal F p, symNabla F w p + normalVariation F p ν = h := by
  rw [compatible_iff_contract, normal_solve_iff hi hr hq hQ]
  simp only [eq_sub_iff_add_eq']

end HyperbolicPlane.Preliminaries
