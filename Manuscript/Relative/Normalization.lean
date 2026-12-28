import HyperbolicSpace.Definitions
import Manuscript.Relative.Coordinate
import Manuscript.Relative.LocalInverse

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! # Comparison with the annihilator normalization in §8.3

The four-row formula uses the radial component of the tangent covector
as its scalar unknown. The scalar in the paper differs by the factor
d = −det S. The variable factor contributes an angular derivative to q.
-/

noncomputable section
open Filter Topology HyperbolicSpace.Annulus HyperbolicPlane.Preliminaries
open HyperbolicPlane (partialD)
open scoped ContDiff Matrix
namespace Manuscript.Relative.Normalization

variable {J : Surface} {p : Plane} {a b : ℝ} {h : HyperbolicSpace.Annulus.Tensor}

theorem determinant (J : Surface) (p : Plane) :
    (matrixS J p).det = -denominator J p := by
  simp [matrixS,Matrix.det_fin_two,S,denominator]
  ring

theorem mu_eq (hd : denominator J p ≠ 0) :
    μ J p = (matrixS J p)⁻¹ *ᵥ ![0,1] := by
  have hs : IsUnit (matrixS J p).det := isUnit_iff_ne_zero.mpr
    (by rw [determinant]; exact neg_ne_zero.mpr hd)
  have hv : matrixS J p *ᵥ μ J p = ![0,1] := by
    funext i
    fin_cases i <;>
      simp [matrixS,S,μ,scalarWeight,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;>
      field_simp [hd] <;> unfold denominator <;> ring
  rw [← hv,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hs,Matrix.one_mulVec]

theorem omega_eq (hdet : (frame J p).det ≠ 0) (hd : denominator J p ≠ 0)
    (h : HyperbolicSpace.Annulus.Tensor) :
    paired (euclidean J) (euclidean (linearInverse J h)) p = v J h p • μ J p := by
  rw [inverse_pair hdet]
  funext i
  fin_cases i <;> simp [μ,v] <;> field_simp [hd]

theorem f_eq (hd : denominator J p ≠ 0) (h : HyperbolicSpace.Annulus.Tensor) :
    f J h p = denominator J p * scalarF J h p := by
  rw [scalarF,mul_div_cancel₀ _ hd]
  simp [f,contract,S]
  ring

private theorem quotient {g d : Plane → ℝ} (hg : DifferentiableAt ℝ g p)
    (hd : DifferentiableAt ℝ d p) (hn : d p ≠ 0) (i : Fin 2) :
    partialD i (fun x => g x / d x) p =
      (partialD i g p - g p / d p * partialD i d p) / d p := by
  have he : (fun x => d x * (g x / d x)) =ᶠ[𝓝 p] g := by
    filter_upwards [hd.continuousAt.eventually_ne hn] with x hx
    exact mul_div_cancel₀ _ hx
  have hdiv : DifferentiableAt ℝ (fun x => g x / d x) p := by
    simp only [div_eq_mul_inv]
    exact hg.mul (hd.inv hn)
  have hm := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_mul hd hdiv] at hm
  have he' := DFunLike.congr_fun hm (if i = 0 then (1,0) else (0,1))
  rw [eq_div_iff hn]
  simp only [partialD,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul] at he' ⊢
  linarith only [he']

theorem q_eq (hJ : ContDiff ℝ ∞ J) (hdet : (frame J p).det ≠ 0)
    (hd : denominator J p ≠ 0) :
    q J p = scalarQ J p - da (denominator J) p / denominator J p := by
  have hw := (scalarWeight_smoothAt hJ.contDiffAt hdet).differentiableAt (by simp)
  have hn := (denominator_smoothAt hJ.contDiffAt hdet).differentiableAt (by simp)
  have h₀ (i : Fin 2) : partialD i (fun x => μ J x 0) p =
      (0 - 1 / denominator J p * partialD i (denominator J) p) / denominator J p := by
    have hz : partialD i (fun _ : Plane => (1:ℝ)) p = 0 := by simp [partialD]
    exact (quotient (differentiableAt_const 1) hn hd i).trans (by rw [hz])
  have h₁ (i : Fin 2) : partialD i (fun x => μ J x 1) p =
      (partialD i (scalarWeight J) p - scalarWeight J p / denominator J p *
        partialD i (denominator J) p) / denominator J p := quotient hw hn hd i
  change -2 * coefficient J 2 p * nabla (euclidean J) (μ J) p 0 0 +
      1 * (nabla (euclidean J) (μ J) p 0 1 + nabla (euclidean J) (μ J) p 1 0) +
      -2 * coefficient J 3 p * nabla (euclidean J) (μ J) p 1 1 = _
  simp only [nabla,h₀,h₁,christoffel_symm hJ,christoffel_mixed hJ hdet,Prod.fst_add,
    Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  simp only [μ,Matrix.cons_val_zero,Matrix.cons_val_one]
  change _ = (partialD 0 (scalarWeight J) p - 2 * (coefficient J 0 p +
    coefficient J 1 p * scalarWeight J p + coefficient J 3 p *
    partialD 1 (scalarWeight J) p)) / denominator J p -
    partialD 1 (denominator J) p / denominator J p
  field_simp [hd]
  unfold scalarWeight denominator
  ring

theorem equation (hJ : ContDiff ℝ ∞ J) (hp : IsPeriodic J)
    (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hg : ∀ x ∈ strip a b, (frame J x).det ≠ 0 ∧ denominator J x ≠ 0)
    (hx : p ∈ strip a b) : da (v J h) p + q J p * v J h p = f J h p := by
  obtain ⟨hdet,hd⟩ := hg p hx
  have hd' := (denominator_smoothAt hJ.contDiffAt hdet).differentiableAt (by simp)
  have hv := (scalarV_smoothAt_on hJ hp hh hg hx).differentiableAt (by simp)
  rw [q_eq hJ hdet hd,f_eq hd,← scalarV_equation_on hJ hp hh hg hx]
  simp only [v,da,fderiv_mul hd' hv,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,Pi.mul_apply]
  field_simp [hd]
  ring

end Manuscript.Relative.Normalization
