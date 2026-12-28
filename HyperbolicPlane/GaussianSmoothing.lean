import HyperbolicPlane.KernelScale
import HyperbolicPlane.TranslatedKernel
import HyperbolicPlane.JetStability
import HyperbolicPlane.RealRestriction

/-! The integral in (6.5), including its normalization and real trace. The complex
Gaussian uses the bilinear square. -/
noncomputable section
open Complex MeasureTheory
namespace HyperbolicPlane.Gaussian
open JetStability

def smoothingKernel (N b : ℕ) (H : Bivariate) (z : ℂ × ℂ) (u : Plane) : ℂ :=
  let a := inverseKernelScale N b z.1
  let x := a * (z.1 - u.1)
  let y := a * (z.2 - u.2)
  a^2 * (ceval H ![x,y] * Complex.exp (-(x^2+y^2)))

def gaussianSmoothing (N b : ℕ) (H : Bivariate) (F : Plane → ℝ) (z : ℂ × ℂ) : ℂ :=
  ∫ u : Plane, smoothingKernel N b H z u * F u

private theorem kernel_on_real (N b : ℕ) (H : Bivariate) (p u : Plane) :
    let δ := (weight N p.1 ^ b)⁻¹
    smoothingKernel N b H (realPlaneInclusion p) u =
      ((((δ^2)⁻¹ * (atPoint H (δ⁻¹ • (p-u)) * gaussian (δ⁻¹ • (p-u)))) : ℝ) : ℂ) := by
  let a := weight N p.1 ^ b
  have ha : inverseKernelScale N b (realPlaneInclusion p).1 = (a : ℂ) := by
    change ((N:ℂ)*(2+Complex.cosh (p.1:ℂ))^8)^b = (a : ℂ)
    simp [a, weight, ← Complex.ofReal_cosh]
  have he (v : Fin 2 → ℝ) : ceval H ![(v 0:ℂ),(v 1:ℂ)] = (MvPolynomial.eval v H : ℝ) := by
    rw [← ceval_real]
    congr 1; funext i; fin_cases i <;> rfl
  let v : Plane := a • (p-u)
  have hX : (a : ℂ) * ((realPlaneInclusion p).1-u.1) = (v.1:ℂ) := by
    change (a:ℂ) * ((p.1:ℂ)-u.1) = ((a*(p.1-u.1):ℝ):ℂ)
    push_cast; rfl
  have hY : (a : ℂ) * ((realPlaneInclusion p).2-u.2) = (v.2:ℂ) := by
    change (a:ℂ) * ((p.2:ℂ)-u.2) = ((a*(p.2-u.2):ℝ):ℂ)
    push_cast; rfl
  simp only [smoothingKernel,ha,hX,hY,inv_inv, inv_pow]
  change (a:ℂ)^2*(ceval H ![(v.1:ℂ),(v.2:ℂ)] * Complex.exp (-((v.1:ℂ)^2+(v.2:ℂ)^2))) =
    ((a^2*(atPoint H v*gaussian v):ℝ):ℂ)
  have hev : ceval H ![(v.1:ℂ),(v.2:ℂ)] = (atPoint H v : ℂ) := he ![v.1,v.2]
  rw [hev]
  simp [atPoint,gaussian]

/-- For a real input each value of the smoothing integral on the real plane is real. -/
theorem gaussianSmoothing_real (N b : ℕ) (H : Bivariate) (F : Plane → ℝ) (p : Plane) :
    let δ := (weight N p.1 ^ b)⁻¹
    gaussianSmoothing N b H F (realPlaneInclusion p) =
      ((∫ u : Plane, (δ^2)⁻¹ * (atPoint H (δ⁻¹ • (p-u)) * gaussian (δ⁻¹ • (p-u))) * F u : ℝ) : ℂ) := by
  simp only [gaussianSmoothing,kernel_on_real,← Complex.ofReal_mul,integral_complex_ofReal]

/-- At a genuine real frequency, (6.5) with the kernel of the prescribed degree
reproduces that entire polynomial space on the real plane. -/
theorem smoothing_reproduces_real (m : ℕ) :
    ∃ H : Bivariate, H.totalDegree ≤ m ∧ ∀ B : Bivariate, B.totalDegree ≤ m →
      ∀ N : ℕ, 1 ≤ N → ∀ b : ℕ, ∀ p : Plane,
        gaussianSmoothing N b H (atPoint B) (realPlaneInclusion p) = (atPoint B p : ℂ) := by
  obtain ⟨H,hH,h⟩ := translated_gaussian_reproduction m
  refine ⟨H,hH,fun B hB N hN b p => ?_⟩
  let δ := (weight N p.1^b)⁻¹
  have hδ : 0 < δ := by dsimp [δ,weight]; positivity
  rw [gaussianSmoothing_real]
  exact congrArg Complex.ofReal ((integral_congr_ae (Filter.Eventually.of_forall (fun u => mul_assoc _ _ _))).trans
    (h B hB p δ hδ))

end HyperbolicPlane.Gaussian
