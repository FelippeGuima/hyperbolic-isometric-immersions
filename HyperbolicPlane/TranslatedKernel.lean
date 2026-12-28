import HyperbolicPlane.Gaussian

/-! Real polynomial reproduction for the translated, variable-scale Gaussian kernel
in (6.5), the starting identity for its complex continuation. -/
noncomputable section
open MeasureTheory MvPolynomial
namespace HyperbolicPlane.Gaussian

def affineVariables (p : Plane) (δ : ℝ) (i : Fin 2) : Bivariate := C (![p.1,p.2] i) - C δ * X i
def pullPolynomial (p : Plane) (δ : ℝ) (B : Bivariate) : Bivariate := bind₁ (affineVariables p δ) B

private theorem affine_degree (p : Plane) (δ : ℝ) (i : Fin 2) : (affineVariables p δ i).totalDegree ≤ 1 := by
  unfold affineVariables
  exact (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans (by simp)))

private theorem pull_degree (p : Plane) (δ : ℝ) (B : Bivariate) : (pullPolynomial p δ B).totalDegree ≤ B.totalDegree := by
  classical
  let h := affineVariables p δ
  change (bind₁ h B).totalDegree ≤ _
  conv_lhs => rw [B.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro a ha
  rw [monomial_eq,map_mul,Finsupp.prod,map_prod]
  simp only [bind₁_C_right,map_pow,bind₁_X_right]
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C,zero_add]
  apply (totalDegree_finset_prod ..).trans
  apply le_trans _ (le_totalDegree ha)
  apply Finset.sum_le_sum
  intro i hi
  exact (totalDegree_pow ..).trans (by nlinarith [Nat.mul_le_mul_left (a i) (affine_degree p δ i)])

theorem atPoint_pull (p v : Plane) (δ : ℝ) (B : Bivariate) :
    atPoint (pullPolynomial p δ B) v = atPoint B (p-δ • v) := by
  unfold atPoint pullPolynomial
  change eval₂Hom (RingHom.id ℝ) _ (bind₁ _ B) = _
  rw [eval₂Hom_bind₁]
  apply congrArg (fun x : Fin 2 → ℝ => eval₂Hom (RingHom.id ℝ) x B)
  funext i
  fin_cases i <;> simp [affineVariables, Prod.smul_fst, Prod.smul_snd]

/-- At every real center and every positive scale, normalized convolution with
the polynomial Gaussian reproduces all polynomials of the prescribed total degree. -/
theorem translated_gaussian_reproduction (m : ℕ) :
    ∃ H : Bivariate, H.totalDegree ≤ m ∧ ∀ B : Bivariate, B.totalDegree ≤ m → ∀ (p : Plane) (δ : ℝ), 0 < δ →
      (∫ u : Plane, (δ^2)⁻¹ * ((atPoint H (δ⁻¹ • (p-u)) * gaussian (δ⁻¹ • (p-u))) * atPoint B u)) = atPoint B p := by
  obtain ⟨H,hH,h⟩ := exists_reproducing_kernel m
  refine ⟨H,hH,fun B hB p δ hδ => ?_⟩
  let k := fun v : Plane => (atPoint H v * gaussian v) * atPoint B (p-δ • v)
  have hv : ∀ u : Plane, p-δ • (δ⁻¹ • (p-u)) = u := by intro u; simp [smul_smul,hδ.ne']
  have he := h (pullPolynomial p δ B) ((pull_degree p δ B).trans hB)
  simp only [atPoint_pull,Prod.mk_zero_zero,smul_zero,sub_zero] at he
  change (∫ v : Plane, k v) = atPoint B p at he
  have hin : (fun u : Plane => (atPoint H (δ⁻¹ • (p-u)) * gaussian (δ⁻¹ • (p-u))) * atPoint B u)
      = fun u => k (δ⁻¹ • (p-u)) := by funext u; dsimp [k]; rw [hv]
  rw [integral_const_mul,hin,integral_sub_left_eq_self (fun v : Plane => k (δ⁻¹ • v)) volume p,
    Measure.integral_comp_inv_smul_of_nonneg volume k hδ.le,he]
  simp [Module.finrank_prod,hδ.ne']

end HyperbolicPlane.Gaussian
