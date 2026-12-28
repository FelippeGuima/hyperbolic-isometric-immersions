import HyperbolicPlane.GaussianSmoothing

/-! Uniform quadratic decay of the complex Gaussian on a normalized polydisk, p. 12. -/
noncomputable section
open Complex Real
namespace HyperbolicPlane.Gaussian

private theorem real_square_lower (u : ℝ) {a d : ℂ} {K : ℝ} (ha : ‖a-1‖ ≤ 1/8) (hd : ‖d‖ ≤ K) :
    u^2/4 - 17*K^2 ≤ ((a*(u:ℂ)+d)^2).re := by
  obtain ⟨hpos,hA⟩ := normalized_scale_sector ha
  have hK := (norm_nonneg d).trans hd
  have prodnorm : ‖(2:ℂ)*a*(u:ℂ)*d‖ ≤ 4 * |u| * K := by
    simp only [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
    gcongr <;> linarith
  have hc := (neg_abs_le ((2:ℂ)*a*(u:ℂ)*d).re).trans' (neg_le_neg ((Complex.abs_re_le_norm _).trans prodnorm))
  have hd' : -K^2 ≤ (d^2).re := by
    have hn := (Complex.abs_re_le_norm (d^2)).trans_eq (norm_pow d 2)
    exact (neg_le_neg (hn.trans (pow_le_pow_left₀ (norm_nonneg _) hd 2))).trans (neg_abs_le _)
  have he : (a*(u:ℂ)+d)^2 = ((u^2:ℝ):ℂ)*a^2+2*a*(u:ℂ)*d+d^2 := by push_cast; ring
  rw [he]
  simp only [Complex.add_re, Complex.re_ofReal_mul]
  nlinarith [sq_abs u, sq_nonneg (|u| / 2-4*K), mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hpos)]

/-- A fixed bound on the normalized center perturbation leaves Gaussian decay
in both unbounded real integration variables. -/
theorem complex_gaussian_decay (u v : ℝ) {a d e : ℂ} {K : ℝ} (ha : ‖a-1‖ ≤ 1/8)
    (hd : ‖d‖ ≤ K) (he : ‖e‖ ≤ K) :
    ‖Complex.exp (-((a*(u:ℂ)+d)^2+(a*(v:ℂ)+e)^2))‖ ≤
      Real.exp (34*K^2) * Real.exp (-(u^2+v^2)/4) := by
  rw [Complex.norm_exp,← Real.exp_add,Real.exp_le_exp,Complex.neg_re,Complex.add_re]
  linarith [real_square_lower u ha hd,real_square_lower v ha he]

/-- A polynomial times the shifted complex Gaussian has the same integrable
quadratic tail, with one polynomial prefactor independent of the real center. -/
theorem polynomial_complex_gaussian_decay (H : Bivariate) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C > (0:ℝ), ∃ n : ℕ, ∀ (u v : ℝ) (a d e : ℂ), ‖a-1‖ ≤ 1/8 → ‖d‖ ≤ K → ‖e‖ ≤ K →
      ‖JetStability.ceval H ![a*(u:ℂ)+d,a*(v:ℂ)+e] *
        Complex.exp (-((a*(u:ℂ)+d)^2+(a*(v:ℂ)+e)^2))‖ ≤
      C*(1+max |u| |v|)^n * Real.exp (-(u^2+v^2)/4) := by
  obtain ⟨C,hC,n,Hn⟩ := JetStability.polynomial_ballBound H
  refine ⟨C*(2+K)^n*Real.exp (34*K^2),by positivity,n,?_⟩
  intro u v a d e ha hd he
  let M := max |u| |v|
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_left ..)
  let B := (2+K)*(1+M)
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have coord (x : ℝ) (w : ℂ) (hx : |x| ≤ M) (hw : ‖w‖ ≤ K) : ‖a*(x:ℂ)+w‖ ≤ B := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hh := mul_le_mul (normalized_scale_sector ha).2 hx (abs_nonneg _) (by norm_num : 0 ≤ (2:ℝ))
    dsimp [B]
    nlinarith [mul_nonneg hK hM]
  let X : Fin 2 → ℂ := ![a*(u:ℂ)+d,a*(v:ℂ)+e]
  have hX (i : Fin 2) : ‖X i‖ ≤ B := by
    fin_cases i
    · exact coord u d (le_max_left ..) hd
    · exact coord v e (le_max_right ..) he
  have hP := (Hn B 0 hB le_rfl X X hX hX (fun i => by simp)).1
  rw [norm_mul]
  apply (mul_le_mul hP (complex_gaussian_decay u v ha hd he) (norm_nonneg _) (by positivity)).trans_eq
  dsimp [B,M]
  rw [mul_pow]
  ring

end HyperbolicPlane.Gaussian
