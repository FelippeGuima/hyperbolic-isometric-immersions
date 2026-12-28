import Manuscript.Planar.Frame

/-! The weighted frame in §3. The slope ρ is a compact coordinate for both
the velocity Y and the scaled acceleration cosh(t) Y'. We invert the
uniformly nondegenerate Gram matrix of these columns before undoing the
scaling in the second pairing. -/

noncomputable section
open scoped ContDiff Matrix
namespace HyperbolicPlane.Profiles.Planar
open IndependentApproximation (ρ q Y)

variable {c : ℝ}

private theorem dualCombination_scale (u v : V 4) (a b r : ℝ) (hr : r ≠ 0)
    (h : (gramPair u v).det ≠ 0) (h' : (gramPair u (r • v)).det ≠ 0) :
    dualCombination u v a b = dualCombination u (r • v) a (r * b) := by
  obtain ⟨hu,hv⟩ := dualCombination_pairings u v a b h
  obtain ⟨hu',hv'⟩ := dualCombination_pairings u (r • v) a (r * b) h'
  let d := dualCombination u v a b - dualCombination u (r • v) a (r * b)
  have h₀ : u ⬝ᵥ d = 0 := (dotProduct_sub _ _ _).trans (sub_eq_zero.mpr (hu.trans hu'.symm))
  have h₁ : v ⬝ᵥ d = 0 := by
    change (r • v) ⬝ᵥ _ = _ at hv'
    rw [smul_dotProduct, smul_eq_mul] at hv'
    exact (dotProduct_sub _ _ _).trans (sub_eq_zero.mpr
      (hv.trans (mul_left_cancel₀ hr hv').symm))
  refine sub_eq_zero.mp (dotProduct_self_eq_zero.mp ?_)
  change (dualCombination u v a b - dualCombination u (r • v) a (r * b)) ⬝ᵥ d = 0
  simp only [dualCombination, sub_dotProduct, add_dotProduct, smul_dotProduct,
    h₀, h₁, smul_zero, add_zero, sub_zero]

private theorem assemble_duals (s : Seed) (hc : 0 < c) (hc1 : c < 1) (a b : ℝ)
    (hY : ProfileGrowth 0 (fun _ (p : Plane) => seedY s c p.1))
    (hC : ProfileGrowth 0 (fun _ (p : Plane) => Real.cosh p.1 • deriv (seedY s c) p.1))
    (hm : ∀ t, 1 / 16 ≤ (gramPair (seedY s c t) (Real.cosh t • deriv (seedY s c) t)).det) :
    ProfileGrowth 0 (fun _ (p : Plane) => dualCombination (seedY s c p.1) (c • e₁) a b) ∧
    ProfileGrowth 1 (fun _ (p : Plane) => dualCombination (seedY s c p.1) (deriv (seedY s c) p.1) a b) := by
  have ht := gramPair_translation_bound s hc hc1
  have htpos : 0 < 1 / 2 * c ^ 2 := by positivity
  refine ⟨hY.gramDual (ProfileGrowth.const (c • e₁)) (fun _ p => (htpos.trans_le (ht p.1)).ne') htpos
    (fun _ p _ => (ht p.1).trans (le_abs_self _)) a b, ?_⟩
  have hδ : (0 : ℝ) < 1 / 16 := by norm_num
  have hn (t : ℝ) := (hδ.trans_le (hm t)).ne'
  have hd := hY.gramDual hC (fun _ p => hn p.1) hδ
    (fun _ p _ => (hm p.1).trans (le_abs_self _))
  have he (t : ℝ) := dualCombination_scale _ _ a b _ (Real.cosh_pos t).ne'
    (seedCurvatureGram_ne s hc hc1 t) (hn t)
  simp only [he]
  exact ProfileGrowth.dual hd ((ProfileGrowth.const a).mono (by norm_num))
    (cosh_growth.mul (ProfileGrowth.const b))

/-! ### Compact parameter for the weighted frame -/

private theorem slope_identity (t : ℝ) :
    (1 + Real.cosh t) * ρ t ^ 2 = Real.cosh t - 1 := by
  have h : Real.cosh t = 2 * Real.cosh (t / 2) ^ 2 - 1 := by
    nth_rw 1 [← mul_div_cancel₀ t (by norm_num : (2 : ℝ) ≠ 0)]
    rw [Real.cosh_two_mul, Real.sinh_sq]
    ring
  rw [ρ, Real.tanh_eq_sinh_div_cosh, div_pow, h, Real.sinh_sq]
  field_simp
  ring

private theorem slope_ode (t : ℝ) : HasDerivAt ρ ((1 - ρ t ^ 2) / 2) t := by
  have h := IndependentApproximation.hasDerivAt_ρ t
  have h₁ : 1 / (1 + IndependentApproximation.a t) = (1 - ρ t ^ 2) / 2 := by
    unfold IndependentApproximation.a
    field_simp
    linarith [slope_identity t]
  rwa [h₁] at h

private theorem slope_jets (f : ℝ → V 4) (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ t, ‖iteratedDeriv j (f ∘ ρ) t‖ ≤ C := by
  have hm (t : ℝ) : ρ t ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> nlinarith [IndependentApproximation.ρ_sq_lt_one t]
  exact compact_trajectory_jets_bounded isCompact_Icc hm
    (v := fun x => (1 - x ^ 2) / 2)
    (fun _ _ => (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => (1 - x ^ 2) / 2)).contDiffAt)
    slope_ode (f := f) (fun _ _ => hf.contDiffAt) j

/-- Sech(t) written as a smooth function of ρ, including its limiting
values at the two endpoints. -/
private def sechSlope (x : ℝ) : ℝ := (1 - x ^ 2) / (1 + x ^ 2)

private theorem sechSlope_eq (t : ℝ) : sechSlope (ρ t) = (Real.cosh t)⁻¹ := by
  unfold sechSlope
  field_simp
  linarith [slope_identity t]

private def slopeVelocity (c x : ℝ) : V 4 :=
  (Real.sqrt (1 + (1 - c ^ 2 * sechSlope x ^ 2) * x ^ 2))⁻¹ • ![x, 1, 0, 0]

private theorem slopeVelocity_smooth (hc : 0 < c) (hc1 : c < 1) :
    ContDiff ℝ ∞ (slopeVelocity c) := by
  have hsech : ContDiff ℝ ∞ sechSlope :=
    (contDiff_const.sub (contDiff_id.pow 2)).div (contDiff_const.add (contDiff_id.pow 2))
      (fun x => (by positivity : 0 < 1 + x ^ 2).ne')
  have hp (x : ℝ) : 0 < 1 + (1 - c ^ 2 * sechSlope x ^ 2) * x ^ 2 := by
    have hs : sechSlope x ^ 2 ≤ 1 := by
      unfold sechSlope
      rw [div_pow, div_le_one (by positivity)]
      nlinarith [sq_nonneg x]
    have h : c ^ 2 * sechSlope x ^ 2 ≤ 1 :=
      mul_le_one₀ (by nlinarith) (sq_nonneg _) hs
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _))
  have hR : ContDiff ℝ ∞ (fun x => 1 + (1 - c ^ 2 * sechSlope x ^ 2) * x ^ 2) :=
    contDiff_const.add ((contDiff_const.sub (contDiff_const.mul (hsech.pow 2))).mul (contDiff_id.pow 2))
  have hq := (hR.sqrt fun x => (hp x).ne').inv (fun x => (Real.sqrt_pos.mpr (hp x)).ne')
  refine hq.smul (contDiff_pi.mpr ?_)
  intro i
  fin_cases i <;> simp <;> fun_prop

private theorem seedY_slope (s : Seed) (c : ℝ) : seedY s c = slopeVelocity c ∘ ρ := by
  funext t
  have he : q c t = (Real.sqrt (1 + (1 - c ^ 2 * sechSlope (ρ t) ^ 2) * ρ t ^ 2))⁻¹ := by
    rw [q, IndependentApproximation.a, sechSlope_eq, inv_pow, div_eq_mul_inv]
  simp only [Function.comp_apply, slopeVelocity, ← he]
  funext i
  fin_cases i
  · exact IndependentApproximation.Y_fst c t
  · simp [seedY]
  · simpa [seedY] using (IndependentApproximation.Y_planar c t).1
  · simpa [seedY] using (IndependentApproximation.Y_planar c t).2

/-- Uniform bounds on the time derivatives of all orders of the planar velocity. -/
theorem seedY_jets_bounded (s : Seed) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ t, ‖iteratedDeriv j (seedY s c) t‖ ≤ C := by
  rw [seedY_slope]
  exact slope_jets _ (slopeVelocity_smooth hc hc1) j

theorem seed_time_profile (s : Seed) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (n : ℕ) :
    ProfileGrowth 0 (fun _ (p : Plane) => iteratedDeriv n (seedY s c) p.1) := by
  have hs : ContDiff ℝ ∞ (iteratedDeriv n (seedY s c)) := by
    induction n with
    | zero => simpa using seedY_smooth s hc hc1
    | succ n ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2
  apply ProfileGrowth.timeLift (fun _ => hs)
  intro j
  have he : iteratedDeriv j (iteratedDeriv n (seedY s c)) = iteratedDeriv (j+n) (seedY s c) := by
    induction j with
    | zero => simp
    | succ j ih => rw [iteratedDeriv_succ,ih, Nat.succ_add,iteratedDeriv_succ]
  obtain ⟨C,hC,h⟩ := seedY_jets_bounded s hc hc1 (j+n)
  exact ⟨C,hC,fun _ t _ => by simpa [he] using h t⟩

/-- The cancellation cosh(t) ρ'(t) = (1+ρ(t)²)/2 extends the scaled
acceleration smoothly to the endpoints of the slope interval. -/
private theorem seed_acceleration_slope (s : Seed) (hc : 0 < c) (hc1 : c < 1) :
    (fun t => Real.cosh t • deriv (seedY s c) t) =
      (fun x => ((1 + x ^ 2) / 2) • deriv (slopeVelocity c) x) ∘ ρ := by
  rw [seedY_slope]
  funext t
  have h := ((slopeVelocity_smooth hc hc1).differentiable (by simp) (ρ t)).hasDerivAt
  have he : Real.cosh t * (1 / (1 + IndependentApproximation.a t)) = (1 + ρ t ^ 2) / 2 := by
    unfold IndependentApproximation.a
    field_simp
    linarith [slope_identity t]
  rw [(h.scomp t (IndependentApproximation.hasDerivAt_ρ t)).deriv, smul_smul, he]
  rfl

theorem seed_scaled_acceleration_jets (s : Seed) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ t,
      ‖iteratedDeriv j (fun x => Real.cosh x • deriv (seedY s c) x) t‖ ≤ C := by
  rw [seed_acceleration_slope s hc hc1]
  have h : ContDiff ℝ ∞ (fun x : ℝ => (1 + x ^ 2) / 2) := by fun_prop
  exact slope_jets _ (h.smul (contDiff_infty_iff_deriv.mp (slopeVelocity_smooth hc hc1)).2) j

theorem seed_scaled_acceleration_profile (s : Seed) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ProfileGrowth 0 (fun _ (p : Plane) => Real.cosh p.1 • deriv (seedY s c) p.1) := by
  have hs : ContDiff ℝ ∞ (fun t => Real.cosh t • deriv (seedY s c) t) :=
    Real.contDiff_cosh.smul (contDiff_infty_iff_deriv.mp (seedY_smooth s hc hc1)).2
  apply ProfileGrowth.timeLift (fun _ => hs)
  intro j
  obtain ⟨C,hC,h⟩ := seed_scaled_acceleration_jets s hc hc1 j
  exact ⟨C,hC,fun _ t _ => by simpa using h t⟩

/-- The first minor of the scaled pair has absolute value at least 1/4,
hence its Gram determinant is at least 1/16. -/
theorem gramPair_scaled_curvature_bound (s : Seed) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    1 / 16 ≤ (gramPair (seedY s c t) (Real.cosh t • deriv (seedY s c) t)).det := by
  rw [gramPair_det]
  repeat' apply le_add_of_le_of_nonneg _ (sq_nonneg _)
  simp only [Pi.smul_apply, deriv_seedY s hc hc1]
  have h := pow_le_pow_left₀ (by norm_num) (IndependentApproximation.seed_frame hc hc1 t).2 2
  rw [sq_abs, show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num] at h
  exact h

/-- The translation solve has bounded derivatives at every order.
The curvature solve loses one factor of cosh(t), including after differentiation. -/
theorem seed_gram_duals (s : Seed) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (a b : ℝ) :
    ProfileGrowth 0 (fun _ (p : Plane) => dualCombination (seedY s c p.1) (c • e₁) a b) ∧
    ProfileGrowth 1 (fun _ (p : Plane) => dualCombination (seedY s c p.1) (deriv (seedY s c) p.1) a b) :=
  assemble_duals s hc hc1 a b (by simpa using seed_time_profile s hc hc1 0)
    (seed_scaled_acceleration_profile s hc hc1) (gramPair_scaled_curvature_bound s hc hc1)

end HyperbolicPlane.Profiles.Planar
