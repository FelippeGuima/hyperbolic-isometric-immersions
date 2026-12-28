import HyperbolicPlane.Seed

/-! Thin translating surfaces for the noncongruence corollary of §7.

The rotating velocity of the earlier construction need not lie in a two-plane.
Its amplitude decreases along each ray from zero. This gives a uniform
bound on the transverse displacement by cancellation.
-/
noncomputable section

namespace HyperbolicPlane.Profiles
open Set Real

/-- Choose the slope in the second coordinate near one, leaving a small
positive margin for the arctangent term. -/
theorem seedWithSmallRadius {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : Seed, 2 * √(1 - s.b ^ 2) < δ := by
  let r := min (δ / 4) (1 / 2)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hr' : r ≤ 1/2 := min_le_right ..
  have hm : 0 < 1 - r ^ 2 := by nlinarith
  let b := √(1 - r ^ 2)
  have hb : 0 < b := Real.sqrt_pos.mpr hm
  have hb' : b < 1 := (Real.sqrt_lt hm.le zero_le_one).mpr (by nlinarith)
  have hsq : 1 - b ^ 2 = r ^ 2 := by
    unfold b
    rw [Real.sq_sqrt hm.le]
    ring
  have hmargin : ∃ a : ℝ, 0 < a ∧
      ∀ t : ℝ, a ≤ 1 - b ^ 2 - (r / 4 * arctan t) ^ 2 := by
    refine ⟨r ^ 2 / 2, by positivity, fun t => ?_⟩
    have hlo : -2 < arctan t := by linarith [neg_pi_div_two_lt_arctan t, pi_lt_four]
    have hhi : arctan t < 2 := by linarith [arctan_lt_pi_div_two t, pi_lt_four]
    have ht : arctan t ^ 2 ≤ 4 := by nlinarith
    rw [hsq]
    nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg r)]
  let s : Seed := { exampleSeed with
    b := b, p₀ := r / 4, b_range := ⟨hb, hb'⟩, p_pos := by positivity
    root_margin := hmargin }
  refine ⟨s, ?_⟩
  change 2 * √(1 - b ^ 2) < δ
  rw [hsq, Real.sqrt_sq hr.le]
  linarith [show r ≤ δ/4 from min_le_left ..]

/-- Amplitude common to the last two coordinates of the translating velocity. -/
def transverseAmplitude (s : Seed) (c t : ℝ) : ℝ :=
  √(1 - s.b ^ 2 - (1 - c ^ 2 / cosh t ^ 2) * (s.p₀ * arctan t) ^ 2)

theorem transverseAmplitude_diff (s : Seed) (c : ℝ) :
    Differentiable ℝ (transverseAmplitude s c) := by
  unfold transverseAmplitude
  apply Differentiable.sqrt _ (fun t => (radicand_pos s c t).ne')
  have h : Differentiable ℝ arctan := fun x => (hasDerivAt_arctan x).differentiableAt
  fun_prop (disch := exact fun x => pow_ne_zero _ (cosh_pos x).ne')

/-- The parameter on a ray is nonnegative. Its direction may have either sign. -/
theorem transverseAmplitude_antitone (s : Seed) {c : ℝ} (hc : 0 < c) (hc' : c < 1/2)
    (t : ℝ) : AntitoneOn (fun x => transverseAmplitude s c (x * t)) (Ici 0) := by
  intro x hx y hy hxy
  have hxt : |x * t| ≤ |y * t| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (mem_Ici.mp hx), abs_of_nonneg (mem_Ici.mp hy)]
    exact mul_le_mul_of_nonneg_right hxy (abs_nonneg t)
  have hcosh : cosh (x*t) ^ 2 ≤ cosh (y*t) ^ 2 :=
    pow_le_pow_left₀ (cosh_pos _).le (cosh_le_cosh.mpr hxt) _
  have hat (z : ℝ) : |arctan z| = arctan |z| := by
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg (arctan_nonneg.mpr hz), abs_of_nonneg hz]
    · rw [abs_of_nonpos (arctan_le_zero.mpr hz), abs_of_nonpos hz, arctan_neg]
  have hsq : (s.p₀ * arctan (x*t)) ^ 2 ≤ (s.p₀ * arctan (y*t)) ^ 2 := by
    apply sq_le_sq.mpr
    rw [abs_mul, abs_mul, hat, hat]
    exact mul_le_mul_of_nonneg_left (arctan_le_arctan hxt) (abs_nonneg _)
  have hx' : 0 < cosh (x*t) ^ 2 := sq_pos_of_pos (cosh_pos _)
  have hpos : 0 ≤ 1 - c ^ 2 / cosh (x*t) ^ 2 :=
    sub_nonneg.mpr ((div_le_one hx').mpr
      (pow_le_pow_left₀ hc.le (by linarith [one_le_cosh (x*t)]) _))
  apply Real.sqrt_le_sqrt
  exact sub_le_sub_left (mul_le_mul
    (sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg c) hx' hcosh) 1)
    hsq (sq_nonneg _) (hpos.trans (sub_le_sub_left
      (div_le_div_of_nonneg_left (sq_nonneg c) hx' hcosh) 1))) _

/-- A one-sided version of the cancellation estimate. If F' = σT',
then F + σ(1 - T) decreases away from zero. -/
private theorem primitive_upper {σ F T D : ℝ → ℝ}
    (hσ : Differentiable ℝ σ) (hpos : ∀ x, 0 ≤ σ x)
    (hdec : ∀ t : ℝ, AntitoneOn (fun x => σ (x*t)) (Ici 0))
    (hF : ∀ x, HasDerivAt F (σ x * D x) x) (hzero : F 0 = 0)
    (hT : ∀ x, HasDerivAt T (D x) x) (hb : ∀ x, |T x| ≤ 1)
    (t : ℝ) : F t ≤ 2 * σ 0 := by
  let S := fun x : ℝ => σ (x*t)
  let G := fun x : ℝ => F (x*t) + S x * (1 - T (x*t))
  have hS : Differentiable ℝ S := hσ.comp (by fun_prop : Differentiable ℝ (fun x : ℝ => x*t))
  have hG (x : ℝ) : HasDerivAt G (deriv S x * (1 - T (x*t))) x := by
    have hx := (hasDerivAt_id' x).mul_const t
    have hf := (hF (x*t)).comp x hx
    have ht := (hT (x*t)).comp x hx
    convert hf.fun_add ((hS x).hasDerivAt.fun_mul (ht.const_sub 1)) using 1
    simp only [S, Function.comp_apply]
    ring
  have hanti : AntitoneOn G (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun x _ => (hG x).continuousAt.continuousWithinAt
    · exact fun x _ => (hG x).differentiableAt.differentiableWithinAt
    intro x hx
    have hds : deriv S x ≤ 0 := by
      rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
      exact (hdec t).derivWithin_nonpos
    rw [(hG x).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg hds (sub_nonneg.mpr (abs_le.mp (hb _)).2)
  have hg : G 1 ≤ G 0 := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_le_one
  simp only [G, S, one_mul, zero_mul, hzero, zero_add] at hg
  calc
    F t ≤ F t + σ t * (1 - T t) := le_add_of_nonneg_right
      (mul_nonneg (hpos _) (sub_nonneg.mpr (abs_le.mp (hb _)).2))
    _ ≤ σ 0 * (1 - T 0) := hg
    _ ≤ 2 * σ 0 := by
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left
        (by linarith [(abs_le.mp (hb 0)).1]) (hpos 0)

/-- Uniform cancellation for a decreasing amplitude and a bounded primitive,
including intervals that extend to the left of zero. -/
theorem primitive_bound {σ F T D : ℝ → ℝ}
    (hσ : Differentiable ℝ σ) (hpos : ∀ x, 0 ≤ σ x)
    (hdec : ∀ t : ℝ, AntitoneOn (fun x => σ (x*t)) (Ici 0))
    (hF : ∀ x, HasDerivAt F (σ x * D x) x) (hzero : F 0 = 0)
    (hT : ∀ x, HasDerivAt T (D x) x) (hb : ∀ x, |T x| ≤ 1)
    (t : ℝ) : |F t| ≤ 2 * σ 0 := by
  refine abs_le.mpr ⟨neg_le.mp ?_, primitive_upper hσ hpos hdec hF hzero hT hb t⟩
  exact primitive_upper (F := -F) (T := -T) (D := -D) hσ hpos hdec
    (fun x => by simpa only [Pi.neg_apply, mul_neg] using (hF x).neg)
    (by simp [hzero]) (fun x => (hT x).neg) (fun x => by simpa using hb x) t

/-- Both transverse coordinates are small for every admissible translation
speed. The choice of seed precedes the choice of twist and speed. -/
theorem thinSeed {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : Seed, ∀ c : ℝ, 0 < c → c < 1/2 → ∀ t : ℝ,
      |gamma s c t 2| < δ ∧ |gamma s c t 3| < δ := by
  obtain ⟨s, hs⟩ := seedWithSmallRadius hδ
  refine ⟨s, ?_⟩
  intro c hc hc' t
  have h0 : 2 * transverseAmplitude s c 0 < δ := by
    simpa [transverseAmplitude] using hs
  have hσ := transverseAmplitude_diff s c
  have hpos : ∀ x : ℝ, 0 ≤ transverseAmplitude s c x := fun x => Real.sqrt_nonneg _
  have hdec := transverseAmplitude_antitone s hc hc'
  have hγ (i : Fin 4) (x : ℝ) := hasDerivAt_pi.mp (gamma_hasDerivAt s c x) i
  constructor
  · refine lt_of_le_of_lt ?_ h0
    exact primitive_bound (F := fun x => gamma s c x 2) hσ hpos hdec
      (hγ 2) (by simp [gamma]) Real.hasDerivAt_sin Real.abs_sin_le_one t
  · refine lt_of_le_of_lt ?_ h0
    exact primitive_bound (F := fun x => gamma s c x 3) (T := fun x => -cos x) (D := sin)
      hσ hpos hdec (hγ 3) (by simp [gamma])
      (fun x => by simpa using (Real.hasDerivAt_cos x).neg)
      (fun x => by simpa using abs_cos_le_one x) t

end HyperbolicPlane.Profiles
