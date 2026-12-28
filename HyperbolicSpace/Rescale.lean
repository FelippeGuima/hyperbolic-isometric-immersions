import HyperbolicSpace.Turn

/-! Section 11. The substitution t = T + εu, x = dθ restores the physical metric. -/

noncomputable section
open Set Filter
open scoped ContDiff Topology Real

namespace HyperbolicSpace.Blocks.Extension
open HyperbolicSpace.Annulus

def back (T ε t : ℝ) : ℝ := (t - T) / ε

def coords (T ε d : ℝ) (p : Plane) : Plane := (back T ε p.1, p.2 / d)

def rescale (T ε d : ℝ) (G : Surface) : Surface := fun p => ε • G (coords T ε d p)

variable {B d ε δ U : ℝ} {k : ℕ} {G : Surface}

private theorem scaled_exp (T t : ℝ) (hε : 0 < ε) (he : ε = d * Real.exp T) :
    ε * Real.exp (ε * back T ε t) = d * Real.exp t := by
  rw [back, mul_div_cancel₀ _ hε.ne']
  calc
    _ = d * Real.exp T * Real.exp (t - T) := by rw [he]
    _ = _ := by rw [mul_assoc, ← Real.exp_add, add_sub_cancel]

private theorem scaled_exp_sq (T t : ℝ) (hε : 0 < ε) (he : ε = d * Real.exp T) :
    ε^2 * Real.exp (2 * ε * back T ε t) = d^2 * Real.exp (2*t) := by
  rw [mul_assoc, two_mul, two_mul, Real.exp_add, Real.exp_add, ← sq, ← sq, ← mul_pow,
    scaled_exp T t hε he, mul_pow]

private theorem speed_eq (T t B : ℝ) (k : ℕ) (hε : 0 < ε) (he : ε = d * Real.exp T) :
    speed B ε k (back T ε t) = radial (coeff B d k) t := by
  unfold speed radial coeff radius
  rw [mul_assoc _ (ε^2), scaled_exp_sq T t hε he]
  congr 1
  ring

private theorem rescale_period (T ε : ℝ) (hd : 0 < d)
    (hp : ∀ u, Function.Periodic (fun θ => G (u,θ)) (2 * π)) :
    Period d (rescale T ε d G) := by
  intro t x
  simp only [rescale, coords]
  rw [add_div, mul_div_cancel_right₀ _ hd.ne']
  exact congrArg (ε • ·) (hp (back T ε t) (x / d))

private theorem back_deriv (T ε t : ℝ) : HasDerivAt (back T ε) (1 / ε) t :=
  ((hasDerivAt_id' t).sub_const T).div_const ε

private theorem scaled_deriv (T ε d : ℝ) (hG : ContDiff ℝ ∞ G) (p v : Plane) :
    fderiv ℝ (rescale T ε d G) p v =
      ε • fderiv ℝ G (coords T ε d p) (v.1 / ε, v.2 / d) := by
  have ht := (back_deriv T ε p.1).comp_hasFDerivAt (𝕜 := ℝ) (f := Prod.fst) p hasFDerivAt_fst
  have hx := ((hasDerivAt_id' p.2).div_const d).comp_hasFDerivAt (𝕜 := ℝ)
    (f := Prod.snd) p hasFDerivAt_snd
  have hd := ht.prodMk hx
  have he := ((hG.differentiable (by simp) _).hasFDerivAt.comp p hd).const_smul ε
  change fderiv ℝ (ε • (G ∘ coords T ε d)) p v = _
  have hr : HasFDerivAt (ε • (G ∘ coords T ε d))
      (ε • (fderiv ℝ G (coords T ε d p)).comp
        (((1 / ε) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((1 / d) • ContinuousLinearMap.snd ℝ ℝ ℝ))) p := he
  rw [hr.fderiv]
  simp [div_eq_mul_inv, mul_comm]

private theorem scaled_metric_algebra (T t B x y v w : ℝ) (hd : 0 < d)
    (hε : 0 < ε) (he : ε = d * Real.exp T) :
    ε * (ε * ((1 - B*ε^2*Real.exp (2*ε*back T ε t)) * (x/ε) * (y/ε) +
      Real.exp (2*ε*back T ε t) * (v/d) * (w/d))) =
      (1 - B*d^2*Real.exp (2*t)) * x * y + Real.exp (2*t) * v * w := by
  calc
    _ = (1 - B * (ε^2 * Real.exp (2*ε*back T ε t))) * x * y +
        (ε^2 * Real.exp (2*ε*back T ε t)) / d^2 * v * w := by field_simp
    _ = _ := by rw [scaled_exp_sq T t hε he]; field_simp

private theorem rescale_fits (T : ℝ) (hd : 0 < d) (hε : 0 < ε) (he : ε = d * Real.exp T)
    (hG : ContDiff ℝ ∞ G)
    (hm : ∀ p, p.1 ∈ Icc 0 U → ∀ x y, fderiv ℝ G p x ⬝ᵥ fderiv ℝ G p y =
      (1 - B*ε^2*Real.exp (2*ε*p.1))*x.1*y.1 + Real.exp (2*ε*p.1)*x.2*y.2)
    (p : Plane) (hp : p.1 ∈ Icc T (T + ε*U)) :
    Fits B d (rescale T ε d G) p := by
  have hc : ContDiff ℝ ∞ (coords T ε d) := by unfold coords back; fun_prop
  have ht : (coords T ε d p).1 ∈ Icc 0 U :=
    ⟨div_nonneg (sub_nonneg.mpr hp.1) hε.le, (div_le_iff₀ hε).mpr (by linarith [hp.2])⟩
  refine ⟨((hG.comp hc).const_smul ε).contDiffAt, fun x y => ?_⟩
  rw [scaled_deriv T ε d hG, scaled_deriv T ε d hG, smul_dotProduct, dotProduct_smul,
    hm (coords T ε d p) ht, smul_eq_mul, smul_eq_mul]
  exact scaled_metric_algebra T p.1 B x.1 y.1 x.2 y.2 hd hε he

private def profile (T ε : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := ε * f (back T ε t)

private theorem profile_deriv (T : ℝ) {f : ℝ → ℝ} {t v : ℝ} (hε : 0 < ε)
    (hf : HasDerivAt f v (back T ε t)) : HasDerivAt (profile T ε f) v t := by
  have hd := (hf.comp t (back_deriv T ε t)).const_mul ε
  rw [show ε * (v * (1 / ε)) = v by field_simp] at hd
  exact hd

private theorem rescale_circular (T : ℝ) (hε : 0 < ε) (he : ε = d * Real.exp T)
    (k : ℕ) (H Z : ℝ → ℝ) (p : Plane) :
    ε • circular ε k H Z (coords T ε d p) =
      revolution d k (profile T ε H) (profile T ε Z) p := by
  have hangle : 3^k * (p.2 / d) = p.2 / radius d k := by
    unfold radius
    rw [div_div_eq_mul_div]
    ring
  ext i
  fin_cases i <;> simp [circular, coords, revolution, circle, profile, hangle]
  · unfold radius
    linear_combination ((-1:ℝ)^k * (1/3^k) * Real.cos (p.2 / (d / 3^k))) *
      scaled_exp T p.1 hε he
  · unfold radius
    linear_combination ((1:ℝ)/3^k * Real.sin (p.2 / (d / 3^k))) * scaled_exp T p.1 hε he

private theorem rescale_turning (T : ℝ) {u : ℝ} (hε : 0 < ε) (he : ε = d * Real.exp T)
    (hend : CoreEnd B ε δ u k G) :
    TurningEnd B d (T + ε*u) k (rescale T ε d G) := by
  obtain ⟨H,Z,hcol⟩ := hend
  have ht : Tendsto (back T ε) (𝓝 (T + ε*u)) (𝓝 u) := by
    have hc : Continuous (back T ε) := by unfold back; fun_prop
    have heq : back T ε (T + ε*u) = u := by
      rw [back, add_sub_cancel_left, mul_div_cancel_left₀ _ hε.ne']
    simpa only [ContinuousAt, heq] using (hc.continuousAt (x := T + ε*u))
  refine ⟨profile T ε H, profile T ε Z, fun t => back T ε t / δ,
    by unfold back; fun_prop, ?_, ?_⟩
  · unfold Match
    filter_upwards [ht.eventually hcol] with t ht'
    intro x
    exact (congrArg (ε • ·) (ht'.1 (x / d))).trans (rescale_circular T hε he k H Z (t,x))
  · filter_upwards [ht.eventually hcol] with t ht'
    rw [← speed_eq T t B k hε he]
    exact ⟨profile_deriv T hε ht'.2.1, profile_deriv T hε ht'.2.2⟩

theorem rescaled_core (T : ℝ) (hd : 0 < d) (he : ε = d * Real.exp T)
    (hc : Core B ε δ U) :
    ∃ F : Surface, Period d F ∧ (∀ p, p.1 ∈ Icc T (T + ε*U) → Fits B d F p) ∧
      TurningEnd B d T 0 F ∧ TurningEnd B d (T + ε*U) 1 F := by
  have hε : 0 < ε := he.symm ▸ mul_pos hd (Real.exp_pos T)
  obtain ⟨G,hG,hp,hm,h0,h1⟩ := hc
  refine ⟨rescale T ε d G, rescale_period T ε hd hp, rescale_fits T hd hε he hG hm, ?_,
    rescale_turning T hε he h1⟩
  simpa only [mul_zero, add_zero] using rescale_turning T hε he h0

end HyperbolicSpace.Blocks.Extension
