import HyperbolicSpace.Definitions
import HyperbolicSpace.Core

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-!
Sections 10–11. Circular collars in physical coordinates.
The freedom to choose the direction of the remaining radial speed
allows the two planar profile curves to become straight near the endpoints.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology Real

namespace HyperbolicSpace.Blocks.Extension
open HyperbolicSpace.Annulus

/-- Local smoothness and the desired metric, including at strip boundaries. -/
def Fits (B d : ℝ) (F : Surface) (p : Plane) : Prop :=
  ContDiffAt ℝ ∞ F p ∧ ∀ x y, fderiv ℝ F p x ⬝ᵥ fderiv ℝ F p y =
    (1 - B * d^2 * Real.exp (2 * p.1)) * x.1 * y.1 + Real.exp (2 * p.1) * x.2 * y.2

def Period (d : ℝ) (F : Surface) : Prop :=
  ∀ t, Function.Periodic (fun x => F (t,x)) (2 * π * d)

def coeff (B d : ℝ) (k : ℕ) : ℝ := B*d^2 + (radius d k)^2

def radial (R t : ℝ) : ℝ := Real.sqrt (1 - R * Real.exp (2*t))

/-- The two profile components on the inner collar follow a prescribed angle φ. -/
def TurningEnd (B d r : ℝ) (k : ℕ) (F : Surface) : Prop :=
  ∃ H Z φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
    Match r F (revolution d k H Z) ∧
    ∀ᶠ t in 𝓝 r,
      HasDerivAt H ((-1:ℝ)^k * radial (coeff B d k) t * (-Real.sin (φ t))) t ∧
      HasDerivAt Z (radial (coeff B d k) t * Real.cos (φ t)) t

section Revolution

variable {d : ℝ} {k : ℕ} {H Z : ℝ → ℝ} {p : Plane}

theorem revolution_period (hd : 0 < d) (k : ℕ) (H Z : ℝ → ℝ) :
    Period d (revolution d k H Z) := by
  intro t x
  have he : (x + 2 * π * d) / radius d k =
      x / radius d k + (↑(3^k : ℕ) : ℝ) * (2 * π) := by
    unfold radius
    push_cast
    field_simp
  simp only [revolution, circle, he, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

private theorem smooth_revolution (d : ℝ) (k : ℕ)
    (hH : ContDiffAt ℝ ∞ H p.1) (hZ : ContDiffAt ℝ ∞ Z p.1) :
    ContDiffAt ℝ ∞ (revolution d k H Z) p := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · simp [revolution, circle]
    fun_prop
  · simp [revolution, circle]
    fun_prop
  · exact hH.comp p contDiffAt_fst
  · exact hZ.comp p contDiffAt_fst

private theorem fderiv_quad {f g j m : Plane → ℝ} {a b c e : Plane →L[ℝ] ℝ}
    (hf : HasFDerivAt f a p) (hg : HasFDerivAt g b p)
    (hj : HasFDerivAt j c p) (hm : HasFDerivAt m e p) (v : Plane) :
    fderiv ℝ (fun q => ![f q,g q,j q,m q]) p v = ![a v,b v,c v,e v] := by
  have ht : HasFDerivAt (fun q => ![f q,g q,j q,m q])
      (ContinuousLinearMap.pi ![a,b,c,e]) p := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hf
    · exact hg
    · exact hj
    · exact hm
  rw [ht.fderiv]
  ext i
  fin_cases i <;> rfl

private theorem fderiv_revolution {h z : ℝ} (hd : 0 < d) (k : ℕ)
    (hH : HasDerivAt H h p.1) (hZ : HasDerivAt Z z p.1) (v : Plane) :
    fderiv ℝ (revolution d k H Z) p v =
    ![(-1:ℝ)^k * Real.exp p.1 * (radius d k * v.1 * Real.cos (p.2 / radius d k)
        - v.2 * Real.sin (p.2 / radius d k)),
      Real.exp p.1 * (radius d k * v.1 * Real.sin (p.2 / radius d k)
        + v.2 * Real.cos (p.2 / radius d k)), h*v.1,z*v.1] := by
  have ht := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).exp
  have ha := ((hasDerivAt_id' p.2).div_const (radius d k)).comp_hasFDerivAt
    (𝕜 := ℝ) (f := Prod.snd) p hasFDerivAt_snd
  have h0 := (ht.const_mul ((-1:ℝ)^k * radius d k)).fun_mul ha.cos
  have h1 := (ht.const_mul (radius d k)).fun_mul ha.sin
  have he := fderiv_quad h0 h1 (hH.comp_hasFDerivAt p hasFDerivAt_fst)
    (hZ.comp_hasFDerivAt p hasFDerivAt_fst) v
  have hr : 0 < radius d k := by unfold radius; positivity
  unfold revolution
  simp only [circle, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine he.trans ?_
  ext i
  fin_cases i <;> simp [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    <;> field_simp <;> ring

private theorem sign_sq (k : ℕ) : ((-1:ℝ)^k)^2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private theorem circular_dot (σ b e C S u x v y : ℝ)
    (hσ : σ^2 = 1) (htr : C^2 + S^2 = 1) :
    σ*e*(b*u*C - x*S) * (σ*e*(b*v*C - y*S)) +
    e*(b*u*S + x*C) * (e*(b*v*S + y*C)) =
    e^2 * (b^2 * u * v + x*y) := by
  linear_combination e^2 * (b*u*C - x*S) * (b*v*C - y*S) * hσ +
    e^2 * (b^2 * u * v + x*y) * htr

theorem fits_revolution {B : ℝ} {h z : ℝ} (hd : 0 < d)
    (hHs : ContDiffAt ℝ ∞ H p.1) (hZs : ContDiffAt ℝ ∞ Z p.1)
    (hH : HasDerivAt H h p.1) (hZ : HasDerivAt Z z p.1)
    (hs : h^2 + z^2 = 1 - coeff B d k * Real.exp (2*p.1)) :
    Fits B d (revolution d k H Z) p := by
  refine ⟨smooth_revolution d k hHs hZs, fun x y => ?_⟩
  rw [fderiv_revolution hd k hH hZ, fderiv_revolution hd k hH hZ]
  simp only [dotProduct, Fin.sum_univ_four, Matrix.cons_val]
  rw [circular_dot _ _ _ _ _ _ _ _ _ (sign_sq k) (Real.cos_sq_add_sin_sq _)]
  have he : Real.exp (2*p.1) = Real.exp p.1 ^ 2 := by rw [two_mul, Real.exp_add, sq]
  rw [he] at hs ⊢
  unfold coeff at hs
  linear_combination x.1 * y.1 * hs

end Revolution

section Profiles

private def primitive (f : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  b + ∫ v in a..t, f v

private theorem primitive_deriv {f : ℝ → ℝ} (hf : Continuous f) (a b t : ℝ) :
    HasDerivAt (primitive f a b) (f t) t :=
  (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a t)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).const_add b

private theorem primitive_smooth {R : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hs : ∀ v, 0 < 1 - R * Real.exp (2*v) → ContDiffAt ℝ ∞ f v)
    (a b : ℝ) {t : ℝ} (ht : 0 < 1 - R * Real.exp (2*t)) :
    ContDiffAt ℝ ∞ (primitive f a b) t := by
  let U := {v : ℝ | 0 < 1 - R * Real.exp (2*v)}
  have ho : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hd : deriv (primitive f a b) = f := funext fun v => (primitive_deriv hf a b v).deriv
  have hc : ContDiffOn ℝ ∞ (primitive f a b) U := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen ho, hd]
    exact ⟨fun v _ => (primitive_deriv hf a b v).differentiableAt.differentiableWithinAt,
      fun v hv => (hs v hv).contDiffWithinAt⟩
  exact hc.contDiffAt (ho.mem_nhds ht)

private theorem radial_continuous (R : ℝ) : Continuous (radial R) := by
  unfold radial
  fun_prop

private theorem radial_smooth {R t : ℝ} (ht : 0 < 1 - R * Real.exp (2*t)) :
    ContDiffAt ℝ ∞ (radial R) t := by
  unfold radial
  exact ContDiffAt.sqrt (by fun_prop) ht.ne'

private theorem axial_deriv (R t : ℝ) : HasDerivAt (axial R) (radial R t) t :=
  intervalIntegral.integral_hasDerivAt_right ((radial_continuous R).intervalIntegrable 0 t)
    ((radial_continuous R).stronglyMeasurableAtFilter _ _) (radial_continuous R).continuousAt

/-- Equality of derivatives on a neighbourhood fixes the difference on a
possibly smaller open interval, without a global smoothness requirement. -/
private theorem local_difference {f g : ℝ → ℝ} {r : ℝ}
    (he : ∀ᶠ t in 𝓝 r, ∃ y, HasDerivAt f y t ∧ HasDerivAt g y t) :
    ∀ᶠ t in 𝓝 r, f t - g t = f r - g r := by
  obtain ⟨a,b,hr,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  have hd (v) (hv : v ∈ Ioo a b) : HasDerivAt (f - g) 0 v := by
    obtain ⟨y,hf,hg⟩ := hab hv
    simpa only [sub_self] using hf.sub hg
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
  have hn := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := f - g) (C := 0) (fun v hv => (hd v hv).differentiableAt)
    (fun v hv => by rw [(hd v hv).deriv, norm_zero]) (convex_Ioo a b) hr ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hn
  exact hn

/-- The same angular cutoff works in either direction along the strip. -/
private theorem cut_angle {r s : ℝ} (hrs : r ≠ s) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ᶠ t in 𝓝 r, ψ t = φ t) ∧
      (∀ᶠ t in 𝓝 s, ψ t = 0) := by
  let x : ℝ → ℝ := fun t => 3 * ((t - s) / (r - s)) - 1
  have hx : ContDiff ℝ ∞ x := by unfold x; fun_prop
  have h₁ : 1 < x r := by simp [x, div_self (sub_ne_zero.mpr hrs)]; norm_num
  have h₀ : x s < 0 := by simp [x]
  refine ⟨fun t => Real.smoothTransition (x t) * φ t,
    (Real.smoothTransition.contDiff.fun_comp hx).mul hφ, ?_, ?_⟩
  · filter_upwards [hx.continuous.continuousAt.eventually (lt_mem_nhds h₁)] with t ht
    rw [Real.smoothTransition.one_of_one_le (le_of_lt ht), one_mul]
  · filter_upwards [hx.continuous.continuousAt.eventually (gt_mem_nhds h₀)] with t ht
    rw [Real.smoothTransition.zero_of_nonpos (le_of_lt ht), zero_mul]

private theorem profile_speed (R t v : ℝ) (k : ℕ) (ht : 0 < 1 - R * Real.exp (2*t)) :
    ((-1:ℝ)^k * radial R t * (-Real.sin v)) ^ 2 +
      (radial R t * Real.cos v) ^ 2 = 1 - R * Real.exp (2*t) := by
  have he : radial R t ^ 2 = 1 - R * Real.exp (2*t) := Real.sq_sqrt ht.le
  rw [mul_pow, mul_pow, mul_pow, sign_sq, one_mul, neg_sq, ← mul_add,
    Real.sin_sq_add_cos_sq, mul_one, he]

/-- Continue a circular core collar from r towards the endpoint s, where
the turning angle vanishes. The profile values at r fix both constants. -/
theorem turn {B d r s : ℝ} {k : ℕ} {F : Surface}
    (hd : 0 < d) (hrs : r ≠ s) (hend : TurningEnd B d r k F) :
    ∃ (L : Surface) (v : Vec), Period d L ∧
      (∀ p : Plane, 0 < 1 - coeff B d k * Real.exp (2*p.1) → Fits B d L p) ∧
      Match r F L ∧ Match s L (fun p => endMap B d k p + v) := by
  obtain ⟨H,Z,φ,hφ,hF,hder⟩ := hend
  obtain ⟨ψ,hψ,hr,hs⟩ := cut_angle hrs hφ
  let R := coeff B d k
  let f (t : ℝ) := (-1:ℝ)^k * radial R t * (-Real.sin (ψ t))
  let g (t : ℝ) := radial R t * Real.cos (ψ t)
  have hf : Continuous f :=
    (continuous_const.mul (radial_continuous R)).mul (Real.continuous_sin.comp hψ.continuous).neg
  have hg : Continuous g := (radial_continuous R).mul (Real.continuous_cos.comp hψ.continuous)
  let P := primitive f r (H r)
  let Q := primitive g r (Z r)
  have hp (t) : HasDerivAt P (f t) t := primitive_deriv hf _ _ _
  have hq (t) : HasDerivAt Q (g t) t := primitive_deriv hg _ _ _
  refine ⟨revolution d k P Q, ![0,0,P s,Q s - axial R s],
    revolution_period hd _ _ _, ?_, ?_, ?_⟩
  · intro p ht
    have hP : ContDiffAt ℝ ∞ P p.1 := primitive_smooth (R := R) hf
      (fun t hv => (contDiffAt_const.mul (radial_smooth hv)).mul hψ.contDiffAt.sin.neg)
      _ _ ht
    have hQ : ContDiffAt ℝ ∞ Q p.1 := primitive_smooth (R := R) hg
      (fun t hv => (radial_smooth hv).mul hψ.contDiffAt.cos) _ _ ht
    exact fits_revolution hd hP hQ (hp p.1) (hq p.1) (profile_speed R p.1 (ψ p.1) k ht)
  · have hP : ∀ᶠ t in 𝓝 r, P t - H t = P r - H r := by
      apply local_difference
      filter_upwards [hr,hder] with t ht hv
      exact ⟨f t, hp t, by simpa only [f, R, ht] using hv.1⟩
    have hQ : ∀ᶠ t in 𝓝 r, Q t - Z t = Q r - Z r := by
      apply local_difference
      filter_upwards [hr,hder] with t ht hv
      exact ⟨g t, hq t, by simpa only [g, R, ht] using hv.2⟩
    have hPr : P r = H r := by simp [P, primitive]
    have hQr : Q r = Z r := by simp [Q, primitive]
    unfold Match at hF ⊢
    filter_upwards [hF,hP,hQ] with t hft hpt hqt
    rw [hPr, sub_self, sub_eq_zero] at hpt
    rw [hQr, sub_self, sub_eq_zero] at hqt
    intro x
    simp only [hft x, revolution, hpt, hqt]
  · have hP : ∀ᶠ t in 𝓝 s, P t - 0 = P s - 0 := by
      apply local_difference (g := fun _ => 0)
      filter_upwards [hs] with t ht
      exact ⟨0, by simpa [f, ht] using hp t, hasDerivAt_const t 0⟩
    have hQ : ∀ᶠ t in 𝓝 s, Q t - axial R t = Q s - axial R s := by
      apply local_difference
      filter_upwards [hs] with t ht
      exact ⟨radial R t, by simpa [g, ht] using hq t, axial_deriv R t⟩
    unfold Match
    filter_upwards [hP,hQ] with t hpt hqt
    rw [sub_zero, sub_zero] at hpt
    intro x
    ext i
    fin_cases i <;> simp [revolution, endMap, hpt, R, coeff]
    change Q t = axial R t + (Q s - axial R s)
    linarith

end Profiles

end HyperbolicSpace.Blocks.Extension
