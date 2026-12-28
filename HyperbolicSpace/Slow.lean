import HyperbolicSpace.Ribbon
import HyperbolicSpace.Stability

/-!
A slowly varying parameter in the family of §9. The derivatives through
order two are functions of (λ,u,η,λ',λ''). Their first three arguments
range over a compact box after reduction by the two common periods.
-/

noncomputable section
open scoped ContDiff Real Matrix
open HyperbolicSpace.Annulus

namespace HyperbolicSpace.Ribbon

def slow (δ : ℝ) (l : ℝ → ℝ) : Surface := fun p => reference δ (l p.1) p

def angle (δ : ℝ) (l : ℝ → ℝ) : Plane → ℝ := fun p => theta δ (l p.1) p

section Properties

variable {l : ℝ → ℝ}

theorem contDiff_slow (δ : ℝ) (hl : ContDiff ℝ ∞ l) : ContDiff ℝ ∞ (slow δ l) :=
  (contDiff_reference_family δ).fun_comp (f := fun p : Plane => (l p.1,p)) (by fun_prop)

theorem contDiff_angle (δ : ℝ) (hl : ContDiff ℝ ∞ l) : ContDiff ℝ ∞ (angle δ l) :=
  (contDiff_theta_family δ).fun_comp (f := fun p : Plane => (l p.1,p)) (by fun_prop)

theorem slow_periodic (δ : ℝ) (l : ℝ → ℝ) : IsPeriodic (slow δ l) :=
  fun u => reference_periodic δ (l u) u

theorem slow_equivariant (δ : ℝ) (l : ℝ → ℝ) : IsEquivariant (slow δ l) := by
  rintro ⟨u,t⟩ i
  change reference δ (l u) (u,-t) i = reflectionSign i * reference δ (l u) (u,t) i
  rw [reference_neg]
  fin_cases i <;> simp [reflect4, reflectionSign]

theorem angle_shift (δ : ℝ) (l : ℝ → ℝ) (u t : ℝ) :
    angle δ l (u,t + 2 * π) = angle δ l (u,t) + 2 * π := theta_shift δ (l u) u t

theorem angle_neg (δ : ℝ) (l : ℝ → ℝ) (u t : ℝ) :
    angle δ l (u,-t) = -angle δ l (u,t) := theta_neg δ (l u) u t

theorem da_angle (δ : ℝ) (hl : ContDiff ℝ ∞ l) (p : Plane) :
    da (angle δ l) p = jac δ (l p.1) p := by
  refine da_of_hasDerivAt (contDiff_angle δ hl) ?_
  exact (hasDerivAt_id' p.2).add ((hasDerivAt_pitch (l p.1) p.2).const_mul (h δ p.1))

theorem da_angle_lower_bound {δ : ℝ}
    (hD : ∀ a ∈ Set.Icc (0 : ℝ) (π / 2), ∀ p, 1 / 2 ≤ jac δ a p)
    (hl : ContDiff ℝ ∞ l) (hI : ∀ u, l u ∈ Set.Icc (0 : ℝ) (π / 2)) (p : Plane) :
    1 / 2 ≤ da (angle δ l) p := by
  rw [da_angle δ hl]
  exact hD _ (hI p.1) p

theorem da_slow (δ : ℝ) (hl : ContDiff ℝ ∞ l) (p : Plane) :
    da (slow δ l) p = da (reference δ (l p.1)) p := by
  refine da_of_hasDerivAt (contDiff_slow δ hl) ?_
  exact ((contDiff_reference δ (l p.1)).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))

/-- The angular entry remains exact for every smooth radial path. -/
theorem slow_metric_aa (δ : ℝ) (hl : ContDiff ℝ ∞ l) (p : Plane) :
    da (slow δ l) p ⬝ᵥ da (slow δ l) p = da (angle δ l) p ^ 2 := by
  rw [da_slow δ hl, metric_aa, da_theta, da_angle δ hl]

end Properties

namespace Slow

private abbrev Base := ℝ × Plane
private abbrev WithRate := Base × ℝ
private abbrev State := Base × Plane

private def state (l : ℝ → ℝ) (p : Plane) : State :=
  ((l p.1, p), (deriv l p.1, deriv (deriv l) p.1))

private def atRate (s : State) : WithRate := (s.1,s.2.1)

section Derivatives

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiate a family along (λ(u),u,η), retaining the rate λ' as a variable. -/
private def first (F : Base → E) (v : Plane) (x : WithRate) :=
  fderiv ℝ F x.1 (v.1 * x.2, v)

/-- The derivative of λ' enters exactly once in a second derivative. -/
private def second (F : Base → E) (v w : Plane) (s : State) :=
  fderiv ℝ (first F w) (atRate s) ((v.1 * s.2.1, v),v.1 * s.2.2)

variable {F : Base → E} {l : ℝ → ℝ}

private theorem first_smooth (hF : ContDiff ℝ ∞ F) (v : Plane) :
    ContDiff ℝ ∞ (first F v) :=
  ((hF.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_apply
    ((contDiff_const.mul contDiff_snd).prodMk contDiff_const)

private theorem first_continuous (hF : ContDiff ℝ ∞ F) (v : Plane) :
    Continuous (fun s : State => first F v (atRate s)) :=
  (first_smooth hF v).continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

private theorem second_continuous (hF : ContDiff ℝ ∞ F) (v w : Plane) :
    Continuous (second F v w) := by
  have ha : ContDiff ℝ ∞ atRate := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hd := (first_smooth hF w).fderiv_right (m := ∞) (by simp)
  have hg : ContDiff ℝ ∞ (fun s : State => ((v.1 * s.2.1,v), v.1 * s.2.2)) := by fun_prop
  exact ((hd.comp ha).clm_apply hg).continuous

private theorem first_eq (hF : ContDiff ℝ ∞ F) (hl : ContDiff ℝ ∞ l) (v p : Plane) :
    first F v (atRate (state l p)) =
      fderiv ℝ (fun q : Plane => F (l q.1,q)) p v := by
  have hl' := (hl.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt.comp p hasFDerivAt_fst
  have hp := hl'.prodMk (hasFDerivAt_id (𝕜 := ℝ) p)
  have he := (hF.differentiable (by simp) _).hasFDerivAt.comp p hp
  exact DFunLike.congr_fun he.fderiv.symm v

private theorem second_eq (hF : ContDiff ℝ ∞ F) (hl : ContDiff ℝ ∞ l) (v w p : Plane) :
    second F v w (state l p) =
      fderiv ℝ (fun r => fderiv ℝ (fun q : Plane => F (l q.1,q)) r w) p v := by
  simp_rw [← first_eq hF hl w]
  have hl' := (hl.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt.comp p hasFDerivAt_fst
  have hd := ((contDiff_infty_iff_deriv.mp hl).2.differentiable (by simp)
    p.1).hasDerivAt.hasFDerivAt.comp p hasFDerivAt_fst
  have hp := (hl'.prodMk (hasFDerivAt_id (𝕜 := ℝ) p)).prodMk hd
  have he := ((first_smooth hF w).differentiable (by simp)
    (atRate (state l p))).hasFDerivAt.comp p hp
  exact DFunLike.congr_fun he.fderiv.symm v

end Derivatives

private def surf (δ : ℝ) (x : Base) : Vec := reference δ x.1 x.2
private def shearAngle (δ : ℝ) (x : Base) : ℝ := theta δ x.1 x.2

private theorem surf_smooth (δ : ℝ) : ContDiff ℝ ∞ (surf δ) := contDiff_reference_family δ
private theorem shearAngle_smooth (δ : ℝ) : ContDiff ℝ ∞ (shearAngle δ) := contDiff_theta_family δ

private abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

private def rows (δ : ℝ) (s : State) : Mat :=
  Matrix.of ![first (surf δ) (1,0) (atRate s), first (surf δ) (0,1) (atRate s),
    second (surf δ) (1,0) (1,0) s, second (surf δ) (0,1) (0,1) s]

/-- Two scaled margins and the absolute errors in the three entries of the metric. -/
private def tests (M : ℝ) (A : Mat) (v : Vec) (a b : ℝ) : Fin 5 → ℝ :=
  ![M * |A.det|, M * |1 - 4 * (v ᵥ* A⁻¹) 2 * (v ᵥ* A⁻¹) 3|,
    |A 0 ⬝ᵥ A 0 - (1 + a ^ 2)|, |A 0 ⬝ᵥ A 1 - a * b|, |A 1 ⬝ᵥ A 1 - b ^ 2|]

private def evaluate (δ M : ℝ) (s : State) : Fin 5 → ℝ :=
  tests M (rows δ s) (second (surf δ) (1,0) (0,1) s)
    (first (shearAngle δ) (1,0) (atRate s)) (first (shearAngle δ) (0,1) (atRate s))

private def measured (M : ℝ) (J : Surface) (g : Plane → ℝ) (p : Plane) : Fin 5 → ℝ :=
  ![M * |(frame J p).det|, M * |denominator J p|,
    |du J p ⬝ᵥ du J p - (1 + du g p ^ 2)|,
    |du J p ⬝ᵥ da J p - du g p * da g p|,
    |da J p ⬝ᵥ da J p - da g p ^ 2|]

private theorem rows_state (δ : ℝ) {l : ℝ → ℝ} (hl : ContDiff ℝ ∞ l) (p : Plane) :
    rows δ (state l p) = frame (slow δ l) p := by
  unfold rows
  simp only [first_eq (surf_smooth δ) hl, second_eq (surf_smooth δ) hl]
  rfl

private theorem evaluate_state (δ M : ℝ) {l : ℝ → ℝ} (hl : ContDiff ℝ ∞ l) (p : Plane) :
    evaluate δ M (state l p) = measured M (slow δ l) (angle δ l) p := by
  unfold evaluate
  rw [rows_state δ hl p, second_eq (surf_smooth δ) hl,
    first_eq (shearAngle_smooth δ) hl, first_eq (shearAngle_smooth δ) hl]
  rfl

private theorem state_const (l : ℝ) (p : Plane) :
    state (fun _ => l) p = ((l,p),0) := by
  simp [state, show ((0,0) : Plane) = 0 from rfl]

private theorem rows_const (δ l : ℝ) (p : Plane) :
    rows δ ((l,p),0) = frame (reference δ l) p := by
  rw [← state_const, rows_state δ contDiff_const]
  rfl

private theorem evaluate_const (δ M l : ℝ) (p : Plane) :
    evaluate δ M ((l,p),0) = measured M (reference δ l) (theta δ l) p := by
  rw [← state_const, evaluate_state δ M contDiff_const]
  rfl

private theorem rows_continuous (δ : ℝ) : Continuous (rows δ) := by
  apply continuous_matrix
  intro i j
  fin_cases i
  · exact (continuous_apply j).comp (first_continuous (surf_smooth δ) (1,0))
  · exact (continuous_apply j).comp (first_continuous (surf_smooth δ) (0,1))
  · exact (continuous_apply j).comp (second_continuous (surf_smooth δ) (1,0) (1,0))
  · exact (continuous_apply j).comp (second_continuous (surf_smooth δ) (0,1) (0,1))

private theorem tests_continuousAt {X : Type} [TopologicalSpace X] (M : ℝ)
    {A : X → Mat} {v : X → Vec} {a b : X → ℝ} (hA : Continuous A)
    (hv : Continuous v) (ha : Continuous a) (hb : Continuous b)
    {x : X} (hd : (A x).det ≠ 0) :
    ContinuousAt (fun y => tests M (A y) (v y) (a y) (b y)) x := by
  have hc (i : Fin 4) : ContinuousAt (fun y => (v y ᵥ* (A y)⁻¹) i) x := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.vecMul_smul,
      Pi.smul_apply, smul_eq_mul]
    exact (hA.matrix_det.continuousAt.inv₀ hd).mul
      ((continuous_apply i).comp (hv.matrix_vecMul hA.matrix_adjugate)).continuousAt
  have hr (i : Fin 4) : Continuous (fun y => A y i) :=
    continuous_pi fun j => hA.matrix_elem i j
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact continuousAt_const.mul hA.matrix_det.continuousAt.abs
  · exact continuousAt_const.mul
      (continuousAt_const.sub ((continuousAt_const.mul (hc 2)).mul (hc 3))).abs
  · exact (((hr 0).dotProduct (hr 0)).sub (continuous_const.add (ha.pow 2))).abs.continuousAt
  · exact (((hr 0).dotProduct (hr 1)).sub (ha.mul hb)).abs.continuousAt
  · exact (((hr 1).dotProduct (hr 1)).sub (hb.pow 2)).abs.continuousAt

private theorem evaluate_continuousAt (δ M : ℝ) {s : State}
    (hd : (rows δ s).det ≠ 0) : ContinuousAt (evaluate δ M) s :=
  tests_continuousAt M (rows_continuous δ)
    (second_continuous (surf_smooth δ) (1,0) (0,1))
    (first_continuous (shearAngle_smooth δ) (1,0))
    (first_continuous (shearAngle_smooth δ) (0,1)) hd

section Reduction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Translating a family by a constant changes none of its derivatives. -/
private theorem derivative_shift {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → E} (hF : ContDiff ℝ ∞ F) {d : X} {c : E}
    (he : ∀ x, F (x + d) = F x + c) (x : X) :
    fderiv ℝ F (x + d) = fderiv ℝ F x := by
  have hd := (hF.differentiable (by simp) _).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).add_const d)
  have hcomp : F ∘ (fun y => id y + d) = fun y => F y + c := funext he
  rw [hcomp] at hd
  have hr := hd.fderiv
  rw [fderiv_add_const, ContinuousLinearMap.comp_id] at hr
  exact hr.symm

variable {F : Base → E} {d : Plane} {c : E}

private theorem first_shift (hF : ContDiff ℝ ∞ F)
    (he : ∀ x, F (x + (0,d)) = F x + c) (v : Plane) (x : Base) (a : ℝ) :
    first F v (x + (0,d),a) = first F v (x,a) := by
  simp only [first, derivative_shift hF he]

private theorem second_shift (hF : ContDiff ℝ ∞ F)
    (he : ∀ x, F (x + (0,d)) = F x + c) (v w : Plane) (x : Base) (r : Plane) :
    second F v w (x + (0,d),r) = second F v w (x,r) := by
  have hs (z : WithRate) : first F w (z + ((0,d),0)) = first F w z + 0 := by
    rcases z with ⟨y,a⟩
    simpa only [Prod.mk_add_mk, add_zero] using first_shift hF he w y a
  have hd := derivative_shift (first_smooth hF w) hs (x,r.1)
  simp only [Prod.mk_add_mk, add_zero] at hd
  simp only [second, atRate, hd]

private theorem evaluate_shift (δ M : ℝ)
    (hs : ∀ x, surf δ (x + (0,d)) = surf δ x + 0) {b : ℝ}
    (ha : ∀ x, shearAngle δ (x + (0,d)) = shearAngle δ x + b) (x : Base) (r : Plane) :
    evaluate δ M (x + (0,d),r) = evaluate δ M (x,r) := by
  simp only [evaluate, rows, atRate, first_shift (surf_smooth δ) hs,
    second_shift (surf_smooth δ) hs, first_shift (shearAngle_smooth δ) ha]

private theorem evaluate_radial {δ : ℝ} (hδ : 0 < δ) (M l t : ℝ) (r : Plane) :
    Function.Periodic (fun u => evaluate δ M ((l,u,t),r)) (2 * π * δ) := by
  let d : Plane := (2 * π * δ,0)
  have hs (x : Base) : surf δ (x + (0,d)) = surf δ x + 0 := by
    rcases x with ⟨l₀,u,a⟩
    simp only [surf, d, Prod.mk_add_mk, add_zero]
    exact reference_radial_periodic hδ l₀ a u
  have ha (x : Base) : shearAngle δ (x + (0,d)) = shearAngle δ x + 0 := by
    rcases x with ⟨l₀,u,a⟩
    simp only [shearAngle, d, Prod.mk_add_mk, add_zero]
    exact theta_radial_periodic hδ l₀ a u
  intro u
  simpa only [d, Prod.mk_add_mk, add_zero] using evaluate_shift δ M hs ha (l,u,t) r

private theorem evaluate_angular (δ M l u : ℝ) (r : Plane) :
    Function.Periodic (fun t => evaluate δ M ((l,u,t),r)) (2 * π) := by
  let d : Plane := (0,2 * π)
  have hs (x : Base) : surf δ (x + (0,d)) = surf δ x + 0 := by
    rcases x with ⟨l₀,v,a⟩
    simp only [surf, d, Prod.mk_add_mk, add_zero]
    exact reference_periodic δ l₀ v a
  have ha (x : Base) : shearAngle δ (x + (0,d)) = shearAngle δ x + 2 * π := by
    rcases x with ⟨l₀,v,a⟩
    simp only [shearAngle, d, Prod.mk_add_mk, add_zero]
    exact theta_shift δ l₀ v a
  intro t
  simpa only [d, Prod.mk_add_mk, add_zero] using evaluate_shift δ M hs ha (l,u,t) r

private def box (δ : ℝ) : Set Plane :=
  Set.Icc 0 (2 * π * δ) ×ˢ Set.Icc 0 (2 * π)

/-- Both periods are common to every fixed parameter. Only the base point,
and never the derivatives of the variable parameter, is reduced modulo them. -/
private theorem evaluate_reduce {δ : ℝ} (hδ : 0 < δ) (M l : ℝ) (p r : Plane) :
    ∃ q ∈ box δ, evaluate δ M ((l,p),r) = evaluate δ M ((l,q),r) := by
  obtain ⟨m, hm, _⟩ := existsUnique_sub_zsmul_mem_Ico (mul_pos Real.two_pi_pos hδ) p.1 0
  obtain ⟨n, hn, _⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos p.2 0
  rw [zero_add] at hm hn
  refine ⟨(p.1 - m • (2 * π * δ),p.2 - n • (2 * π)),
    ⟨Set.Ico_subset_Icc_self hm, Set.Ico_subset_Icc_self hn⟩, ?_⟩
  exact ((evaluate_radial hδ M l p.2 r).sub_zsmul_eq (x := p.1) m).symm.trans
    ((evaluate_angular δ M l (p.1 - m • (2 * π * δ)) r).sub_zsmul_eq (x := p.2) n).symm

end Reduction

section Compactness

private def center (δ : ℝ) : Set State :=
  (Set.Icc 0 (π / 2) ×ˢ box δ) ×ˢ {0}

private theorem compact_center (δ : ℝ) : IsCompact (center δ) :=
  (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod isCompact_singleton

private theorem center_nonempty {δ : ℝ} (hδ : 0 < δ) : (center δ).Nonempty := by
  refine ⟨((0,0,0),0), ⟨⟨le_rfl, ?_⟩, ⟨le_rfl, ?_⟩, ⟨le_rfl, ?_⟩⟩, rfl⟩ <;> positivity

private def strong (x : Fin 5 → ℝ) : Prop :=
  2 ≤ x 0 ∧ 2 ≤ x 1 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0

private def safe (ε : ℝ) (x : Fin 5 → ℝ) : Prop :=
  1 ≤ x 0 ∧ 1 ≤ x 1 ∧ x 2 ≤ ε ∧ x 3 ≤ ε ∧ x 4 ≤ ε

private theorem safe_of_dist {x y : Fin 5 → ℝ} {ε : ℝ}
    (hx : strong x) (hd : dist x y < min ε 1) : safe ε y := by
  have h (i : Fin 5) : |x i - y i| < min ε 1 := by
    rw [← Real.dist_eq]
    exact lt_of_le_of_lt (dist_le_pi_dist x y i) hd
  have hguard (i : Fin 5) (hi : 2 ≤ x i) : 1 ≤ y i := by
    linarith only [hi, (lt_min_iff.mp (lt_of_le_of_lt (le_abs_self _) (h i))).2]
  have herr (i : Fin 5) (hi : x i = 0) : y i ≤ ε := by
    linarith only [hi, (lt_min_iff.mp (lt_of_le_of_lt (neg_le_abs _) (h i))).1]
  obtain ⟨h0,h1,h2,h3,h4⟩ := hx
  exact ⟨hguard 0 h0,hguard 1 h1,herr 2 h2,herr 3 h3,herr 4 h4⟩

variable {δ : ℝ}

private theorem center_det (hδ : 0 < δ)
    (hD : ∀ l ∈ Set.Icc (0 : ℝ) (π / 2), ∀ p, 1 / 2 ≤ jac δ l p)
    (s : State) (hs : s ∈ center δ) : (rows δ s).det ≠ 0 := by
  rcases s with ⟨⟨l,p⟩,r⟩
  have hr : r = 0 := hs.2
  rw [hr, rows_const]
  exact frame_reference_ne_zero hδ (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2)
    (hD l hs.1.1 p)).ne'

/-- Choose the margin once at zero rates. It is independent of the metric tolerance. -/
private theorem center_margin (hδ : 0 < δ)
    (hD : ∀ l ∈ Set.Icc (0 : ℝ) (π / 2), ∀ p, 1 / 2 ≤ jac δ l p) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ s ∈ center δ, strong (evaluate δ M s) := by
  obtain ⟨s₀,hs₀,hmin⟩ := (compact_center δ).exists_isMinOn (center_nonempty hδ)
    (rows_continuous δ).matrix_det.abs.continuousOn
  let m := min 1 |(rows δ s₀).det|
  have hm : 0 < m := lt_min zero_lt_one (abs_pos.mpr (center_det hδ hD s₀ hs₀))
  let M := 2 / m
  have hM : 2 ≤ M := by
    apply (le_div_iff₀ hm).mpr
    linarith [show m ≤ 1 from min_le_left _ _]
  refine ⟨M, by linarith, ?_⟩
  rintro ⟨⟨l,p⟩,r⟩ hs
  have hr : r = 0 := hs.2
  subst r
  have hj : jac δ l p ≠ 0 :=
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (hD l hs.1.1 p)).ne'
  have hl : m ≤ |(rows δ ((l,p),0)).det| := (min_le_right _ _).trans (hmin hs)
  rw [rows_const] at hl
  have hdet : 2 ≤ M * |(frame (reference δ l) p).det| := by
    calc
      2 = M * m := (div_mul_cancel₀ _ hm.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by linarith)
  rw [evaluate_const]
  simp [strong, measured, reference_denominator hδ hj,
    metric_uu hδ, metric_ua hδ, metric_aa, hdet, hM]

private theorem uniform_rates (hδ : 0 < δ)
    (hD : ∀ l ∈ Set.Icc (0 : ℝ) (π / 2), ∀ p, 1 / 2 ≤ jac δ l p)
    {M : ℝ} (hM : ∀ s ∈ center δ, strong (evaluate δ M s))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ l ∈ Set.Icc (0 : ℝ) (π / 2), ∀ p r : Plane,
      |r.1| ≤ c → |r.2| ≤ c → safe ε (evaluate δ M ((l,p),r)) := by
  have hc (s : State) (hs : s ∈ center δ) : ContinuousAt (evaluate δ M) s :=
    evaluate_continuousAt δ M (center_det hδ hD s hs)
  obtain ⟨ρ,hρ,hsub⟩ := Metric.uniformity_basis_dist.mem_iff.mp
    ((compact_center δ).uniformContinuousAt_of_continuousAt (evaluate δ M) hc
      (Metric.dist_mem_uniformity (lt_min hε zero_lt_one)))
  refine ⟨ρ/2, by positivity, ?_⟩
  intro l hl p r h1 h2
  obtain ⟨q,hq,he⟩ := evaluate_reduce hδ M l p r
  rw [he]
  have hs : ((l,q), (0 : Plane)) ∈ center δ := ⟨⟨hl,hq⟩,rfl⟩
  refine safe_of_dist (hM _ hs) ?_
  have hd : dist (((l,q),0) : State) ((l,q),r) < ρ := by
    rw [Prod.dist_eq, dist_self, dist_zero_left, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs, max_lt_iff, max_lt_iff]
    exact ⟨hρ, by linarith, by linarith⟩
  exact hsub (a := (((l,q),0),((l,q),r))) hd hs

end Compactness

end Slow

open Slow

/-- Every sufficiently slow parameter path has a common frame margin.
The lower bound is fixed before the requested metric error is chosen. -/
theorem slow_estimates {δ : ℝ} (hδ : 0 < δ)
    (hD : ∀ l ∈ Set.Icc (0 : ℝ) (π / 2), ∀ p, 1 / 2 ≤ jac δ l p) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ l : ℝ → ℝ, ContDiff ℝ ∞ l →
      (∀ u, l u ∈ Set.Icc (0 : ℝ) (π / 2)) →
      (∀ u, |deriv l u| ≤ c ∧ |deriv (deriv l) u| ≤ c) →
      Guard M (slow δ l) ∧ ∀ p : Plane,
        |du (slow δ l) p ⬝ᵥ du (slow δ l) p - (1 + du (angle δ l) p ^ 2)| ≤ ε ∧
        |du (slow δ l) p ⬝ᵥ da (slow δ l) p - du (angle δ l) p * da (angle δ l) p| ≤ ε ∧
        |da (slow δ l) p ⬝ᵥ da (slow δ l) p - da (angle δ l) p ^ 2| ≤ ε := by
  obtain ⟨M,hM,hm⟩ := center_margin hδ hD
  refine ⟨M,hM,fun ε hε => ?_⟩
  obtain ⟨c,hc,hr⟩ := uniform_rates hδ hD hm hε
  refine ⟨c,hc,fun l hl hI hsmall => ?_⟩
  have h (p : Plane) : safe ε (measured M (slow δ l) (angle δ l) p) := by
    rw [← evaluate_state δ M hl]
    exact hr (l p.1) (hI p.1) p (deriv l p.1,deriv (deriv l) p.1)
      (hsmall p.1).1 (hsmall p.1).2
  exact ⟨fun p => ⟨(h p).1,(h p).2.1⟩, fun p => (h p).2.2⟩

end HyperbolicSpace.Ribbon
