import HyperbolicPlane.Transport
import HyperbolicPlane.ProjectorModel

/-! The normal projection, admissible translation and leading metric coefficients of §3. -/

noncomputable section
open scoped Matrix

namespace HyperbolicPlane.Profiles

private theorem pair_comm {n : ℕ} (u v : V n) : dot u v = dot v u := by simp [dot, mul_comm]
private theorem pair_smul {n : ℕ} (r : ℝ) (u v : V n) : dot (r • u) v = r * dot u v := by
  simp [dot, Finset.mul_sum, mul_assoc]
private theorem pair_smul_right {n : ℕ} (u : V n) (r : ℝ) (v : V n) : dot u (r • v) = r * dot u v := by
  rw [pair_comm, pair_smul, pair_comm v u]
private theorem pair_add {n : ℕ} (u v w : V n) : dot (u+v) w = dot u w + dot v w := by
  simp [dot, add_mul, Finset.sum_add_distrib]
private theorem pair_add_right {n : ℕ} (u v w : V n) : dot u (v+w) = dot u v + dot u w := by
  rw [pair_comm, pair_add, pair_comm v u, pair_comm w u]
private theorem pair_sub {n : ℕ} (u v w : V n) : dot (u-v) w = dot u w - dot v w := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]
private theorem pair_nonneg {n : ℕ} (u : V n) : 0 ≤ dot u u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem coord_lift {s : Seed} {c : ℝ} {E : Frame} (h : ParallelFrame s c E)
    (t : ℝ) (v : V 2) : coordinates E t (liftVec E t v) = v := by
  funext i
  fin_cases i <;> simp [coordinates, liftVec, pair_add_right, pair_smul_right, (h.2 t _ _).1]

private theorem dot_lift (E : Frame) (t : ℝ) (v : V 2) (w : V 4) :
    dot (liftVec E t v) w = dot v (coordinates E t w) := by
  simp [liftVec, coordinates, dot, Fin.sum_univ_two, Finset.mul_sum, add_mul, Finset.sum_add_distrib, mul_assoc]

private theorem lift_dot_lift {s : Seed} {c : ℝ} {E : Frame} (h : ParallelFrame s c E)
    (t : ℝ) (v w : V 2) : dot (liftVec E t v) (liftVec E t w) = dot v w := by rw [dot_lift, coord_lift h]

private theorem split_normal {g : Geometry} (h : ParallelFrame g.seed g.c g.E) (t : ℝ) (v : V 2) :
    dot (splitD g t) (liftVec g.E t v) = 0 := by
  rw [splitD, pair_sub, projectedV, lift_dot_lift h, pair_comm (g.c • e₁), dot_lift, pair_comm v, sub_self]

/-- The squared norms of the two orthogonal components of the translation add to `c²`. -/
theorem projected_split_pythagoras {g : Geometry} (h : ParallelFrame g.seed g.c g.E) (t : ℝ) :
    dot (projectedV g t) (projectedV g t) + dot (splitD g t) (splitD g t) = g.c^2 := by
  have horth : dot (splitD g t) (projectedV g t) = 0 := split_normal h t _
  have hrev := (pair_comm (projectedV g t) (splitD g t)).trans horth
  have he : projectedV g t + splitD g t = g.c • e₁ := by simp [splitD]
  have hsum := congrArg (fun v : V 4 => dot v v) he
  simp only [pair_add, pair_add_right, pair_smul, pair_smul_right, horth, hrev, zero_add, add_zero] at hsum
  simpa [dot, e₁, Fin.sum_univ_four, sq] using hsum

/-- Rotation and the isometry of the frame give the exact squared bias. -/
theorem bias_sq {g : Geometry} (h : ParallelFrame g.seed g.c g.E) (t : ℝ) :
    dot (bias g t) (bias g t) = (radius g t)⁻¹^2 * dot (projectedV g t) (projectedV g t) := by
  rw [bias, pair_smul, pair_smul_right, rotate_dot]
  rw [projectedV, coord_lift h, lift_dot_lift h]
  ring

/-- The speed `1/8` is admissible for every positive twist and every parallel choice of frame. -/
theorem admissible_eighth (s : Seed) (frames : FrameChoice s) (ω : ℝ) (hω : 0 < ω) :
    Admissible s ω (1/8) (frames.frameAt (1/8)) := by
  have hf := frames.parallel (1/8) (by norm_num) (by norm_num)
  refine ⟨hω, by norm_num, by norm_num, hf, ?_⟩
  intro t
  let g : Geometry := ⟨s,ω,1/8,frames.frameAt (1/8),.center⟩
  have hp := projected_split_pythagoras (g := g) hf t
  have hv := pair_nonneg (projectedV g t)
  have hd := pair_nonneg (splitD g t)
  change _ = ((1:ℝ)/8)^2 at hp
  have hcos : 1 ≤ Real.cosh t^2 := one_le_pow₀ (Real.one_le_cosh t)
  have hr : 0 < Real.cosh t^2 - dot (splitD g t) (splitD g t) := by linarith
  change 0 < radius g t ∧ dot (bias g t) (bias g t) ≤ _
  have hrp : 0 < radius g t := Real.sqrt_pos.mpr hr
  refine ⟨hrp, ?_⟩
  rw [bias_sq hf, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (sq_pos_of_pos hrp)]
  have he : radius g t ^ 2 = _ := Real.sq_sqrt hr.le
  rw [he]
  linarith

/-- Radius positivity holds on every cell for an admissible geometry. -/
private theorem radius_pos {g : Geometry} (h : Admissible g.seed g.speed g.c g.E) (t : ℝ) :
    0 < radius g t := (h.2.2.2.2 t).1

private theorem angular_unit (A s : ℝ) (η : V 2) (θ : ℝ) :
    dot (reparametrized A s η θ) (reparametrized A s η θ) = 1 := by
  simp [reparametrized, template, dot, Fin.sum_univ_two, ← sq, Real.cos_sq_add_sin_sq]

/-- The normal angular velocity has the prescribed pointwise Euclidean length. -/
theorem velocity_sq {g : Geometry} (h : Admissible g.seed g.speed g.c g.E) (t θ : ℝ) :
    dot (velocity g t θ) (velocity g t θ) = radius g t^2 := by
  simp [velocity, pair_smul, pair_smul_right, lift_dot_lift h.2.2.2.1, rotate_dot, angular_unit, sq]

/-- The full leading fast derivative has squared length `cosh² t`. -/
theorem fullX_sq {g : Geometry} (h : Admissible g.seed g.speed g.c g.E) (t θ : ℝ) :
    dot (fullX g t θ) (fullX g t θ) = Real.cosh t^2 := by
  have ho : dot (splitD g t) (velocity g t θ) = 0 := by
    simp [velocity, pair_smul_right, split_normal h.2.2.2.1]
  have hov := (pair_comm (velocity g t θ) (splitD g t)).trans ho
  have hr := radius_pos h t
  have hsq : radius g t^2 = Real.cosh t^2 - dot (splitD g t) (splitD g t) :=
    Real.sq_sqrt (Real.sqrt_pos.mp hr).le
  simp [fullX, pair_add, pair_add_right, ho, hov, velocity_sq h, hsq]

/-- The mixed coefficient comes entirely from the original translation. -/
theorem seedY_dot_fullX {g : Geometry} (h : Admissible g.seed g.speed g.c g.E) (t θ : ℝ) :
    dot (seedY g.seed g.c t) (fullX g t θ) = g.c * (g.seed.p₀ * Real.arctan t) := by
  have hE (i : Fin 2) := (h.2.2.2.1.2 t i i).2.1
  have hn (v : V 2) : dot (liftVec g.E t v) (seedY g.seed g.c t) = 0 := by
    simp [liftVec, pair_add, pair_smul, hE]
  rw [pair_comm, fullX, pair_add, splitD, pair_sub, projectedV, hn, velocity]
  simp only [pair_smul, hn]
  simp [e₁, seedY, dot, Fin.sum_univ_four]

/-- On its active cell, the transition parameter stays in the interval of the angular profiles. -/
theorem switching_mem {cell : Cell} {t : ℝ} (s : Seed) (ht : belongs cell t) :
    switching s cell t ∈ Set.Icc (0:ℝ) 1 := by
  have hwidth : 0 < width := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  cases cell with
  | center => exact ⟨le_rfl, zero_le_one⟩
  | positive j =>
    obtain ⟨hl, hr⟩ := ht
    exact s.χ_ranges _ ⟨by linarith [(le_div_iff₀ hwidth).mpr hl], by linarith [(div_le_iff₀ hwidth).mpr hr]⟩
  | negative j =>
    obtain ⟨hl, hr⟩ := ht
    exact s.χ_ranges _ ⟨by linarith [(le_div_iff₀ hwidth).mpr hl], by linarith [(div_le_iff₀ hwidth).mpr hr]⟩

private def rotCLM (a : ℝ) : V 2 →L[ℝ] V 2 := LinearMap.toContinuousLinearMap
  { toFun := rotate a
    map_add' := by intro v w; ext i; fin_cases i <;> simp [rotate] <;> ring
    map_smul' := by intro r v; ext i; fin_cases i <;> simp [rotate] <;> ring }

private def liftCLM (E : Frame) (t : ℝ) : V 2 →L[ℝ] V 4 := LinearMap.toContinuousLinearMap
  { toFun := liftVec E t
    map_add' := by intro v w; ext i; simp [liftVec]; ring
    map_smul' := by intro r v; ext i; simp [liftVec]; ring }

private theorem reparamContinuous (A s : ℝ) (η : V 2) : Continuous (reparametrized A s η) :=
  (template_continuous A s).comp (continuous_iff_continuousAt.mpr fun u =>
    (angleInverse_hasDerivAt A s (tilt A s η) u).continuousAt)

private theorem rot_cancel (r : ℝ) (v : V 2) : rotate r (rotate (-r) v) = v := by
  ext i
  fin_cases i <;> simp [rotate]
  · linear_combination v 0 * Real.sin_sq_add_cos_sq r
  · linear_combination v 1 * Real.sin_sq_add_cos_sq r

/-- The velocity averaged through the reparametrized angle is the projected translation. -/
theorem mean_velocity_all_switches {g : Geometry} (h : Admissible g.seed g.speed g.c g.E) (t : ℝ)
     : mean (velocity g t) = projectedV g t := by
  let w := reparametrized g.seed.amplitude (switching g.seed g.cell t) (bias g t)
  let L := (radius g t) • (liftCLM g.E t).comp (rotCLM (g.speed*t))
  have hc : Continuous w := reparamContinuous ..
  have hw : mean w = bias g t := mean_reparametrized_all_switches g.seed.amplitude_gt (h.2.2.2.2 t).2
  change mean (fun u => L (w u)) = projectedV g t
  rw [mean_linear L hc, hw]
  change (radius g t) • (liftCLM g.E t) ((rotCLM (g.speed*t)) ((radius g t)⁻¹ •
    (rotate (-g.speed*t) (coordinates g.E t (projectedV g t))))) = _
  rw [map_smul, map_smul, smul_smul, mul_inv_cancel₀ (radius_pos h t).ne', one_smul]
  change liftVec g.E t (rotate (g.speed*t) (rotate (-g.speed*t) (coordinates g.E t (projectedV g t)))) = _
  rw [neg_mul, rot_cancel, projectedV, coord_lift h.2.2.2.1]

private def normalAngle (g : Geometry) (t u : ℝ) : V 2 :=
  rotate (g.speed*t) (reparametrized g.seed.amplitude (switching g.seed g.cell t) (bias g t) u)

private theorem normalAngle_one (g : Geometry) (t u : ℝ) :
    dot (normalAngle g t u) (normalAngle g t u) = 1 := by rw [normalAngle, rotate_dot, angular_unit]

private theorem Qnormal_apply {g : Geometry} (h : Admissible g.seed g.speed g.c g.E)
    (t u : ℝ) (i j : Fin 2) :
    Qnormal g t u i j = (if i=j then 1 else 0) - normalAngle g t u i * normalAngle g t u j := by
  have hc : coordinates g.E t (velocity g t u) = radius g t • normalAngle g t u := by
    funext k
    change dot (g.E t k) (radius g t • liftVec g.E t (normalAngle g t u)) = _
    rw [pair_smul_right]
    exact congrArg (radius g t * ·) (congrFun (coord_lift h.2.2.2.1 t (normalAngle g t u)) k)
  unfold Qnormal
  rw [hc]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [(radius_pos h t).ne']

/-- The physical projector is exactly the rotated angular model, after division by the
nonzero radius. This identifies its averaged matrix throughout the parameter family. -/
theorem Qnormal_model {g : Geometry} (h : Admissible g.seed g.speed g.c g.E) (t u : ℝ) :
    Qnormal g t u = modelProjector g.seed.amplitude (switching g.seed g.cell t) (bias g t) (g.speed*t) u :=
  funext fun i => funext fun j => Qnormal_apply h t u i j

/-- On each real slice, the averaged projector has positive quadratic form. -/
theorem mean_Qnormal_pos_all_switches {g : Geometry} (h : Admissible g.seed g.speed g.c g.E)
    (t : ℝ) (v : V 2) (hv : v ≠ 0) :
    0 < dot v ((fun i j => mean (fun u => Qnormal g t u i j) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) := by
  simp only [Qnormal_model h]
  exact model_mean_positive g.seed.amplitude_gt _ _ _ v hv

/-- The matrix inverted in the profile recursion is invertible on each slice. -/
theorem mean_Qnormal_isUnit_all_switches {g : Geometry} (h : Admissible g.seed g.speed g.c g.E) (t : ℝ) :
    IsUnit (M := Matrix (Fin 2) (Fin 2) ℝ) (fun i j => mean (fun u => Qnormal g t u i j)) := by
  simp only [Qnormal_model h]
  exact model_mean_isUnit g.seed.amplitude_gt _ _ _

private def coordinateCLM (E : Frame) (t : ℝ) : V 4 →L[ℝ] V 2 := LinearMap.toContinuousLinearMap
  { toFun := coordinates E t
    map_add' := by intro v w; ext i; exact pair_add_right .. 
    map_smul' := by intro r v; ext i; exact pair_smul_right .. }

private def matVecCLM (v : V 2) : (Fin 2 → V 2) →L[ℝ] V 2 := LinearMap.toContinuousLinearMap
  { toFun := fun M => (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v
    map_add' := by intro M N; exact Matrix.add_mulVec .. 
    map_smul' := by intro r M; exact Matrix.smul_mulVec .. }

/-- The normal correction in (3.13) has mean zero for each continuous scalar forcing q. -/
theorem projected_angular_mean_zero {g : Geometry} (hg : Admissible g.seed g.speed g.c g.E)
    (t : ℝ)  (q : ℝ → ℝ) (hq : Continuous q) :
    let w := fun θ => (q θ / (radius g t)^2) • velocity g t θ
    let M : Matrix (Fin 2) (Fin 2) ℝ := fun i j => mean (fun u => Qnormal g t u i j)
    mean (fun θ => w θ - liftVec g.E t (Qnormal g t θ *ᵥ M⁻¹ *ᵥ coordinates g.E t (mean w))) = 0 := by
  let W := fun θ => (q θ / radius g t ^ 2) • velocity g t θ
  let C := coordinateCLM g.E t
  let L := liftCLM g.E t
  let Q : ℝ → Fin 2 → V 2 := Qnormal g t
  let M : Matrix (Fin 2) (Fin 2) ℝ := fun i j => mean (fun u => Q u i j)
  let z := M⁻¹ *ᵥ C (mean W)
  have hangle : Continuous (normalAngle g t) :=
    (rotCLM (g.speed*t)).continuous.comp (reparamContinuous ..)
  have hW : Continuous W :=
    (hq.div_const _).smul (continuous_const.smul (L.continuous.comp hangle))
  have hQ : Continuous Q := continuous_pi fun i => continuous_pi fun j => by
    simp only [Q, Qnormal_apply hg]
    exact continuous_const.sub (((continuous_apply i).comp hangle).mul ((continuous_apply j).comp hangle))
  have hM : mean Q = M := by
    ext i j
    let P : (Fin 2 → V 2) →L[ℝ] ℝ := (ContinuousLinearMap.proj j : V 2 →L[ℝ] ℝ).comp (ContinuousLinearMap.proj i)
    exact (mean_linear P hQ).symm
  have hMz : M *ᵥ z = C (mean W) := by
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det _).mp
      (mean_Qnormal_isUnit_all_switches hg t)), Matrix.one_mulVec]
  have hWproj (θ : ℝ) : L (C (W θ)) = W θ := by
    change L (C ((q θ / radius g t^2) • (radius g t • L (normalAngle g t θ)))) = _
    simp only [map_smul]
    rw [show C (L (normalAngle g t θ)) = normalAngle g t θ from coord_lift hg.2.2.2.1 ..]
    rfl
  change mean (W - fun θ => L (matVecCLM z (Q θ))) = 0
  rw [mean_sub (g := fun θ => L (matVecCLM z (Q θ))) hW (L.continuous.comp ((matVecCLM z).continuous.comp hQ)),
    mean_linear L (f := fun θ => matVecCLM z (Q θ)) ((matVecCLM z).continuous.comp hQ),
    mean_linear (matVecCLM z) hQ, hM]
  change mean W - L (M *ᵥ z) = 0
  rw [hMz, ← mean_linear C hW, ← mean_linear L (f := fun θ => C (W θ)) (C.continuous.comp hW)]
  exact sub_eq_zero.mpr (congrArg mean (funext hWproj).symm)

theorem mean_velocity_of_switch {g : Geometry} (h : Admissible g.seed g.speed g.c g.E) (t : ℝ)
    (_ht : switching g.seed g.cell t ∈ Set.Icc (0:ℝ) 1) : mean (velocity g t) = projectedV g t :=
  mean_velocity_all_switches h t

theorem mean_Qnormal_pos_of_switch {g : Geometry} (h : Admissible g.seed g.speed g.c g.E) (t : ℝ)
    (_ht : switching g.seed g.cell t ∈ Set.Icc (0:ℝ) 1) (v : V 2) (hv : v ≠ 0) :
    0 < dot v ((fun i j => mean (fun u => Qnormal g t u i j) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) :=
  mean_Qnormal_pos_all_switches h t v hv

theorem mean_Qnormal_isUnit_of_switch {g : Geometry} (h : Admissible g.seed g.speed g.c g.E) (t : ℝ)
    (_ht : switching g.seed g.cell t ∈ Set.Icc (0:ℝ) 1) :
    IsUnit (M := Matrix (Fin 2) (Fin 2) ℝ) (fun i j => mean (fun u => Qnormal g t u i j)) :=
  mean_Qnormal_isUnit_all_switches h t

/-- The mean of the velocity on a cell agrees with the projected translation. -/
theorem mean_velocity {g : Geometry} (h : Admissible g.seed g.speed g.c g.E) (t : ℝ)
    (ht : belongs g.cell t) : mean (velocity g t) = projectedV g t :=
  mean_velocity_of_switch h t (switching_mem g.seed ht)

/-- On an active slice the averaged projector has positive quadratic form. -/
theorem mean_Qnormal_pos {g : Geometry} (h : Admissible g.seed g.speed g.c g.E) (t : ℝ)
    (ht : belongs g.cell t) (v : V 2) (hv : v ≠ 0) :
    0 < dot v ((fun i j => mean (fun u => Qnormal g t u i j) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) :=
  mean_Qnormal_pos_of_switch h t (switching_mem g.seed ht) v hv

/-- The averaged projector inverted in the profile recursion is invertible on every active slice. -/
theorem mean_Qnormal_isUnit {g : Geometry} (h : Admissible g.seed g.speed g.c g.E) (t : ℝ)
    (ht : belongs g.cell t) :
    IsUnit (M := Matrix (Fin 2) (Fin 2) ℝ) (fun i j => mean (fun u => Qnormal g t u i j)) :=
  mean_Qnormal_isUnit_of_switch h t (switching_mem g.seed ht)

/-- The correction in (3.13) is normal to Y and C and has the specified pairing with X,
for every choice of the vector subtracted through the orthogonal projector. -/
theorem normal_correction_pairings {g : Geometry} (hg : Admissible g.seed g.speed g.c g.E)
    (t u z : ℝ) (w : V 2) :
    let B := (z / (radius g t)^2) • velocity g t u - liftVec g.E t (Qnormal g t u *ᵥ w)
    dot (seedY g.seed g.c t) B = 0 ∧ dot (deriv (seedY g.seed g.c) t) B = 0 ∧ dot (fullX g t u) B = z := by
  let A := normalAngle g t u
  let R := radius g t
  let W := Qnormal g t u *ᵥ w
  have hunit := normalAngle_one g t u
  have hQR : dot A W = 0 := by
    simp only [A,W,dot, Matrix.mulVec,dotProduct,Fin.sum_univ_two,Qnormal_apply hg] at *
    simp only [ite_true, Fin.isValue, zero_ne_one, one_ne_zero, ite_false] at *
    linear_combination -(normalAngle g t u 0 * w 0 + normalAngle g t u 1 * w 1) * hunit
  have hnormal (v : V 4) (h : ∀ j, dot (g.E t j) v = 0) (a : V 2) :
      dot (liftVec g.E t a) v = 0 := by
    simp only [liftVec, pair_add, pair_smul,h,mul_zero,add_zero]
  have hn (v : V 4) (h : ∀ j, dot (g.E t j) v = 0) :
      dot v ((z/R^2) • velocity g t u - liftVec g.E t W) = 0 := by
    rw [pair_comm, pair_sub, pair_smul, velocity, pair_smul, hnormal v h, hnormal v h]
    ring
  refine ⟨hn _ (fun j => (hg.2.2.2.1.2 t j 0).2.1),
    hn _ (fun j => (hg.2.2.2.1.2 t j 0).2.2.1), ?_⟩
  have hXV : dot (fullX g t u) (velocity g t u) = R^2 := by
    rw [fullX,pair_add,velocity_sq hg]
    simp only [R,velocity,pair_smul_right,split_normal hg.2.2.2.1, mul_zero, zero_add]
  have hXW : dot (fullX g t u) (liftVec g.E t W) = 0 := by
    rw [fullX, pair_add, split_normal hg.2.2.2.1, zero_add]
    change dot (R • liftVec g.E t A) (liftVec g.E t W) = 0
    rw [pair_smul, lift_dot_lift hg.2.2.2.1, hQR, mul_zero]
  change dot (fullX g t u) ((z/R^2) • velocity g t u - liftVec g.E t W) = z
  rw [pair_comm, pair_sub, pair_comm _ (fullX g t u), pair_smul_right, hXV,
    pair_comm (liftVec g.E t W), hXW, sub_zero, div_mul_cancel₀ _ (pow_ne_zero 2 (radius_pos hg t).ne')]

/-- The first primitive is taken inside the plane perpendicular to Y and its derivative. -/
theorem first_forcing_orthogonal {g : Geometry} (hg : Admissible g.seed g.speed g.c g.E) (t u : ℝ) :
    dot (seedY g.seed g.c t) (velocity g t u - projectedV g t) = 0 ∧
    dot (deriv (seedY g.seed g.c) t) (velocity g t u - projectedV g t) = 0 := by
  have hn (v : V 4) (h : ∀ j, dot (g.E t j) v = 0) :
      dot v (velocity g t u - projectedV g t) = 0 := by
    rw [pair_comm, pair_sub]
    simp only [velocity,projectedV,liftVec,pair_add,pair_smul,h,mul_zero,add_zero,sub_zero]
  exact ⟨hn _ (fun j => (hg.2.2.2.1.2 t j 0).2.1), hn _ (fun j => (hg.2.2.2.1.2 t j 0).2.2.1)⟩

end HyperbolicPlane.Profiles
