import HyperbolicPlane.LeadingProfile
import HyperbolicPlane.Primitive

/-! Frequency doubling at the constant endpoint profiles of §3. -/
noncomputable section
open scoped Topology Matrix
namespace HyperbolicPlane.Profiles

/-- The unchanged seed, frame and speed with another angular cell. The center gives the
constant-zero extension on the whole time axis. -/
def inCell (g : Geometry) (cell : Cell) : Geometry := {g with cell := cell}

/-- The multiplier of a degree `i` coefficient on the inner side of a doubling join. -/
def collarFactor (i : ℕ) : ℝ := ((2:ℝ)⁻¹)^i

private def angleDouble : Plane ≃L[ℝ] Plane :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 2 (by norm_num)))

private theorem angleDouble_apply (t θ : ℝ) : angleDouble (t,θ) = (t,2*θ) := by
  simp [angleDouble, mul_comm]

/-- The doubling law on a time interval for a profile depending on both time and angle. -/
def ScalesOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (I : Set ℝ) (i : ℕ) (f g : Plane → X) : Prop :=
  ∀ t ∈ I, ∀ θ, f (t,θ) = collarFactor i • g (t,2*θ)

private theorem fderiv_scales {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {I : Set ℝ} (hI : IsOpen I) {i : ℕ} {f g : Plane → X} (h : ScalesOn I i f g)
    {t : ℝ} (ht : t ∈ I) (θ : ℝ) :
    fderiv ℝ f (t,θ) = collarFactor i • (fderiv ℝ g (t,2*θ)).comp (angleDouble : Plane →L[ℝ] Plane) := by
  have he : f =ᶠ[𝓝 (t,θ)] (collarFactor i • (g ∘ angleDouble)) := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hI.mem_nhds ht)] with p hp
    obtain ⟨t,θ⟩ := p
    simpa [Function.comp_def, angleDouble_apply] using h t hp θ
  rw [he.fderiv_eq, congrFun (fderiv_const_smul_of_field (𝕜 := ℝ) (f := g ∘ angleDouble) _) _,
    Pi.smul_apply, angleDouble.comp_right_fderiv, angleDouble_apply]

theorem ScalesOn.dt {I : Set ℝ} (hI : IsOpen I) {i : ℕ} {f g : Map4} (h : ScalesOn I i f g) :
    ScalesOn I i (dt f) (dt g) := by
  intro t ht θ
  simp [partialD, fderiv_scales hI h ht θ, angleDouble_apply]

theorem ScalesOn.dx {I : Set ℝ} (hI : IsOpen I) {i : ℕ} {f g : Map4} (h : ScalesOn I (i+1) f g) :
    ScalesOn I i (dx f) (dx g) := by
  intro t ht θ
  simp only [partialD, fderiv_scales hI h ht θ, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  norm_num
  have he : ((0,2) : Plane) = (2:ℝ) • ((0,1) : Plane) := by ext <;> norm_num
  rw [angleDouble_apply, mul_one, he, map_smul, smul_smul]
  simp [collarFactor, pow_succ]

/-- The degreed slow and oscillatory coefficients carry the same multiplier; angular
 differentiation of `U (i+1)` removes one factor of `1/2`. -/
structure CoefficientScaling (I : Set ℝ) (a b : Coefficients) : Prop where
  slow : ∀ i t, t ∈ I → a.m i t = collarFactor i • b.m i t
  osc : ∀ i, ScalesOn I i (a.U i) (b.U i)

theorem CoefficientScaling.y {I : Set ℝ} (hI : IsOpen I) {a b : Coefficients}
    (h : CoefficientScaling I a b) (i : ℕ) : ScalesOn I i (y a i) (y b i) := by
  intro t ht θ
  unfold Profiles.y
  rw [h.slow i t ht, (h.osc i).dt hI t ht θ, smul_add]

theorem CoefficientScaling.x {I : Set ℝ} (hI : IsOpen I) {a b : Coefficients}
    (h : CoefficientScaling I a b) (i : ℕ) : ScalesOn I i (x a i) (x b i) :=
  (h.osc (i+1)).dx hI

private theorem sums_scale {I : Set ℝ} {i : ℕ} {X Y U V : ℕ → Map4}
    (hx : ∀ h, ScalesOn I h (X h) (U h)) (hy : ∀ h, ScalesOn I h (Y h) (V h)) :
    ScalesOn I i (fun p => ∑ h ∈ Finset.Ico 1 i, dot (X h p) (Y (i-h) p))
      (fun p => ∑ h ∈ Finset.Ico 1 i, dot (U h p) (V (i-h) p)) := by
  intro t ht θ
  simp only [smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [hx h t ht θ, hy (i-h) t ht θ]
  have hk : collarFactor h * collarFactor (i-h) = collarFactor i := by
    have hi := (Finset.mem_Ico.mp hh).2
    simp only [collarFactor, ← pow_add, Nat.add_sub_of_le hi.le]
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← hk]
  ring

theorem CoefficientScaling.tt {I : Set ℝ} (hI : IsOpen I) {a b : Coefficients}
    (h : CoefficientScaling I a b) (i : ℕ) : ScalesOn I i (ttSum a i) (ttSum b i) :=
  sums_scale (h.y hI) (h.y hI)

theorem CoefficientScaling.tx {I : Set ℝ} (hI : IsOpen I) {a b : Coefficients}
    (h : CoefficientScaling I a b) (i : ℕ) : ScalesOn I i (txSum a i) (txSum b i) :=
  sums_scale (h.y hI) (h.x hI)

theorem CoefficientScaling.xx {I : Set ℝ} (hI : IsOpen I) {a b : Coefficients}
    (h : CoefficientScaling I a b) (i : ℕ) : ScalesOn I i (xxSum a i) (xxSum b i) :=
  sums_scale (h.x hI) (h.x hI)

private theorem angle_vel_continuous (g : Geometry) (t : ℝ) : Continuous (velocity g t) := by
  have hc : Continuous (reparametrized g.seed.amplitude (switching g.seed g.cell t) (bias g t)) :=
    (template_continuous ..).comp (continuous_iff_continuousAt.mpr fun u => (angleInverse_hasDerivAt _ _ _ u).continuousAt)
  have h (i : Fin 2) := (continuous_apply i).comp hc
  apply continuous_pi
  intro i
  simp [velocity, liftVec, rotate]
  fun_prop

private theorem angle_vel_periodic (g : Geometry) (t : ℝ) : Function.Periodic (velocity g t) (2*Real.pi) := by
  intro u
  simp only [velocity, reparametrized_periodic _ _ _ u]

/-- At an endpoint of the switch, the inner velocity is the outer constant-zero profile
traversed twice. The two share all geometric data. -/
theorem endpoint_velocity_double (g : Geometry) (h : Admissible g.seed g.speed g.c g.E)
    (t : ℝ) (hs : switching g.seed g.cell t = 1) (θ : ℝ) :
    velocity g t θ = velocity (inCell g .center) t (2*θ) := by
  unfold velocity
  rw [hs]
  have hb : dot (bias g t) (bias g t) ≤ (1/4:ℝ)^2 := (h.2.2.2.2 t).2
  exact congrArg (fun v => radius g t • liftVec g.E t (rotate (g.speed*t) v))
    (reparametrized_doubles g.seed.amplitude_gt hb θ)

theorem coeff_U_one (g : Geometry) (L : ℕ) : (coefficients g L).U 1 = (start g).U 1 := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simpa only [coefficients, Function.update_of_ne (by omega : 1 ≠ L+1+1)] using ih

/-- The first oscillation in every actual truncation acquires `1/2` on the inner positive
or negative collar where the switch is one. The outer zero endpoint is extended constantly. -/
theorem coefficients_U_one_double (g : Geometry) (h : Admissible g.seed g.speed g.c g.E)
    (L : ℕ) (t : ℝ) (ht : belongs g.cell t) (hs : switching g.seed g.cell t = 1) (θ : ℝ) :
    (coefficients g L).U 1 (t,θ) = collarFactor 1 • (coefficients (inCell g .center) L).U 1 (t,2*θ) := by
  let g₀ := inCell g .center
  let f := fun u => velocity g₀ t u - projectedV g t
  have hf : Continuous f := (angle_vel_continuous g₀ t).sub continuous_const
  have hp : Function.Periodic f (2*Real.pi) := fun u => by simp [f, angle_vel_periodic g₀ t u]
  have he := endpoint_velocity_double g h t hs
  have hM : mean (velocity g₀ t) = projectedV g t := by
    rw [← mean_double (angle_vel_continuous g₀ t) (angle_vel_periodic g₀ t)]
    exact (congrArg mean (funext he).symm).trans (mean_velocity h t ht)
  have hz : mean f = 0 := by
    change mean (velocity g₀ t - fun _ => projectedV g t) = 0
    rw [mean_sub (angle_vel_continuous g₀ t) continuous_const, mean_const, hM, sub_self]
  rw [coeff_U_one, coeff_U_one]
  simp only [start, collarFactor, pow_one]
  change primitive (fun u => velocity g t u - projectedV g t) θ = (2:ℝ)⁻¹ • primitive f (2*θ)
  simp_rw [he]
  exact primitive_double hf hp hz θ

/-- The unchanged angular coordinate and the degree-one oscillation give the actual starting
coefficient family, including all zero slow coefficients. -/
theorem start_doubles (g : Geometry) (h : Admissible g.seed g.speed g.c g.E)
    (I : Set ℝ) (hi : ∀ t ∈ I, belongs g.cell t ∧ switching g.seed g.cell t = 1) :
    CoefficientScaling I (start g) (start (inCell g .center)) := by
  constructor
  · intro i t ht; simp [start]
  · intro i t ht θ
    by_cases he : i = 1
    · subst i
      exact coefficients_U_one_double g h 0 t (hi t ht).1 (hi t ht).2 θ
    · simp [start, he]

private theorem mean_factor {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (r : ℝ) (f : ℝ → X) : mean (fun u => r • f u) = r • mean f := by
  unfold mean
  rw [intervalIntegral.integral_smul]
  exact smul_comm _ _ _

private theorem dual_factor (u v : V 4) (r a b : ℝ) :
    dualCombination u v (r*a) (r*b) = r • dualCombination u v a b := by
  have he : ![r*a,r*b] = r • ![a,b] := by ext i; fin_cases i <;> rfl
  simp only [dualCombination, he, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul]

private theorem dot_factor (u v : V 4) (r : ℝ) : dot u (r • v) = r * dot u v := by
  simp [dot, Finset.mul_sum, mul_left_comm]

/-- A structural lemma for the two means that determine each slow coefficient. -/
theorem ScalesOn.mean_at {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {I : Set ℝ} {i : ℕ} {f g : Plane → X} (h : ScalesOn I i f g) {t : ℝ} (ht : t ∈ I)
    (hc : Continuous (fun u : ℝ => g (t,u))) (hp : Function.Periodic (fun u : ℝ => g (t,u)) (2*Real.pi)) :
    mean (fun u => f (t,u)) = collarFactor i • mean (fun u => g (t,u)) := by
  rw [funext (h t ht), mean_factor, mean_double hc hp]

/-- Applying the normalized angular primitive advances the collar degree by one. -/
theorem ScalesOn.primitive_at {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {I : Set ℝ} {i : ℕ} {f g : Plane → X} (h : ScalesOn I i f g) {t : ℝ} (ht : t ∈ I)
    (hc : Continuous (fun u : ℝ => g (t,u))) (hp : Function.Periodic (fun u : ℝ => g (t,u)) (2*Real.pi))
    (hz : mean (fun u => g (t,u)) = 0) (θ : ℝ) :
    primitive (fun u => f (t,u)) θ = collarFactor (i+1) • primitive (fun u => g (t,u)) (2*θ) := by
  have hprim (r : ℝ) (k : ℝ → X) : primitive (fun u => r • k u) θ = r • primitive k θ := by
    simp only [primitive, intervalIntegral.integral_smul, mean_factor, smul_sub]
  rw [funext (h t ht), hprim, primitive_double hc hp hz, smul_smul]
  rfl

/-- The actual slow update is homogeneous of degree `i` under collar scaling. Its two outer
angular integrands need only be continuous and periodic. -/
theorem CoefficientScaling.nextSlow {g : Geometry} (hadm : Admissible g.seed g.speed g.c g.E)
    {I : Set ℝ} (hI : IsOpen I) {a b : Coefficients} (h : CoefficientScaling I a b)
    (i : ℕ) {t : ℝ} (ht : t ∈ I) (hs : switching g.seed g.cell t = 1)
    (hc : Continuous (fun u : ℝ => ttSum b i (t,u)))
    (hp : Function.Periodic (fun u : ℝ => ttSum b i (t,u)) (2*Real.pi))
    (hc' : Continuous (fun u : ℝ => dot (fullX (inCell g .center) t u) (dt (b.U i) (t,u)) + txSum b i (t,u)))
    (hp' : Function.Periodic (fun u : ℝ => dot (fullX (inCell g .center) t u) (dt (b.U i) (t,u)) + txSum b i (t,u)) (2*Real.pi)) :
    Profiles.nextSlow g a i t = collarFactor i • Profiles.nextSlow (inCell g .center) b i t := by
  let G := inCell g .center
  have hx (u : ℝ) : fullX g t u = fullX G t (2*u) := by
    unfold fullX
    rw [endpoint_velocity_double g hadm t hs]
    rfl
  have he (u : ℝ) : dot (fullX g t u) (dt (a.U i) (t,u)) + txSum a i (t,u) =
      collarFactor i • (dot (fullX G t (2*u)) (dt (b.U i) (t,2*u)) + txSum b i (t,2*u)) := by
    rw [hx, (h.osc i).dt hI t ht u, (h.tx hI i) t ht u, dot_factor, smul_add]; rfl
  have hmean := (h.tt hI i).mean_at ht hc hp
  unfold Profiles.nextSlow
  rw [hmean, funext he, mean_factor, mean_double hc' hp']
  simp only [smul_eq_mul]
  convert dual_factor (seedY g.seed g.c t) (g.c • e₁) (collarFactor i) _ _ using 2 <;> ring

/-- At a physical phase, the collar multiplier cancels the doubling of the frequency in
both the position coefficient and the slow derivative coefficient. -/
theorem CoefficientScaling.physical {I : Set ℝ} {a b : Coefficients} (h : CoefficientScaling I a b)
    (i : ℕ) (t : ℝ) (ht : t ∈ I) (k x : ℝ) :
    k⁻¹ ^ i • a.U i (t,k*x) = (2*k)⁻¹^i • b.U i (t,(2*k)*x) ∧
    k⁻¹ ^ i • a.m i t = (2*k)⁻¹^i • b.m i t := by
  rw [h.osc i t ht, h.slow i t ht, smul_smul, smul_smul, ← mul_assoc]
  have he : k⁻¹^i * collarFactor i = (2*k)⁻¹^i := by simp [collarFactor, mul_pow]
  rw [he]; exact ⟨rfl,rfl⟩

/-- The outer endpoint equals its constant-zero extension whenever its own switch vanishes. -/
theorem coefficients_U_one_zero (g : Geometry) (L : ℕ) (t θ : ℝ) (hs : switching g.seed g.cell t = 0) :
    (coefficients g L).U 1 (t,θ) = (coefficients (inCell g .center) L).U 1 (t,θ) := by
  rw [coeff_U_one, coeff_U_one]
  simp only [start]
  congr 2
  funext u
  unfold velocity
  rw [hs]
  rfl

/-- Physical first-position terms from two raw cells agree at a shared doubling boundary.
Only the active sides of the two collar functions are used. -/
theorem U_one_physical_join (g : Geometry) (outer : Cell) (h : Admissible g.seed g.speed g.c g.E)
    (L : ℕ) (t k x : ℝ) (ht : belongs g.cell t) (hs : switching g.seed g.cell t = 1)
    (hs' : switching g.seed outer t = 0) :
    k⁻¹ • (coefficients g L).U 1 (t,k*x) =
      (2*k)⁻¹ • (coefficients (inCell g outer) L).U 1 (t,(2*k)*x) := by
  rw [coefficients_U_one_double g h L t ht hs, coefficients_U_one_zero (inCell g outer) L t _ hs',
    smul_smul, ← mul_assoc]
  simp [collarFactor, inCell]

/-! The following names expose the intermediate fields of `nextOscillation`. The step's
hypotheses refer only to angular continuity, periodicity and the two zero-mean constraints. -/
namespace CollarRecursion

abbrev h (g : Geometry) (a : Coefficients) (i : ℕ) (p : Plane) :=
  -dot (fullX g p.1 p.2) (y a i p) - txSum a i p
abbrev k₀ (a : Coefficients) (i : ℕ) (p : Plane) :=
  -(ttSum a (i+1) p - mean (fun u => ttSum a (i+1) (p.1,u))) / 2
abbrev T (g : Geometry) (a : Coefficients) (i : ℕ) (p : Plane) :=
  dualCombination (seedY g.seed g.c p.1) (deriv (seedY g.seed g.c) p.1)
    (primitive (fun u => h g a i (p.1,u)) p.2)
    (deriv (fun t => primitive (fun u => h g a i (t,u)) p.2) p.1 - k₀ a i p)
abbrev q (g : Geometry) (a : Coefficients) (i : ℕ) (p : Plane) :=
  -(xxSum a i p)/2 - dot (fullX g p.1 p.2) (dx (T g a i) p)
abbrev scaled (g : Geometry) (a : Coefficients) (i : ℕ) (p : Plane) :=
  (q g a i p / (radius g p.1)^2) • velocity g p.1 p.2
abbrev J (g : Geometry) (a : Coefficients) (i : ℕ) (p : Plane) :=
  scaled g a i p - liftVec g.E p.1 (Qnormal g p.1 p.2 *ᵥ
    (fun i j => mean (fun u => Qnormal g p.1 u i j) : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *ᵥ
    coordinates g.E p.1 (mean (fun u => scaled g a i (p.1,u))))

/-- The usual smooth periodic angular integrands used by the step. -/
structure CircleData {X : Type*} [TopologicalSpace X] (f : ℝ → X) : Prop where
  continuous : Continuous f
  periodic : Function.Periodic f (2*Real.pi)

structure OscillationData (I : Set ℝ) (g : Geometry) (b : Coefficients) (i : ℕ) : Prop where
  tt : ∀ t ∈ I, CircleData (fun u => ttSum b (i+1) (t,u))
  mixed : ∀ t ∈ I, CircleData (fun u => h g b i (t,u))
  mixedMean : ∀ t ∈ I, mean (fun u => h g b i (t,u)) = 0
  projected : ∀ t ∈ I, CircleData (fun u => scaled g b i (t,u))
  matrix : ∀ t ∈ I, ∀ k l, CircleData (fun u => Qnormal g t u k l)
  normal : ∀ t ∈ I, CircleData (fun u => J g b i (t,u))
  normalMean : ∀ t ∈ I, mean (fun u => J g b i (t,u)) = 0

private theorem primitive_time_scales {I : Set ℝ} (hi : IsOpen I) {i : ℕ} {f g : Plane → ℝ}
    (hf : ScalesOn I i f g) (d : ∀ t ∈ I, CircleData (fun u => g (t,u)))
    (d0 : ∀ t ∈ I, mean (fun u => g (t,u)) = 0) {t : ℝ} (ht : t ∈ I) (θ : ℝ) :
    deriv (fun t => primitive (fun u => f (t,u)) θ) t =
      collarFactor (i+1) * deriv (fun t => primitive (fun u => g (t,u)) (2*θ)) t := by
  have he : (fun t => primitive (fun u => f (t,u)) θ) =ᶠ[𝓝 t]
      (collarFactor (i+1) • fun t => primitive (fun u => g (t,u)) (2*θ)) := by
    filter_upwards [hi.mem_nhds ht] with s hs
    exact hf.primitive_at hs (d s hs).continuous (d s hs).periodic (d0 s hs) θ
  rw [he.deriv_eq]
  exact deriv_const_mul_field _

private theorem lift_factor (E : Frame) (t r : ℝ) (v : V 2) : liftVec E t (r • v) = r • liftVec E t v := by
  simp [liftVec, smul_add, smul_smul]

private theorem coordinates_factor (E : Frame) (t r : ℝ) (v : V 4) :
    coordinates E t (r • v) = r • coordinates E t v := by funext i; exact dot_factor ..

/-- Equations (3.10)–(3.13) advance the oscillation degree from `i` to `i+1`. -/
theorem oscillation_step {g : Geometry} (hadm : Admissible g.seed g.speed g.c g.E)
    {I : Set ℝ} (hi : IsOpen I) {a b : Coefficients} (hs : CoefficientScaling I a b)
    (hc : ∀ t ∈ I, switching g.seed g.cell t = 1) (i : ℕ)
    (d : OscillationData I (inCell g .center) b i) :
    ScalesOn I (i+1) (nextOscillation g a i) (nextOscillation (inCell g .center) b i) := by
  let G := inCell g .center
  have hv (t : ℝ) (ht : t ∈ I) (u : ℝ) : velocity g t u = velocity G t (2*u) :=
    endpoint_velocity_double g hadm t (hc t ht) u
  have hX (t : ℝ) (ht : t ∈ I) (u : ℝ) : fullX g t u = fullX G t (2*u) := by
    unfold fullX; rw [hv t ht]; rfl
  have hh : ScalesOn I i (h g a i) (h G b i) := by
    intro t ht u
    change -dot (fullX g t u) (y a i (t,u)) - txSum a i (t,u) = _
    rw [hX t ht, hs.y hi i t ht, hs.tx hi i t ht, dot_factor]
    change _ = collarFactor i * (-dot _ _ - _)
    simp only [smul_eq_mul]; ring
  have hk : ScalesOn I (i+1) (k₀ a i) (k₀ b i) := by
    intro t ht u
    dsimp only [k₀]
    rw [(hs.tt hi (i+1)).mean_at ht (d.tt t ht).continuous (d.tt t ht).periodic, hs.tt hi (i+1) t ht]
    simp only [smul_eq_mul]; ring
  have hT : ScalesOn I (i+1) (T g a i) (T G b i) := by
    intro t ht u
    dsimp only [T]
    rw [hh.primitive_at ht (d.mixed t ht).continuous (d.mixed t ht).periodic (d.mixedMean t ht),
      primitive_time_scales hi hh d.mixed d.mixedMean ht, hk t ht u]
    simp only [smul_eq_mul, ← mul_sub]
    exact dual_factor ..
  have hq : ScalesOn I i (q g a i) (q G b i) := by
    intro t ht u
    dsimp only [q]
    rw [hs.xx hi i t ht, hX t ht, hT.dx hi t ht, dot_factor]
    simp only [smul_eq_mul]; ring
  have hsc : ScalesOn I i (scaled g a i) (scaled G b i) := by
    intro t ht u
    dsimp only [scaled]
    rw [hq t ht, hv t ht, smul_smul]
    congr 1
    change collarFactor i * _ / (radius g t)^2 = collarFactor i * (_ / (radius g t)^2)
    ring
  have hQ (t : ℝ) (ht : t ∈ I) (u : ℝ) : Qnormal g t u = Qnormal G t (2*u) := by
    unfold Qnormal; rw [hv t ht]; rfl
  have hQm (t : ℝ) (ht : t ∈ I) : (fun k l => mean fun u => Qnormal g t u k l) =
      (fun k l => mean fun u => Qnormal G t u k l) := by
    funext k l
    simp_rw [hQ t ht]
    exact mean_double (d.matrix t ht k l).continuous (d.matrix t ht k l).periodic
  have hJ : ScalesOn I i (J g a i) (J G b i) := by
    intro t ht u
    dsimp only [J]
    rw [hsc t ht u, (hsc.mean_at ht (d.projected t ht).continuous (d.projected t ht).periodic),
      hQm t ht, hQ t ht, coordinates_factor, Matrix.mulVec_smul, Matrix.mulVec_smul, lift_factor, smul_sub]
    rfl
  intro t ht u
  change T g a i (t,u) + primitive (fun x => J g a i (t,x)) u =
    collarFactor (i+1) • (T G b i (t,2*u) + primitive (fun x => J G b i (t,x)) (2*u))
  rw [hT t ht u, hJ.primitive_at ht (d.normal t ht).continuous (d.normal t ht).periodic (d.normalMean t ht), smul_add]

/-- The intermediate state between the slow update and the new oscillation. -/
abbrev withSlow (g : Geometry) (a : Coefficients) (i : ℕ) : Coefficients :=
  {a with m := Function.update a.m i (nextSlow g a i)}

/-- Regularity and zero means required from the outer endpoint at a single actual recursion step. -/
structure LevelData (I : Set ℝ) (G : Geometry) (n : ℕ) : Prop where
  slowTT : ∀ t ∈ I, CircleData (fun u => ttSum (coefficients G n) (n+1) (t,u))
  slowTX : ∀ t ∈ I, CircleData (fun u => dot (fullX G t u) (dt ((coefficients G n).U (n+1)) (t,u)) +
    txSum (coefficients G n) (n+1) (t,u))
  oscillation : OscillationData I G (withSlow G (coefficients G n) (n+1)) (n+1)

/-- The actual recursion has the manuscript's collar degrees up to any truncation for which
its angular integrands are continuous and periodic and its two primitive inputs have zero mean. -/
theorem coefficients_double (g : Geometry) (hadm : Admissible g.seed g.speed g.c g.E)
    (I : Set ℝ) (hi : IsOpen I) (hc : ∀ t ∈ I, belongs g.cell t ∧ switching g.seed g.cell t = 1)
    (L : ℕ) (reg : ∀ n < L, LevelData I (inCell g .center) n) :
    CoefficientScaling I (coefficients g L) (coefficients (inCell g .center) L) := by
  let G := inCell g .center
  induction L with
  | zero => exact start_doubles g hadm I hc
  | succ n ih =>
    let a := coefficients g n
    let b := coefficients G n
    let i := n+1
    have hab : CoefficientScaling I a b := ih (fun k hk => reg k (by omega))
    have d := reg n (by omega)
    have hslow : CoefficientScaling I (withSlow g a i) (withSlow G b i) := by
      constructor
      · intro k t ht
        by_cases he : k=i
        · subst k
          simp only [Function.update_self]
          exact hab.nextSlow hadm hi i ht (hc t ht).2 (d.slowTT t ht).continuous (d.slowTT t ht).periodic
            (d.slowTX t ht).continuous (d.slowTX t ht).periodic
        · simpa only [withSlow, Function.update_of_ne he] using hab.slow k t ht
      · exact hab.osc
    constructor
    · exact hslow.slow
    · intro k
      by_cases he : k=i+1
      · subst k
        simp only [coefficients, show n+1 = i from rfl, Function.update_self]
        exact oscillation_step hadm hi hslow (fun t ht => (hc t ht).2) i d.oscillation
      · change ScalesOn I k (Function.update (withSlow g a i).U (i+1) _ k) (Function.update (withSlow G b i).U (i+1) _ k)
        simpa only [Function.update_of_ne he] using hslow.osc k

end CollarRecursion
end HyperbolicPlane.Profiles
