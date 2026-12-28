import HyperbolicPlane.TwistPhase
import HyperbolicPlane.FrameGrowth
import HyperbolicPlane.VelocityGrowth

/-! Selection of the common twist and translation parameters of §§3.1 and 5. -/
noncomputable section
open Real
open scoped ContDiff Matrix
namespace HyperbolicPlane.Profiles

theorem admissible_small_translation (s : Seed) (frames : FrameChoice s) {c speed : ℝ}
    (hc : 0 < c) (hc' : c ≤ 1/8) (hspeed : 0 < speed) : Admissible s speed c (frames.frameAt c) := by
  have hhalf : c < 1/2 := by linarith
  have hf := frames.parallel c hc hhalf
  refine ⟨hspeed,hc,hhalf,hf,fun t => ?_⟩
  let g : Geometry := ⟨s,speed,c,frames.frameAt c,.center⟩
  have hp := projected_split_pythagoras (g := g) hf t
  have hn (v : V 4) : 0 ≤ dot v v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hcos : 1 ≤ cosh t ^ 2 := one_le_pow₀ (one_le_cosh t)
  change _ = c^2 at hp
  have hs : c^2 ≤ (1/8:ℝ)^2 := pow_le_pow_left₀ hc.le hc' 2
  have hr : 0 < cosh t^2 - dot (splitD g t) (splitD g t) := by linarith [hn (projectedV g t)]
  change 0 < radius g t ∧ dot (bias g t) (bias g t) ≤ _
  have hrp : 0 < radius g t := sqrt_pos.mpr hr
  refine ⟨hrp,?_⟩
  rw [bias_sq hf,inv_pow,← div_eq_inv_mul,div_le_iff₀ (sq_pos_of_pos hrp)]
  have he : radius g t ^ 2 = _ := sq_sqrt hr.le
  rw [he]
  linarith [hn (splitD g t)]

def quarterTurn (v : V 2) : V 2 := ![-v 1,v 0]

theorem quarterTurn_norm_le (v : V 2) : ‖quarterTurn v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
  intro i
  fin_cases i
  · simpa [quarterTurn] using norm_le_pi_norm v 1
  · exact norm_le_pi_norm v 0

theorem rotate_norm_le (a : ℝ) (v : V 2) : ‖rotate a v‖ ≤ 2*‖v‖ := by
  have h (b x : ℝ) (hb : |b| ≤ 1) (hx : ‖x‖ ≤ ‖v‖) : ‖b*x‖ ≤ ‖v‖ := by
    rw [norm_mul]; simpa using mul_le_mul hb hx (norm_nonneg x) zero_le_one
  have hc := abs_cos_le_one a
  have hs := abs_sin_le_one a
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  fin_cases i
  · exact (norm_sub_le ..).trans (by linarith [h _ _ hc (norm_le_pi_norm v 0),h _ _ hs (norm_le_pi_norm v 1)])
  · exact (norm_add_le ..).trans (by linarith [h _ _ hs (norm_le_pi_norm v 0),h _ _ hc (norm_le_pi_norm v 1)])

theorem rotate_path_hasDerivAt {b : ℝ → V 2} {b' : V 2} {t : ℝ} (speed : ℝ) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun u => rotate (speed*u) (b u))
      (speed • quarterTurn (rotate (speed*t) (b t)) + rotate (speed*t) b') t := by
  have hw : HasDerivAt (fun u : ℝ => speed*u) speed t := by simpa using (hasDerivAt_id t).const_mul speed
  have h₀ := hasDerivAt_pi.mp hb 0
  have h₁ := hasDerivAt_pi.mp hb 1
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert ((hw.cos.mul h₀).sub (hw.sin.mul h₁)) using 1 <;> simp [quarterTurn,rotate] <;> ring
  · convert ((hw.sin.mul h₀).add (hw.cos.mul h₁)) using 1 <;> simp [quarterTurn,rotate] <;> ring

/-- Unrotated, normalized bias. It is independent of the angular velocity and the cell. -/
def baseBias (g : Geometry) (t : ℝ) : V 2 :=
  (radius g t)⁻¹ • coordinates g.E t (projectedV g t)

theorem bias_eq_rotate (g : Geometry) (t : ℝ) :
    bias g t = rotate (-g.speed*t) (baseBias g t) := by
  ext i
  fin_cases i <;> simp [bias,baseBias,rotate] <;> ring

theorem baseBias_norm_le {g : Geometry} (hg : Admissible g.seed g.speed g.c g.E) (t : ℝ) :
    ‖baseBias g t‖ ≤ 2*g.c := by
  have h := bias_sq (g := g) hg.2.2.2.1 t
  rw [bias_eq_rotate,rotate_dot] at h
  have hp := projected_split_pythagoras (g := g) hg.2.2.2.1 t
  have hn (v : V 4) : 0 ≤ dot v v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hcos : 1 ≤ cosh t^2 := one_le_pow₀ (one_le_cosh t)
  have hr : 0 < radius g t := (hg.2.2.2.2 t).1
  have hr' : radius g t ^ 2 = cosh t^2-dot (splitD g t) (splitD g t) := sq_sqrt (sqrt_pos.mp hr).le
  have hh : g.c^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ hg.2.1.le hg.2.2.1.le 2
  have hR : (1/2:ℝ)^2 ≤ radius g t ^ 2 := by linarith [hn (projectedV g t)]
  have hinv : (radius g t)⁻¹^2 ≤ 4 := by rw [inv_pow,inv_le_iff_one_le_mul₀ (sq_pos_of_pos hr)]; linarith
  have H : dot (baseBias g t) (baseBias g t) ≤ 4*g.c^2 := h.trans_le
    (mul_le_mul hinv (by linarith [hn (splitD g t)]) (hn _) (by norm_num))
  rw [pi_norm_le_iff_of_nonneg (by linarith [hg.2.1])]
  intro i
  have hle := Finset.single_le_sum (f := fun j => baseBias g t j * baseBias g t j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  change _ ≤ dot (baseBias g t) (baseBias g t) at hle
  rw [Real.norm_eq_abs,← sq_le_sq₀ (abs_nonneg _) (by linarith [hg.2.1]),sq_abs]
  nlinarith

private theorem growth_time_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Cell → ℝ → E} (hv : ProfileGrowth 0 (fun cell p => v cell p.1)) :
    (∀ cell, ContDiff ℝ ∞ (v cell)) ∧ ∃ C > (0:ℝ), ∀ cell t, belongs cell t → ‖deriv (v cell) t‖ ≤ C := by
  have h (cell) : ContDiff ℝ ∞ (v cell) := (hv.smooth cell).comp
    (contDiff_id.prodMk contDiff_const : ContDiff ℝ ∞ (fun u : ℝ => (u,(0:ℝ))))
  refine ⟨h,?_⟩
  obtain ⟨C,hC,H⟩ := hv.mixed 1 0
  refine ⟨C,hC,fun cell t ht => ?_⟩
  have he := H cell (t,0) ht
  rw [mixedD_timeLift (h cell) 1 0] at he
  simpa using he

theorem baseBias_growth (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) :
    ProfileGrowth 0 (fun _ (p : Plane) => baseBias g p.1) := by
  have hf := parallel_frame_growth g.seed hg.2.1 hg.2.2.2.1
  have hp := (ProfileGrowth.coord hf (ProfileGrowth.const (g.c • e₁))).lift hf
  exact ((radius_weights g hg hf).2.smul (hp.coord hf)).mono (by decide)

/-- The degree-zero phase of the actual rotated velocity in its parallel frame. -/
def totalPhase (g : Geometry) (t θ : ℝ) : ℝ :=
  g.speed*t + profilePhase g.seed.amplitude (switching g.seed g.cell t) (bias g t) θ

private theorem bias_rate {g : Geometry} (hg : Admissible g.seed g.speed g.c g.E)
    (t : ℝ) {B : ℝ} (hb : DifferentiableAt ℝ (baseBias g) t) (hB : ‖deriv (baseBias g) t‖ ≤ B) :
    DifferentiableAt ℝ (bias g) t ∧ ‖deriv (bias g) t‖ ≤ 4*g.c*g.speed+2*B := by
  have he : bias g = fun u => rotate (-g.speed*u) (baseBias g u) := funext (bias_eq_rotate g)
  rw [he]
  have hd := rotate_path_hasDerivAt (-g.speed) hb.hasDerivAt
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv]
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hg.1]
  have h := (quarterTurn_norm_le _).trans (rotate_norm_le (-g.speed*t) (baseBias g t))
  have h' := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (baseBias_norm_le hg t) (by norm_num))) hg.1.le
  linarith [rotate_norm_le (-g.speed*t) (deriv (baseBias g) t)]

private theorem totalPhase_rate {g : Geometry} (hg : Admissible g.seed g.speed g.c g.E)
    (t θ : ℝ) {K S B : ℝ} (hK : 0 ≤ K) (hS : 0 ≤ S) (hB : 0 ≤ B)
    (hp : ‖fderiv ℝ (fun q : ℝ × V 2 => profilePhase g.seed.amplitude q.1 q.2 θ)
      (switching g.seed g.cell t,bias g t)‖ ≤ K)
    (hs : DifferentiableAt ℝ (switching g.seed g.cell) t) (hs' : ‖deriv (switching g.seed g.cell) t‖ ≤ S)
    (hb : DifferentiableAt ℝ (baseBias g) t) (hb' : ‖deriv (baseBias g) t‖ ≤ B) :
    |deriv (fun u => totalPhase g u θ) t - g.speed| ≤ K*(S+2*B+4*g.c*g.speed) := by
  let p := fun u => (switching g.seed g.cell u,bias g u)
  let f := fun q : ℝ × V 2 => profilePhase g.seed.amplitude q.1 q.2 θ
  obtain ⟨hη,H⟩ := bias_rate hg t hb hb'
  have hd := hs.hasDerivAt.prodMk hη.hasDerivAt
  have hf : ContDiffAt ℝ ∞ f (p t) := by
    change ContDiffAt ℝ ∞ (phaseFn g.seed.amplitude ∘ (fun q : ℝ × V 2 => (q,θ))) (p t)
    exact (phase_param_smoothAt g.seed.amplitude_gt (p t,θ) (hg.2.2.2.2 t).2).comp (p t)
      (contDiffAt_id.prodMk contDiffAt_const)
  have hz := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hd
  have hw : HasDerivAt (fun u : ℝ => g.speed*u) g.speed t := by simpa using (hasDerivAt_id t).const_mul g.speed
  rw [show deriv (fun u => totalPhase g u θ) t = _ from (hw.add hz).deriv,add_sub_cancel_left]
  apply ((fderiv ℝ f (p t)).le_opNorm _).trans
  apply mul_le_mul hp _ (norm_nonneg _) hK
  rw [Prod.norm_def,max_le_iff]
  constructor <;> nlinarith only [hs',H,hS,hB,mul_nonneg hg.2.1.le hg.1.le]

/-- For one small translation in the given frame choice, the twist makes the time
derivative of the actual lifted angle arbitrarily large on every closed cell. -/
theorem twist_selection (s : Seed) (frames : FrameChoice s) :
    ∃ c > (0:ℝ), c ≤ 1/8 ∧ ∀ M : ℝ, ∃ speed : ℝ, Admissible s speed c (frames.frameAt c) ∧
      ∀ cell t, belongs cell t → ∀ θ, M ≤ deriv
        (fun u => totalPhase ⟨s,speed,c,frames.frameAt c,cell⟩ u θ) t := by
  obtain ⟨K,hK,HK⟩ := phase_parameter_bound s.amplitude_gt
  let c := min (1/8:ℝ) (1/(8*K))
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hc' : c ≤ 1/8 := min_le_left .. 
  have hcoef : 8*K*c ≤ 1 := (le_div_iff₀' (by positivity : 0 < 8*K)).mp (min_le_right ..)
  let g : Geometry := ⟨s,1,c,frames.frameAt c,.center⟩
  have hg : Admissible s 1 c (frames.frameAt c) := admissible_small_translation s frames hc hc' zero_lt_one
  obtain ⟨hb,B,hB,HB⟩ := growth_time_deriv (v := fun _ => baseBias g) (baseBias_growth g hg)
  obtain ⟨hs,S,hS,HS⟩ := growth_time_deriv (switching_growth s)
  refine ⟨c,hc,hc',fun M => ?_⟩
  let speed := 2*(|M|+K*(S+2*B)+1)
  have hw : 0 < speed := by dsimp [speed]; positivity
  have hg' := admissible_small_translation s frames hc hc' hw
  refine ⟨speed,hg',fun cell t ht θ => ?_⟩
  let G : Geometry := ⟨s,speed,c,frames.frameAt c,cell⟩
  have he := totalPhase_rate (g := G) hg' t θ hK.le hS.le hB.le
    (HK _ (switching_mem s ht) _ (hg'.2.2.2.2 t).2 θ)
    ((hs cell).differentiable (by simp) t) (HS cell t ht)
    ((hb cell).differentiable (by simp) t) (HB cell t ht)
  have hl := (abs_le.mp he).1
  change -(K*(S+2*B+4*c*speed)) ≤ deriv (fun u => totalPhase G u θ) t - speed at hl
  change M ≤ deriv (fun u => totalPhase G u θ) t
  have hcap := mul_le_mul_of_nonneg_right hcoef hw.le
  have hw' : speed = 2*(|M|+K*(S+2*B)+1) := rfl
  nlinarith only [hcap,hl,hw',le_abs_self M]

end HyperbolicPlane.Profiles
