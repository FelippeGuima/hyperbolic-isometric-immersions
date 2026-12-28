import HyperbolicSpace.Warp

noncomputable section
open Filter Set
open scoped ContDiff Real Topology Matrix
namespace HyperbolicSpace.Warp
open Annulus Ribbon Blocks

theorem epsilon_small (K ε : ℝ) (he : 0 < ε) :
    ∀ᶠ t in regime, (width t + 4) * (|t.2| * K) ≤ ε := by
  rw [regime, eventually_curry_iff]
  apply Eventually.of_forall
  intro T
  have h : Continuous (fun x : ℝ => (3*T+4) * (|x| * K)) := by fun_prop
  have hev : ∀ᶠ y in 𝓝 ((3*T+4)*(|(0:ℝ)| * K)), y ≤ ε := ge_mem_nhds (by simpa using he)
  exact ((h.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).eventually hev

theorem epsilon : SmallFamily regime (fun t _ => t.2) := by
  have h (e : ℝ) (he : 0 < e) : ∀ᶠ t in regime, |t.2| ≤ e := by
    rw [regime, eventually_curry_iff]
    exact .of_forall fun _ => (continuous_abs.continuousAt.tendsto
      (x := (0:ℝ)) |>.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds (by simpa))
  exact ⟨controlled_param (h 1 zero_lt_one), fun e he => (h e he).mono fun _ ht _ => ht⟩

theorem small_radial {f : Param → ℝ → ℝ} {K : ℝ}
    (hf : Controlled regime (fun t p => f t p.1))
    (hb : ∀ᶠ t in regime, ∀ u, |f t u| ≤ |t.2| * K) :
    SmallFamily regime (fun t p => radial (width t) (f t) p.1) := by
  have h (e : ℝ) (he : 0 < e) :
      ∀ᶠ t in regime, ∀ u, |radial (width t) (f t) u| ≤ e := by
    filter_upwards [eventually_width,hb,epsilon_small K e he] with t hw ht hk u
    exact (radial_abs_le hw.2.le ht u).trans hk
  exact ⟨controlled_radial hf (h 1 zero_lt_one),fun e he =>
    (h e he).mono fun _ ht p => ht p.1⟩

theorem small_exponent : SmallFamily regime (fun t p => exponent t p.1) :=
  small_radial (f := fun t _ => t.2) (K := 1) epsilon.controlled
    (.of_forall fun _ _ => by simp)

theorem controlled_w : Controlled regime (fun t p => w t p.1) := small_exponent.controlled.exp

theorem small_w : SmallFamily regime (fun t p => w t p.1 - 1) := by
  refine ⟨controlled_w.sub (controlled_const _ 1), fun e he => ?_⟩
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (Real.continuous_exp.continuousAt (x := 0)) e he
  filter_upwards [small_exponent.small (δ/2) (by positivity)] with t ht p
  have hr := h (x := exponent t p.1) (by rw [Real.dist_eq, sub_zero]; linarith [ht p])
  simpa [Real.dist_eq, w] using hr.le

theorem ratio_controls (B : ℝ) :
    Controlled regime (fun t p => (B + ratio (path t p.1))*t.2*w t p.1 ^ 2) := by
  have h := controlled_path
  simp only [ratio, sq, div_eq_mul_inv]
  exact (((controlled_const _ B).add
    ((h.cos.mul h.cos).add ((h.sin.mul h.sin).mul (controlled_const _ 9⁻¹)))).mul
      epsilon.controlled).mul (controlled_w.mul controlled_w)

theorem radicand_eq (B : ℝ) (t : Param) (u : ℝ) :
    radicand B t u = 1 - t.2*((B + ratio (path t u))*t.2*w t u ^ 2) := by
  unfold radicand
  ring

theorem radicand_pos (B : ℝ) : ∀ᶠ t in regime, ∀ u, 1/2 ≤ radicand B t u := by
  filter_upwards [(epsilon.mul (ratio_controls B)).small (1/2) (by norm_num)] with t ht u
  rw [radicand_eq]
  linarith [(abs_le.mp (ht (u,0))).2]

theorem controlled_speedChange (B : ℝ) :
    Controlled regime (fun t p => speedChange B t p.1) := by
  have h : Controlled regime (fun t p => radicand B t p.1) :=
    ((controlled_const _ 1).sub (epsilon.controlled.mul (ratio_controls B))).congr
      (.of_forall fun t => funext fun p => (radicand_eq B t p.1).symm)
  exact (h.sqrt (by norm_num : (0:ℝ) < 1/2)
    ((radicand_pos B).mono fun _ ht p => ht p.1)).sub (controlled_const _ 1)

theorem abs_sqrt_sub {x : ℝ} (hx : 0 ≤ x) : |Real.sqrt x - 1| ≤ |1-x| := by
  calc
    _ ≤ |Real.sqrt x - 1| * |Real.sqrt x + 1| :=
      le_mul_of_one_le_right (abs_nonneg _) ((le_add_of_nonneg_left
        (Real.sqrt_nonneg _)).trans (le_abs_self _))
    _ = _ := by rw [← abs_mul, mul_comm, ← sq_sub_sq, Real.sq_sqrt hx, one_pow, abs_sub_comm]

theorem small_displacement (B : ℝ) {f : ℝ → ℝ}
    (hf : Controlled regime (fun _ p => f p.1)) :
    SmallFamily regime (fun t p => displacement B f t p.1) := by
  obtain ⟨A,C,h⟩ := ((ratio_controls B).mul hf).at_scale
  apply small_radial (f := fun t u => speedChange B t u * f u) (K := C)
    ((controlled_speedChange B).mul hf)
  filter_upwards [h, radicand_pos B] with t ht hr u
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_right (abs_sqrt_sub (by linarith [hr u] :
    0 ≤ radicand B t u)) (abs_nonneg (f u))).trans
  rw [radicand_eq, sub_sub_cancel, abs_mul, mul_assoc, ← abs_mul]
  exact mul_le_mul_of_nonneg_left (ht.val (u,0)) (abs_nonneg _)

theorem small_adjust (B δ : ℝ) : SmallSurface regime (adjust B δ) := by
  have h (j : Fin 3) := (small_w.mul (controlled_gamma controlled_path j)).add
    ((small_displacement B (controlled_h₁ δ)).mul (controlled_binormal controlled_path j))
  intro i
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · exact small_displacement B (controlled_z₁ δ)

theorem controlled_initial (δ : ℝ) : ControlledSurface regime (initial δ) :=
  fun i => controlled_reference δ controlled_path i

theorem partial_radial {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (p : Plane) :
    diff false (fun q => f q.1) p = deriv f p.1 :=
  du_of_hasDerivAt (h.comp contDiff_fst) ((h.differentiable (by simp) p.1).hasDerivAt)

theorem transition_rate : ∃ K : ℝ, ∀ u, |deriv Real.smoothTransition u| ≤ K := by
  have h : Controlled (pure ()) (fun _ p => Real.smoothTransition p.1) := by
    simpa using controlled_transition (L := pure ()) (fun _ => 1) (fun _ => 0)
      (.of_forall fun _ => by norm_num)
  obtain ⟨A,C,hc⟩ := (h.diff false).at_scale
  obtain ⟨_,ht⟩ := hc.exists
  refine ⟨C,fun u => ?_⟩
  simpa only [partial_radial Real.smoothTransition.contDiff] using ht.val (u,0)

theorem path_deriv (t : Param) (u : ℝ) :
    deriv (path t) u = π/2 * (deriv Real.smoothTransition (t.1⁻¹*u + (-1)) * t.1⁻¹) := by
  have h := ((hasDerivAt_id' u).const_mul t.1⁻¹).add_const (-1)
  rw [mul_one] at h
  exact (((((Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp) _).hasDerivAt).comp
    u h).const_mul (π/2)).deriv

theorem small_rate : SmallFamily regime (fun t p => deriv (path t) p.1) := by
  refine ⟨(controlled_path.diff false).congr (.of_forall fun t =>
    funext fun p => partial_radial (path_smooth t) p), fun e he => ?_⟩
  obtain ⟨K,hK⟩ := transition_rate
  rw [regime, eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (π/2*K/e)] with T hT heT
  have ht : 0 < T := by linarith
  refine .of_forall fun x p => ?_
  rw [path_deriv, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < π/2)]
  change π/2 * (_ * |T⁻¹|) ≤ e
  rw [abs_of_pos (inv_pos.mpr ht), ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ ht]
  exact (mul_le_mul_of_nonneg_left (hK _) (by positivity : 0 ≤ π/2)).trans
    (by rw [mul_comm e]; exact (div_le_iff₀ he).mp heT)

theorem path_rates (c : ℝ) (hc : 0 < c) :
    ∀ᶠ t in regime, ∀ u, |deriv (path t) u| ≤ c ∧ |deriv (deriv (path t)) u| ≤ c := by
  filter_upwards [small_rate.small c hc, (small_rate.diff false).small c hc] with t ht kt u
  refine ⟨ht (u,0),?_⟩
  have hs : ContDiff ℝ ∞ (deriv (path t)) := (contDiff_infty_iff_deriv.mp (path_smooth t)).2
  simpa only [partial_radial hs] using kt (u,0)

theorem controlled_phase (δ : ℝ) (i : Bool) :
    Controlled regime (fun t => diff i (phase δ t)) := by
  have hs := controlled_angle_shift δ controlled_path
  apply ((controlled_const _ (dir i).2).add (hs.diff i)).congr
  filter_upwards [hs.smooth] with t ht
  change _ = diff i (Prod.snd + (fun p : Plane => h δ p.1 * pitch (path t p.1) p.2))
  rw [diff_add contDiff_snd ht]
  funext p
  simp only [Pi.add_apply,diff, fderiv_snd]
  rfl

def flat (δ : ℝ) (t : Param) : Tensor :=
  ![fun p => 1 + du (phase δ t) p ^ 2, fun p => du (phase δ t) p * da (phase δ t) p,
    fun p => da (phase δ t) p ^ 2]

theorem controlled_flat (δ : ℝ) (i : Fin 3) :
    Controlled regime (fun t => flat δ t i) := by
  have hu := controlled_phase δ false
  have ha := controlled_phase δ true
  unfold flat
  simp only [sq]
  fin_cases i
  · exact (controlled_const _ 1).add (hu.mul hu)
  · exact hu.mul ha
  · exact ha.mul ha

theorem controlled_initial_metric (δ : ℝ) (i : Fin 3) :
    Controlled regime (fun t => Annulus.metric (initial δ t) i) := by
  obtain ⟨A,C,hJ⟩ := (controlled_initial δ).bounds
  exact ⟨max A 1,36*C^2,le_trans zero_le_one (le_max_right _ _),by positivity,
    hJ.mono fun _ ht => metric_control (le_max_right _ _) (ht.raise (le_max_left _ _)) i⟩

theorem flat_error {δ : ℝ} (hδ : 0 < δ)
    (hD : ∀ l ∈ Icc (0 : ℝ) (π / 2), ∀ p, 1 / 2 ≤ jac δ l p) :
    (∃ M, ∀ᶠ t in regime, Guard M (initial δ t)) ∧
    SmallTensor regime (fun t => flat δ t - Annulus.metric (initial δ t)) := by
  obtain ⟨M,_,hm⟩ := slow_estimates hδ hD
  constructor
  · obtain ⟨c,hc,hr⟩ := hm 1 zero_lt_one
    exact ⟨M,(path_rates c hc).mono fun t ht => (hr _ (path_smooth t) (path_range t) ht).1⟩
  intro i
  refine ⟨(controlled_flat δ i).sub (controlled_initial_metric δ i),fun e he => ?_⟩
  obtain ⟨c,hc,hr⟩ := hm e he
  filter_upwards [path_rates c hc] with t ht p
  have h := (hr _ (path_smooth t) (path_range t) ht).2 p
  simp only [Pi.sub_apply]
  rw [abs_sub_comm]
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem warp_error (B δ : ℝ) :
    SmallTensor regime (fun t => target B δ t - flat δ t) := by
  have hu : Controlled regime (fun t => du (phase δ t)) := controlled_phase δ false
  have ha : Controlled regime (fun t => da (phase δ t)) := controlled_phase δ true
  have hw := small_w.mul (controlled_w.add (controlled_const _ 1))
  have hb := ((epsilon.mul epsilon.controlled).mul_left
    (controlled_const _ B)).mul (controlled_w.mul controlled_w)
  intro i
  fin_cases i
  · apply (hb.neg.add (hw.mul (hu.mul hu))).congr
    exact .of_forall fun t => funext fun p => by simp [target,flat]; ring
  · apply (hw.mul (hu.mul ha)).congr
    exact .of_forall fun t => funext fun p => by simp [target,flat]; ring
  · apply (hw.mul (ha.mul ha)).congr
    exact .of_forall fun t => funext fun p => by simp [target,flat]; ring

theorem target_error (B δ : ℝ)
    (hf : SmallTensor regime (fun t => flat δ t - Annulus.metric (initial δ t))) :
    SmallTensor regime (fun t => target B δ t - Annulus.metric (initial δ t)) := by
  intro i
  apply ((warp_error B δ i).add (hf i)).congr
  exact .of_forall fun t => funext fun p => by simp only [Pi.sub_apply]; ring

end HyperbolicSpace.Warp
