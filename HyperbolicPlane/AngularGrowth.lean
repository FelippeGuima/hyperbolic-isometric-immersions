import HyperbolicPlane.GrowthProducts
import HyperbolicPlane.ProfileRegularity

/-! Angular averaging and the normalized primitive in the profile bounds of §3.2. -/
noncomputable section
open scoped ContDiff Interval
namespace HyperbolicPlane.Profiles.ProfileGrowth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem angle_derivative {f : Plane → E} (hf : ContDiff ℝ ∞ f) (t u : ℝ) :
    HasDerivAt (fun v => f (t,v)) (partialD 1 f (t,u)) u :=
  (hf.differentiable (by simp) (t,u)).hasFDerivAt.comp_hasDerivAt u
    ((hasDerivAt_const u t).prodMk (hasDerivAt_id u))

private theorem time_mean_jet {f : Plane → E} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    iteratedDeriv j (fun t => Profiles.mean (fun u => f (t,u))) =
      fun t => Profiles.mean (fun u => ((partialD 0)^[j] f) (t,u)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext t
    have hj := contDiff_iter_partial hf 0 j
    rw [deriv_mean_time hj t]
    apply congrArg Profiles.mean
    funext u
    exact ((hj.differentiable (by simp) (t,u)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t u))).deriv

private theorem norm_mean_le {g : ℝ → E} {C : ℝ}
    (h : ∀ u ∈ Set.Icc 0 (2*Real.pi), ‖g u‖ ≤ C) : ‖Profiles.mean g‖ ≤ C := by
  have hp : 0 < 2*Real.pi := by positivity
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2*Real.pi)
    (f := g) (C := C) (fun u hu => h u (by
      rw [Set.uIoc_of_le hp.le] at hu
      exact ⟨hu.1.le, hu.2⟩))
  rw [Profiles.mean, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
  rw [sub_zero, abs_of_pos hp] at hi
  calc
    _ ≤ (2*Real.pi)⁻¹ * (C*(2*Real.pi)) := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hp.le)
    _ = C := by field_simp

variable [CompleteSpace E]

/-- Angular means, lifted back to the plane, preserve every differentiated growth order. -/
theorem mean {d : ℤ} {f : Cell → Plane → E} (hf : ProfileGrowth d f) :
    ProfileGrowth d (fun c p => Profiles.mean (fun u => f c (p.1,u))) := by
  apply timeLift (fun c => mean_param_smooth (hf.smooth c))
  intro j
  obtain ⟨B, hB, hb⟩ := hf.mixed j 0
  refine ⟨B, hB, fun c t hc => ?_⟩
  rw [time_mean_jet (hf.smooth c)]
  exact norm_mean_le (fun u _ => hb c (t,u) hc)

/-- Compare a centered periodic function with all its values around a single period. -/
private theorem norm_centered_le {g : ℝ → E} (hg : Differentiable ℝ g)
    (hp : Function.Periodic g (2*Real.pi)) (hz : Profiles.mean g = 0)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ u, ‖deriv g u‖ ≤ C) (θ : ℝ) :
    ‖g θ‖ ≤ C*(2*Real.pi) := by
  obtain ⟨v, hv, he⟩ := hp.exists_mem_Ico₀ (by positivity) θ
  have hav : Profiles.mean (fun u => g v - g u) = g v := by
    change Profiles.mean ((fun _ => g v) - g) = g v
    rw [mean_sub continuous_const hg.continuous, mean_const, hz, sub_zero]
  rw [he, ← hav]
  apply norm_mean_le
  intro u hu
  have hd := (convex_Icc (𝕜 := ℝ) 0 (2*Real.pi)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hg x) (fun x _ => hb x) hu (show v ∈ Set.Icc 0 (2*Real.pi) from ⟨hv.1, hv.2.le⟩)
  apply hd.trans (mul_le_mul_of_nonneg_left _ hC)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]

/-- The centered periodic primitive preserves all differentiated profile bounds on closed cells. -/
theorem primitive {d : ℤ} {f : Cell → Plane → E} (hf : ProfileGrowth d f)
    (hp : ∀ c t, Function.Periodic (fun u => f c (t,u)) (2*Real.pi))
    (hz : ∀ c t, Profiles.mean (fun u => f c (t,u)) = 0) :
    ProfileGrowth d (fun c p => Profiles.primitive (fun u => f c (p.1,u)) p.2) := by
  let P := fun c (p : Plane) => Profiles.primitive (fun u => f c (p.1,u)) p.2
  have hP (c) : CollarRecursion.SmoothProfile (P c) :=
    (show CollarRecursion.SmoothProfile (f c) from ⟨hf.smooth c, hp c⟩).primitive (hz c)
  have hangle (c) : partialD 1 (P c) = f c := by
    funext ⟨t,u⟩
    exact (angle_derivative (hP c).smooth t u).unique
      (primitive_hasDerivAt ((hf.smooth c).continuous.comp (continuous_const.prodMk continuous_id)) u)
  have hjet (c) (j h : ℕ) : mixedD j (h+1) (P c) = mixedD j h (f c) := by
    simp only [mixedD, Function.iterate_succ_apply, hangle]
  apply of_mixed (f := P) (fun c => (hP c).smooth)
  intro j h
  cases h with
  | succ h =>
    obtain ⟨B, hB, hb⟩ := hf.mixed j h
    exact ⟨B, hB, fun c p hc => by rw [hjet]; exact hb c p hc⟩
  | zero =>
    obtain ⟨B, hB, hb⟩ := hf.mixed j 0
    refine ⟨B*(2*Real.pi), by positivity, fun c p hc => ?_⟩
    have hslow (k : ℕ) : CollarRecursion.SmoothProfile ((partialD 0)^[k] (P c)) := by
      induction k with
      | zero => exact hP c
      | succ k ih => rw [Function.iterate_succ_apply']; exact ih.partial 0
    let g := fun u => ((partialD 0)^[j] (P c)) (p.1,u)
    have hmean (t : ℝ) : Profiles.mean (fun u => P c (t,u)) = 0 :=
      mean_primitive ((hf.smooth c).continuous.comp (continuous_const.prodMk continuous_id))
    have hg0 : Profiles.mean g = 0 := by
      change Profiles.mean (fun u => ((partialD 0)^[j] (P c)) (p.1,u)) = 0
      rw [← congrFun (time_mean_jet (hP c).smooth j) p.1, funext hmean]
      have zero_jet (k : ℕ) : iteratedDeriv k (fun _ : ℝ => (0 : E)) = fun _ => 0 := by
        induction k with
        | zero => rfl
        | succ k ih => rw [iteratedDeriv_succ, ih]; exact funext fun _ => deriv_const ..
      exact congrFun (zero_jet j) p.1
    have hd (u : ℝ) : HasDerivAt g (mixedD j 0 (f c) (p.1,u)) u := by
      have ha : partialD 1 (mixedD j 0 (P c)) (p.1,u) = mixedD j 0 (f c) (p.1,u) := by
        simpa [hjet] using (JetAlgebra.partial_mixed (p := (p.1,u)) (hP c).smooth.contDiffAt j 0 1)
      rw [← ha]
      exact angle_derivative (hslow j).smooth p.1 u
    calc
      ‖g p.2‖ ≤ (B*Real.cosh p.1^d)*(2*Real.pi) :=
        norm_centered_le (fun u => (hd u).differentiableAt) ((hslow j).periodic p.1)
          hg0 (by positivity) (fun u => by rw [(hd u).deriv]; exact hb c (p.1,u) hc) p.2
      _ = _ := by ring

end HyperbolicPlane.Profiles.ProfileGrowth
