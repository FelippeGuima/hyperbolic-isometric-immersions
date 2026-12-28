import HyperbolicSpace.Definitions
import HyperbolicPlane.Approximation

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The two differentiated velocity remainders preceding (5.2), in independent (t,θ) coordinates. -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles
open CollarRecursion

theorem frequency_pos {N : ℕ} (hN : 1 ≤ N) (c : Cell) : 0 < frequency N c :=
  mul_pos (by exact_mod_cast (zero_lt_one.trans_le hN)) (by exact_mod_cast multiplier_pos c)

private theorem power_tail (N : ℕ) (hN : 1 ≤ N) (c : Cell) {t : ℝ} (ht : belongs c t)
    (d : ℤ) (i : ℕ) (hi : 1 ≤ i) :
    (frequency N c)⁻¹^i*Real.cosh t^(3*(i:ℤ)+d) ≤
      4^(i-1)*((frequency N c)⁻¹*Real.cosh t^(3+d)) := by
  let k := frequency N c
  let a := Real.cosh t
  have hk : 0 < k := frequency_pos hN c
  have ha : 1 ≤ a := Real.one_le_cosh t
  have hap := zero_lt_one.trans_le ha
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h₀ : a^3 ≤ 4*k := by
    have hlow := (cell_frequency_bounds c t ht).1
    have hd : (multiplier c:ℝ) ≤ k := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hN' (Nat.cast_nonneg (multiplier c))
    exact (pow_le_pow_right₀ ha (show 3 ≤ 8 by decide)).trans (hlow.trans (by linarith))
  have hc : k⁻¹*a^3 ≤ 4 := by rw [← div_eq_inv_mul]; exact (div_le_iff₀ hk).mpr h₀
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hex : 3*((n+1:ℕ):ℤ)+d = ((3*n:ℕ):ℤ)+(3+d) := by push_cast; ring
  change k⁻¹^(n+1)*a^(3*((n+1:ℕ):ℤ)+d) ≤ 4^n*(k⁻¹*a^(3+d))
  rw [hex,zpow_add₀ hap.ne',zpow_natCast,pow_mul,pow_succ]
  calc
    _ = (k⁻¹*a^3)^n*(k⁻¹*a^(3+d)) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc n) (by positivity)

def tangentTail (S : Finset ℕ) (u : ℕ → Cell → Plane → V 4) (N : ℕ) (cell : Cell) (p : Plane) : V 4 :=
  ∑ i ∈ S, (frequency N cell)⁻¹^i • u i cell p

/-- A time or angular profile derivative acts only on the coefficients because
the angular frequency is constant throughout the frozen coordinate calculation. -/
theorem tangentTail_bound (S : Finset ℕ) (hS : ∀ i ∈ S, 1 ≤ i) (u : ℕ → Cell → Plane → V 4) (d : ℤ)
    (hu : ∀ i ∈ S, ProfileGrowth (3*(i:ℤ)+d) (u i)) (j h : ℕ) :
    ∃ C > (0:ℝ), ∀ N ≥ 1, ∀ cell (p : Plane), belongs cell p.1 →
      ‖mixedD j h (tangentTail S u N cell) p‖ ≤ C*(frequency N cell)⁻¹*Real.cosh p.1^(3+d) := by
  classical
  let I := {i // i ∈ S}
  choose B hB H using fun i : I => (hu i i.property).mixed j h
  let C := ∑ i : I, B i*4^(i.val-1)
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => mul_nonneg (hB i).le (by positivity)
  refine ⟨C+1,by linarith,fun N hN cell p ht => ?_⟩
  let k := frequency N cell
  let a := Real.cosh p.1
  have hk : 0 < k := frequency_pos hN cell
  have ha : 0 < a := Real.cosh_pos _
  have hterm (i : I) : ‖mixedD j h (k⁻¹^i.val • u i cell) p‖ ≤ (B i*4^(i.val-1))*(k⁻¹*a^(3+d)) := by
    have hscale (b : ℝ) (f : Plane → V 4) : mixedD j h (b • f) = b • mixedD j h f := by
      have e (f' : Plane → V 4) : physicalPullback 1 f' = f' := by funext q; simp [physicalPullback]
      simpa only [e,one_pow,mul_one] using mixedD_scaledPullback zero_lt_one b f j h
    rw [hscale,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hk.le) _)]
    calc
      _ ≤ k⁻¹^i.val*(B i*a^(3*(i.val:ℤ)+d)) := mul_le_mul_of_nonneg_left (H i cell p ht) (by positivity)
      _ = B i*(k⁻¹^i.val*a^(3*(i.val:ℤ)+d)) := by ring
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (power_tail N hN cell ht d i (hS i i.property)) (hB i).le
  have he : tangentTail S u N cell = fun q => ∑ i : I, (k⁻¹^i.val • u i cell) q := by
    funext q; exact (Finset.sum_coe_sort S _).symm
  rw [he,mixedD_sum Finset.univ (fun i : I => k⁻¹^i.val • u i cell) (fun i _ => contDiff_const.smul ((hu i i.property).smooth cell))]
  calc
    _ ≤ ∑ i : I, ‖mixedD j h (k⁻¹^i.val • u i cell) p‖ := norm_sum_le ..
    _ ≤ ∑ i : I, (B i*4^(i.val-1))*(k⁻¹*a^(3+d)) := Finset.sum_le_sum fun i _ => hterm i
    _ = C*(k⁻¹*a^(3+d)) := (Finset.sum_mul ..).symm
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Both actual tails in the fast-coordinate velocity polynomials: the time error
is O(k⁻¹a²), and the unnormalized fast error is O(k⁻¹a⁴), with every profile derivative. -/
theorem velocity_tails (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (L j h : ℕ) :
    let coeff := fun cell => coefficients (inCell g cell) L
    let T := tangentTail (Finset.Icc 1 L) (fun i cell => y (coeff cell) i)
    let X := tangentTail (Finset.Ico 1 L) (fun i cell => x (coeff cell) i)
    ∃ C > (0:ℝ), ∀ N ≥ 1, ∀ cell (p : Plane), belongs cell p.1 →
      ‖mixedD j h (T N cell) p‖ ≤ C*(frequency N cell)⁻¹*Real.cosh p.1^2 ∧
      ‖mixedD j h (X N cell) p‖ ≤ C*(frequency N cell)⁻¹*Real.cosh p.1^4 := by
  let coeff := fun cell => coefficients (inCell g cell) L
  have hc := coefficients_growth g hg (leadingGrowth_of_frame g hg (parallel_frame_growth g.seed hg.2.1 hg.2.2.2.1)) L
  have hT (i : ℕ) (hi : i ∈ Finset.Icc 1 L) := hc.slowVelocity i (Finset.mem_Icc.mp hi).1
    (Finset.mem_Icc.mp hi).2 ((Finset.mem_Icc.mp hi).2.trans (Nat.le_succ L))
  obtain ⟨B,hB,ht⟩ := tangentTail_bound (Finset.Icc 1 L) (fun i hi => (Finset.mem_Icc.mp hi).1)
    (fun i cell => y (coeff cell) i) (-1) (fun i hi => by simpa only [sub_eq_add_neg] using hT i hi) j h
  obtain ⟨D,hD,hx⟩ := tangentTail_bound (Finset.Ico 1 L) (fun i hi => (Finset.mem_Ico.mp hi).1)
    (fun i cell => x (coeff cell) i) 1 (fun i hi => hc.fastVelocity i (by have := (Finset.mem_Ico.mp hi).2; omega)) j h
  refine ⟨max B D,hB.trans_le (le_max_left ..),fun N hN cell p hp => ?_⟩
  have hk := (frequency_pos hN cell).le
  have ha := (Real.cosh_pos p.1).le
  have t := ht N hN cell p hp
  have z := hx N hN cell p hp
  rw [show (3+ -1:ℤ) = (2:ℕ) by decide,zpow_natCast] at t
  rw [show (3+1:ℤ) = (4:ℕ) by decide,zpow_natCast] at z
  constructor
  · exact t.trans (by gcongr; apply le_max_left)
  · exact z.trans (by gcongr; apply le_max_right)

end HyperbolicPlane.Profiles
