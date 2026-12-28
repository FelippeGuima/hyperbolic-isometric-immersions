import HyperbolicPlane.WeightedApproximation

/-! The higher oscillations in the embeddedness estimate (4.3). -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles
open CollarRecursion

theorem oscillation_frequency_decay {N m i h : ℕ} (hN : 1 ≤ N) (hi : 1 ≤ i) (hm : m ≤ i)
    (cell : Cell) {t : ℝ} (ht : belongs cell t) :
    let k : ℝ := N*(multiplier cell : ℝ)
    k⁻¹^i*k^h*Real.cosh t^(3*i-2) ≤ (4:ℝ)^i*256^h*(N:ℝ)^((h:ℤ)-m)*Real.cosh t^(8*(h:ℤ)-2-5*m) := by
  let a := Real.cosh t
  let k : ℝ := N*(multiplier cell : ℝ)
  have ha : 0 < a := Real.cosh_pos t
  have H := defect_frequency_factor (h := h) hN hm cell ht
  apply (mul_le_mul_iff_left₀ (pow_pos ha 4)).mp
  change k⁻¹^i*k^h*a^(3*i-2)*a^4 ≤ (4:ℝ)^i*256^h*(N:ℝ)^((h:ℤ)-m)*a^(8*(h:ℤ)-2-5*m)*a^4
  rw [mul_assoc (k⁻¹^i*k^h),← pow_add, show 3*i-2+4 = 3*i+2 by omega,
    mul_assoc ((4:ℝ)^i*256^h*(N:ℝ)^((h:ℤ)-m)),
    ← zpow_natCast a 4, ← zpow_add₀ ha.ne',show 8*(h:ℤ)-2-5*m+(4:ℕ) = 8*h+2-5*m by push_cast; ring]
  exact H

/-- The tail starting at m in the actual glued position. At m=2 its value and time
derivative are O(N⁻² a⁻¹²), and its first x derivative is O(N⁻¹ a⁻⁴). -/
def oscillationTail (g : Geometry) (L N m : ℕ) (p : Plane) : V 4 :=
  ∑ i ∈ Finset.Icc m L, (gluedTerm g L N i p).2

theorem oscillationTail_decay (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (L : ℕ)
    (hc : CoefficientGrowth g L) (m : ℕ) (hm : 1 ≤ m) (j h : ℕ) :
    ∃ C > (0:ℝ), ∀ N ≥ 1, ∀ p : Plane, ‖mixedD j h (oscillationTail g L N m) p‖ ≤
      C*(N:ℝ)^((h:ℤ)-m)*Real.cosh p.1^(8*(h:ℤ)-2-5*m) := by
  obtain ⟨B,hB,hU⟩ := hc.oscillations j h
  let S := Finset.Icc m L
  let C := ∑ i ∈ S, B*(4:ℝ)^i*256^h
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨C+1,by linarith,fun N hN p => ?_⟩
  let c := cellAt p.1
  have ht : belongs c p.1 := cellAt_spec _
  let k : ℝ := N*(multiplier c : ℝ)
  have hk : 0 < k := mul_pos (by exact_mod_cast (zero_lt_one.trans_le hN)) (by exact_mod_cast multiplier_pos c)
  let a := Real.cosh p.1
  let T := (N:ℝ)^((h:ℤ)-m)*a^(8*(h:ℤ)-2-5*m)
  have hpos : 0 ≤ T := mul_nonneg (zpow_nonneg (Nat.cast_nonneg _) _) (zpow_nonneg (Real.cosh_pos _).le _)
  let f := fun i (q : Plane) => (gluedTerm g L N i q).2
  have hf (i : ℕ) : ContDiff ℝ ∞ (f i) := (gluedTerm_smooth g hg L N i).snd
  have hb (i : ℕ) (hi : i ∈ S) : ‖mixedD j h (f i) p‖ ≤ (B*4^i*256^h)*T := by
    let U := (coefficients (inCell g c) L).U i
    let F := (k⁻¹^i) • physicalPullback k U
    have hF : ContDiff ℝ ∞ F := ((termAt_smooth (g := inCell g c) hg (multiplier c) L N i).snd)
    have eqf (q : Plane) (hq : belongs c q.1) : f i q = F q :=
      congrArg Prod.snd (gluedTerm_on_cell g hg L N i c q hq)
    have he := mixedD_eq_on_cell (hf i) hF c eqf j h p ht
    rw [he,show mixedD j h F = _ from mixedD_scaledPullback hk (k⁻¹^i) U j h,Pi.smul_apply,norm_smul]
    have hm' := (Finset.mem_Icc.mp hi).1
    have h₁ := hU c i (Finset.mem_Icc.mpr ⟨hm.trans hm',(Finset.mem_Icc.mp hi).2⟩) (p.1,k*p.2) ht
    have h₂ := oscillation_frequency_decay (h := h) hN (hm.trans hm') hm' c ht
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr hk.le) _) (pow_nonneg hk.le _))]
    calc
      _ ≤ (k⁻¹^i*k^h)*(B*a^(3*i-2)) := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = B*(k⁻¹^i*k^h*a^(3*i-2)) := by ring
      _ ≤ _ := by convert mul_le_mul_of_nonneg_left h₂ hB.le using 1 <;> dsimp [T,k,a] <;> ring
  change ‖mixedD j h (fun q => ∑ i ∈ S, f i q) p‖ ≤ _
  rw [congrFun (mixedD_sum S f (fun i _ => hf i) j h) p]
  calc
    _ ≤ ∑ i ∈ S, ‖mixedD j h (f i) p‖ := norm_sum_le ..
    _ ≤ ∑ i ∈ S, (B*4^i*256^h)*T := Finset.sum_le_sum hb
    _ = C*T := (Finset.sum_mul ..).symm
    _ ≤ (C+1)*T := mul_le_mul_of_nonneg_right (by linarith) hpos
    _ = _ := by dsimp [T,a]; ring

end HyperbolicPlane.Profiles
