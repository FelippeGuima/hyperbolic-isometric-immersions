import HyperbolicSpace.Algebra

noncomputable section
open scoped ContDiff

namespace HyperbolicSpace.Annulus

variable {A C D : ℝ} {f : Scalar}

/-- The worst term in the differentiated reciprocal is the pure derivative
of f. The sum over mixed terms is smaller by a factor of at least A. -/
theorem Control.inv (hf : Control A C f) (hA : 1 ≤ A) (hD : 0 ≤ D)
    (hfd : ∀ p, 1 ≤ D * |f p|) (hlarge : 2*C*D ≤ A) :
    Control A (D + 2*C*D^2) f⁻¹ := by
  have ha : 0 < A := by linarith
  have hc := hf.nonneg
  have hn (p) : f p ≠ 0 := fun h => by have := hfd p; norm_num [h] at this
  have hi (p) : |f⁻¹ p| ≤ D := by
    rw [Pi.inv_apply, abs_inv, inv_le_iff_one_le_mul₀ (abs_pos.mpr (hn p))]
    exact hfd p
  have hg : ContDiff ℝ ∞ f⁻¹ := hf.smooth.inv hn
  let B := D + 2*C*D^2
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨hb, hg, fun l p => ?_⟩
  change |pd l f⁻¹ p| ≤ B * wt A l.length
  induction l using (measure (fun u : List Bool => u.length)).wf.induction with
  | h l ih =>
    by_cases hl : l = []
    · simp only [hl, pd_nil, List.length_nil, wt_zero, mul_one]
      exact (hi p).trans (by unfold B; exact le_add_of_nonneg_right (by positivity))
    have h := mixed_estimate hA hc hb hf.smooth hg hl p
      (fun u _ => hf.bound u p) (fun u hu => ih u hu)
    have hfg : f * f⁻¹ = (fun _ => 1) := by
      funext q
      exact mul_inv_cancel₀ (hn q)
    rw [hfg, pd_const _ hl, Pi.zero_apply, zero_sub, neg_sub_left, abs_neg] at h
    have hw := wt_pos A l.length
    have h₁ := mul_le_mul (hf.bound l p) (hi p) (abs_nonneg _) (mul_nonneg hc hw.le)
    rw [← abs_mul] at h₁
    have h₂ : |pd l f⁻¹ p * f p| ≤ C * B * wt A l.length / A + C * wt A l.length * D := by
      rw [abs_le] at h h₁ ⊢
      constructor <;> linarith
    rw [abs_mul] at h₂
    have h₃ := mul_le_mul_of_nonneg_left h₂ hD
    have h₄ := mul_le_mul_of_nonneg_left (hfd p) (abs_nonneg (pd l f⁻¹ p))
    have h₅ : D * (C * B * wt A l.length / A) ≤ B * wt A l.length / 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ ha (by norm_num : (0:ℝ)<2)]
      linarith [mul_le_mul_of_nonneg_right hlarge (mul_nonneg hb hw.le)]
    have h₆ : 2*C*D^2 ≤ B := by unfold B; linarith
    linarith [mul_le_mul_of_nonneg_right h₆ hw.le]

end HyperbolicSpace.Annulus
