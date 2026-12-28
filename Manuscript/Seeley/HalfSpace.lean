import Manuscript.Seeley.Coefficients

/-! # Reflection in the normal variable in §8

All maps are defined on the ambient plane. Only the values and derivatives
on the closed half-plane enter the reflected extension. -/

noncomputable section
open Set
open scoped ContDiff

namespace Manuscript.Seeley

def Half : Set (ℝ × ℝ) := {p | 0 ≤ p.1}

def Lower : Set (ℝ × ℝ) := {p | p.1 ≤ 0}

theorem uniqueDiffOn_half : UniqueDiffOn ℝ Half := by
  have he : Half = Ici (0:ℝ) ×ˢ (univ : Set ℝ) := by ext; simp [Half]
  rw [he]
  exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ

theorem uniqueDiffOn_lower : UniqueDiffOn ℝ Lower := by
  have he : Lower = Iic (0:ℝ) ×ˢ (univ : Set ℝ) := by ext; simp [Lower]
  rw [he]
  exact (uniqueDiffOn_Iic 0).prod uniqueDiffOn_univ

def BoundedJets (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ j : ℕ, ∃ M ≥ (0:ℝ), ∀ p ∈ Half, ‖iteratedFDerivWithin ℝ j f Half p‖ ≤ M

def dilation (k : ℕ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((-(2:ℝ)^k) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem dilation_apply (k : ℕ) (p : ℝ × ℝ) : dilation k p = (-(2:ℝ)^k * p.1,p.2) := rfl

theorem dilation_norm (k : ℕ) : ‖dilation k‖ ≤ (2:ℝ)^k := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  rw [dilation_apply, Prod.norm_def, Prod.norm_def]
  apply max_le
  · rw [norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity)
  · exact (le_max_right ..).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))

theorem dilation_preimage (k : ℕ) : dilation k ⁻¹' Half = Lower := by
  ext p
  change 0 ≤ -(2:ℝ)^k * p.1 ↔ p.1 ≤ 0
  rw [neg_mul, neg_nonneg]
  simpa using (mul_le_mul_iff_right₀ (show (0:ℝ) < 2^k by positivity) (b := p.1) (c := 0))

theorem dilation_mapsTo (k : ℕ) : MapsTo (dilation k) Lower Half :=
  fun _ h => show _ ∈ dilation k ⁻¹' Half from (dilation_preimage k).symm ▸ h

def term (f : ℝ × ℝ → ℝ) (k : ℕ) : ℝ × ℝ → ℝ := a k • (f ∘ dilation k)

def reflectExtend (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 ≤ p.1 then f p else ∑' k, term f k p

variable {f g : ℝ × ℝ → ℝ}

theorem reflectExtend_eq (f : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ Half) :
    reflectExtend f p = f p := if_pos hp

theorem reflectExtend_eq_series (f : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ Lower) :
    reflectExtend f p = ∑' k, term f k p := by
  rcases (show p.1 ≤ 0 from hp).eq_or_lt with h | h
  · rw [reflectExtend_eq f (show p ∈ Half from h.ge)]
    have hs := (moment 0).mul_right (f p)
    simpa [term, dilation_apply, h, smul_eq_mul, show ((0:ℝ),p.2) = p by rw [← h]] using hs.tsum_eq.symm
  · exact if_neg h.not_ge

theorem reflectExtend_congr (h : EqOn f g Half) : reflectExtend f = reflectExtend g := by
  funext p
  unfold reflectExtend
  split_ifs with hp
  · exact h hp
  · refine tsum_congr fun k => ?_
    exact congrArg (a k • ·) (h (dilation_mapsTo k (show p ∈ Lower from le_of_not_ge hp)))

theorem reflectExtend_periodic (h : ∀ p ∈ Half, f (p.1,p.2+2*Real.pi) = f p) (p : ℝ × ℝ) :
    reflectExtend f (p.1,p.2+2*Real.pi) = reflectExtend f p := by
  simp only [reflectExtend]
  split_ifs with hp
  · exact h p hp
  · refine tsum_congr fun k => ?_
    exact congrArg (a k • ·) (h _ (dilation_mapsTo k (show p ∈ Lower from le_of_not_ge hp)))

theorem reflectExtend_support {d : ℝ} (hd : 0 < d) (hf : ∀ p, d ≤ p.1 → f p = 0)
    (p : ℝ × ℝ) (hp : d ≤ |p.1|) : reflectExtend f p = 0 := by
  rcases le_total 0 p.1 with h | h
  · rw [reflectExtend_eq f (show p ∈ Half from h)]
    exact hf p (by rwa [abs_of_nonneg h] at hp)
  · rw [reflectExtend_eq_series f (show p ∈ Lower from h)]
    rw [abs_of_nonpos h] at hp
    refine Eq.trans (tsum_congr (g := fun _ : ℕ => (0:ℝ)) ?_) (by simp)
    intro k
    have h' : d ≤ (dilation k p).1 := by
      rw [dilation_apply, neg_mul, ← mul_neg]
      exact hp.trans (le_mul_of_one_le_left (hd.le.trans hp) (one_le_pow₀ (by norm_num)))
    change a k • f (dilation k p) = 0
    rw [hf _ h', smul_zero]

theorem term_summable (hb : BoundedJets f) {p : ℝ × ℝ} (hp : p ∈ Lower) :
    Summable (fun k => term f k p) := by
  obtain ⟨M,_,hm⟩ := hb 0
  refine Summable.of_norm_bounded ((summable_abs 0).mul_right M) fun k => ?_
  have h := hm _ (dilation_mapsTo k hp)
  rw [norm_iteratedFDerivWithin_zero] at h
  change ‖a k • f (dilation k p)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, pow_zero, mul_one]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem reflectExtend_linear (_hf : ContDiffOn ℝ ∞ f Half) (hb : BoundedJets f)
    (_hg : ContDiffOn ℝ ∞ g Half) (hbg : BoundedJets g) (r : ℝ) :
    reflectExtend (r • f + g) = r • reflectExtend f + reflectExtend g := by
  funext p
  by_cases hp : 0 ≤ p.1
  · simp [reflectExtend,hp]
  have hp' : p ∈ Lower := le_of_not_ge hp
  simp only [Pi.add_apply, Pi.smul_apply, reflectExtend_eq_series _ hp']
  have h := ((term_summable hb hp').hasSum.const_smul r).add (term_summable hbg hp').hasSum
  simpa only [term, Pi.smul_apply, Pi.add_apply, Function.comp_apply, smul_add,
    smul_comm r (a _)] using h.tsum_eq

end Manuscript.Seeley
