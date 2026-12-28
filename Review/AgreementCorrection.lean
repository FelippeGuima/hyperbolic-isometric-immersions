import Review.CorrectionEstimates
import Manuscript.Correction

/-! A comparison of Proposition 6.1 by translating the hypotheses and
the output estimates. It preserves the tensor, family and selected index. -/
noncomputable section
open scoped ContDiff
open HyperbolicPlane
namespace Manuscript
namespace CorrectionReview

variable {L₀ : ℕ} {N₀ : ℕ → ℕ} {g : Tensor} {F : Family}

/-- The independent hypotheses with the operator and frequency threshold
still specified. -/
def Inputs (g : Tensor) (F : Family) (L₀ : ℕ) (N₀ : ℕ → ℕ) : Prop :=
  (∀ L ≥ L₀, 2 ≤ N₀ L) ∧ ∃ c₀ D : ℝ, 0 ≤ c₀ ∧ 0 ≤ D ∧
    ∃ j q : ℕ, 1 ≤ j ∧ ∃ R : IndependentCorrection.Operator j q,
      IndependentCorrection.extendsMetric L₀ N₀ g c₀ ∧
      IndependentCorrection.mapBounds L₀ N₀ F c₀ ∧
      IndependentCorrection.defectBounds L₀ N₀ g F ∧ R.isInverse ∧
      IndependentCorrection.denominatorBounds L₀ N₀ F R D

/-- A single choice of thresholds suffices for smoothness, the map
and extension bounds, and every denominator. The error estimate may
subsequently raise the threshold for its selected level. -/
theorem to_inputs (hs : TailSmooth F L₀) (hc : CorrectionData g F L₀)
    (he : RealError g F L₀) : ∃ N₀, Inputs g F L₀ N₀ := by
  obtain ⟨w,hw,G,ha,hg,c₀,D,hc₀,hD,q,j,hj,R,hR,Cg,hCg,H⟩ := hc
  have ht : ∀ L ≥ L₀, ∃ n : ℕ, 2 ≤ n ∧ (∀ N ≥ n, ContDiff ℝ ∞ (F L N)) ∧
      ∃ CF : ℕ → ℝ, (∀ r, 0 < CF r) ∧ ∃ c > (0 : ℝ), ∀ N ≥ n,
        R.DenominatorBound D c N (F L N) ∧
        (∀ t x : ℕ, ∀ z ∈ complexStrip w, ∀ k,
          ‖mixedD t x (fun u => G u k) z‖ ≤ Cg (t+x) * weight N z.1.re ^ ((t+x : ℕ) + c₀)) ∧
        (∀ t x : ℕ, 0 < t+x → ∀ p : Plane,
          ‖mixedD t x (F L N) p‖ ≤ CF (t+x) * weight N p.1 ^ ((t+x : ℕ) + c₀)) := by
    intro L hL
    obtain ⟨n,hn⟩ := hs L hL
    obtain ⟨CF,hCF,c,hc,m,hm,hM⟩ := H L hL
    exact ⟨max n m,hm.trans (le_max_right ..),fun N hN => hn N ((le_max_left ..).trans hN),
      CF,hCF,c,hc,fun N hN => hM N ((le_max_right ..).trans hN)⟩
  choose! N₀ hn hs' h using ht
  refine ⟨N₀,hn,c₀,D,hc₀,hD,j,q,hj,operatorEquiv q j R,?_,?_,
    (defect_iff (trace_smooth hw ha hg) hn hs').mpr he,(rightInverse_iff R).mpr hR,?_⟩
  · refine ⟨w,G,hw,analytic_iff.mpr ha,hg,?_⟩
    intro r
    refine ⟨Cg r,hCg r,?_⟩
    intro L hL N hN z hz a b hab
    subst r
    obtain ⟨_,_,_,_,hB⟩ := h L hL
    exact (complex_bound_iff (ha z hz) a b _).mpr ((hB N hN).2.1 a b z hz)
  · intro L hL
    refine ⟨hs' L hL,?_⟩
    obtain ⟨CF,hCF,_,_,hB⟩ := h L hL
    intro r hr
    refine ⟨CF r,hCF r,?_⟩
    intro N hN p a b hab
    subst r
    rw [map_derivative a b (hs' L hL N hN)]
    exact (hB N hN).2.2 a b hr p
  · intro L hL
    obtain ⟨_,_,c,hc,hB⟩ := h L hL
    refine ⟨c,hc,fun N hN => ?_⟩
    exact (denominator_iff R D c N (hs' L hL N hN)).mpr (hB N hN).1

/-- Assemble the constants indexed by derivative order. The unused
zeroth-order constant for F can be chosen arbitrarily positive. -/
theorem from_inputs (h : Inputs g F L₀ N₀) :
    TailSmooth F L₀ ∧ CorrectionData g F L₀ ∧ RealError g F L₀ := by
  obtain ⟨hn,c₀,D,hc₀,hD,j,q,hj,T,⟨w,G,hw,hG,hg,hcg⟩,hm,he,hi,hb⟩ := h
  obtain ⟨R,rfl⟩ := (operatorEquiv q j).surjective T
  have ha := analytic_iff.mp hG
  have hs : ∀ L ≥ L₀, ∀ N ≥ N₀ L, ContDiff ℝ ∞ (F L N) := fun L hL => (hm L hL).1
  choose Cg hCg bg using hcg
  refine ⟨fun L hL => ⟨N₀ L,hs L hL⟩,?_,(defect_iff (trace_smooth hw ha hg) hn hs).mp he⟩
  refine ⟨w,hw,G,ha,hg,c₀,D,hc₀,hD,q,j,hj,R,(rightInverse_iff R).mp hi,Cg,hCg,?_⟩
  intro L hL
  have hC : ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧ (1 ≤ r → ∀ N ≥ N₀ L, ∀ p : Plane,
      ∀ a b : ℕ, a+b = r →
        ‖IndependentCorrection.d a b (F L N) p‖ ≤ C * weight N p.1 ^ ((r : ℝ) + c₀)) := by
    intro r
    by_cases hr : 1 ≤ r
    · obtain ⟨C,hC,hB⟩ := (hm L hL).2 r hr
      exact ⟨C,hC,fun _ => hB⟩
    · exact ⟨1,zero_lt_one,fun h => (hr h).elim⟩
  choose CF hCF bf using hC
  obtain ⟨c,hc,hB⟩ := hb L hL
  refine ⟨CF,hCF,c,hc,N₀ L,hn L hL,?_⟩
  intro N hN
  refine ⟨(denominator_iff R D c N (hs L hL N hN)).mp (hB N hN),?_,?_⟩
  · intro t x z hz
    exact (complex_bound_iff (ha z hz) t x _).mp (bg (t+x) L hL N hN z hz t x rfl)
  · intro t x htx p
    rw [← map_derivative t x (hs L hL N hN)]
    exact bf (t+x) htx N hN p t x rfl

theorem inputs_iff :
    TailSmooth F L₀ ∧ CorrectionData g F L₀ ∧ RealError g F L₀ ↔ ∃ N₀, Inputs g F L₀ N₀ :=
  ⟨fun h => to_inputs h.1 h.2.1 h.2.2, fun ⟨_,h⟩ => from_inputs h⟩

/-- In the product norm the maximum of the two column norms is bounded
by the operator norm, which is at most twice that maximum. -/
theorem derivative_norms (f : Surface) (p : Plane) :
    let B := max ‖IndependentCorrection.d 1 0 f p‖ ‖IndependentCorrection.d 0 1 f p‖
    B ≤ ‖fderiv ℝ f p‖ ∧ ‖fderiv ℝ f p‖ ≤ 2 * B := by
  rw [time_eq, space_eq]
  let A := fderiv ℝ f p
  change max ‖A (1,0)‖ ‖A (0,1)‖ ≤ ‖A‖ ∧ ‖A‖ ≤ 2 * max ‖A (1,0)‖ ‖A (0,1)‖
  constructor
  · exact max_le (by simpa [Prod.norm_def] using A.le_opNorm (1,0))
      (by simpa [Prod.norm_def] using A.le_opNorm (0,1))
  · rw [two_mul]
    exact (plane_operator_bound A).trans (add_le_add (le_max_left ..) (le_max_right ..))

/-- The witnesses L and f are unchanged. Only the frequency threshold
or the multiplicative constant in the final bound may increase. -/
theorem corrected_iff (hn : ∀ L ≥ L₀, 2 ≤ N₀ L) :
    IndependentCorrection.corrected L₀ N₀ g F ↔ ∀ A : ℝ, 0 < A → Corrected g F L₀ A := by
  constructor
  · intro h A hA
    obtain ⟨L,hL,C,hC,n,hN,H⟩ := h A hA
    refine ⟨L,hL,2*C,by positivity,n,(hn L hL).trans hN,?_⟩
    intro N h
    obtain ⟨f,hf,hg,hb⟩ := H N h
    refine ⟨f,hf,(metric_eq f).symm.trans hg,?_⟩
    intro p
    have h₀ := hb p
    change ‖f p - F L N p‖ + _ ≤ C * weight N p.1 ^ (-A) at h₀
    linarith only [h₀, (derivative_norms (f - F L N) p).2, norm_nonneg (f p - F L N p)]
  · intro h A hA
    obtain ⟨L,hL,C,hC,n,_,H⟩ := h A hA
    refine ⟨L,hL,C,hC,max (N₀ L) n,le_max_left ..,?_⟩
    intro N h
    obtain ⟨f,hf,hg,hb⟩ := H N ((le_max_right ..).trans h)
    refine ⟨f,hf,(metric_eq f).trans hg,?_⟩
    intro p
    exact (add_le_add le_rfl (derivative_norms (f - F L N) p).1).trans (hb p)

end CorrectionReview

open CorrectionReview

/-- The two readings of Proposition 6.1 agree by witness translation. -/
theorem agreementCorrection : Proposition61 ↔ IndependentCorrection.proposition61 := by
  constructor
  · intro h g F L₀ N₀ hn c₀ D hc hD j q hj R he hm hd hi hb
    have H : Inputs g F L₀ N₀ := ⟨hn,c₀,D,hc,hD,j,q,hj,R,he,hm,hd,hi,hb⟩
    obtain ⟨hs,hc',hd'⟩ := inputs_iff.mpr ⟨N₀,H⟩
    exact (corrected_iff hn).mpr (h g F L₀ hs hc' hd')
  · intro h g F L₀ hs hc hd
    obtain ⟨N₀,hn,c₀,D,hc₀,hD,j,q,hj,R,he,hm,hd',hi,hb⟩ :=
      inputs_iff.mp ⟨hs,hc,hd⟩
    exact (corrected_iff hn).mp (h g F L₀ N₀ hn c₀ D hc₀ hD j q hj R he hm hd' hi hb)

end Manuscript
