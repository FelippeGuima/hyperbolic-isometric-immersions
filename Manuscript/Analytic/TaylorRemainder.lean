import HyperbolicPlane.InitialJets

/-! §6. Taylor remainders on complex bidisks in terms of the ordered mixed derivatives. -/

noncomputable section
open Metric Set Filter
open scoped ContDiff Topology
namespace HyperbolicPlane.Gaussian
open JetRealization
open private complex_mixed_difference from HyperbolicPlane.InitialJets
open private partial_analytic from HyperbolicPlane.RealRestriction
open private powerJet_norm from HyperbolicPlane.TaylorJetBounds

private theorem bidisk_operator_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : ℂ × ℂ →L[ℂ] E) : ‖A‖ ≤ ‖A (1,0)‖ + ‖A (0,1)‖ := by
  apply A.opNorm_le_bound (by positivity)
  intro v
  have hv : v = v.1 • ((1,0) : ℂ × ℂ) + v.2 • ((0,1) : ℂ × ℂ) := by ext <;> simp
  calc
    ‖A v‖ = ‖v.1 • A (1,0) + v.2 • A (0,1)‖ := by conv_lhs => rw [hv,map_add,map_smul,map_smul]
    _ ≤ ‖v.1‖ * ‖A (1,0)‖ + ‖v.2‖ * ‖A (0,1)‖ := by simpa only [norm_smul] using norm_add_le (v.1 • A (1,0)) (v.2 • A (0,1))
    _ ≤ _ := by rw [add_mul]; nlinarith only [mul_le_mul_of_nonneg_right (norm_fst_le v) (norm_nonneg (A (1,0))),
                                            mul_le_mul_of_nonneg_right (norm_snd_le v) (norm_nonneg (A (0,1)))]

private theorem commute_coordinate {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hf : AnalyticAt ℂ f z) (t x : ℕ) :
    partialD 1 (mixedD t x f) z = mixedD t (x+1) f z := by
  induction t generalizing z with
  | zero => simp [mixedD, Function.iterate_succ_apply']
  | succ t ih =>
    have hs := mixedD_analyticAt hf t x
    have commute : partialD 1 (partialD 0 (mixedD t x f)) z =
        partialD 0 (partialD 1 (mixedD t x f)) z := by
      have hd := hs.fderiv.differentiableAt
      have hSym := (hs.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)
      unfold partialD
      simp only [fderiv_clm_apply hd (differentiableAt_const _), fderiv_const_apply,
        ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
      exact hSym _ _
    have heq : partialD 1 (mixedD t x f) =ᶠ[𝓝 z] mixedD t (x+1) f :=
      hf.eventually_analyticAt.mono fun _ h => ih h
    have e : partialD 0 (partialD 1 (mixedD t x f)) z = partialD 0 (mixedD t (x+1) f) z :=
      congrArg (fun L : (ℂ × ℂ) →L[ℂ] ℂ => L (if (0:Fin 2) = 0 then (1,0) else (0,1))) heq.fderiv_eq
    simpa only [mixedD,Function.iterate_succ_apply'] using commute.trans e

/-- Iterated mean value on the complex bidisk, using its sup norm. -/
theorem complex_flat_bound {f : ℂ × ℂ → ℂ} (m : ℕ) (p : ℂ × ℂ)
    {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hf : AnalyticOnNhd ℂ f (closedBall p R))
    (hzero : ∀ t x, t+x < m → mixedD t x f p = 0)
    (hhigh : ∀ t x, t+x = m → ∀ z ∈ closedBall p R, ‖mixedD t x f z‖ ≤ B) :
    ∀ n t x, t+x+n=m → ∀ z ∈ closedBall p R, ‖mixedD t x f z‖ ≤ B*(2*R)^n := by
  intro n
  induction n with
  | zero =>
    intro t x h z hz
    simpa using hhigh t x (by omega) z hz
  | succ n ih =>
    intro t x h z hz
    let J := mixedD t x f
    have hj (v : ℂ × ℂ) (hv : v ∈ closedBall p R) : DifferentiableAt ℂ J v :=
      (mixedD_analyticAt (hf v hv) t x).differentiableAt
    have hder (v : ℂ × ℂ) (hv : v ∈ closedBall p R) : ‖fderiv ℂ J v‖ ≤ 2*(B*(2*R)^n) := by
      apply (bidisk_operator_bound _).trans
      have h₁ : partialD 0 J v = mixedD (t+1) x f v := by
        simp only [J,mixedD,Function.iterate_succ_apply']
      have h₂ : partialD 1 J v = mixedD t (x+1) f v := commute_coordinate (hf v hv) t x
      change ‖partialD 0 J v‖ + ‖partialD 1 J v‖ ≤ _
      rw [h₁,h₂]
      linarith [ih (t+1) x (by omega) v hv,ih t (x+1) (by omega) v hv]
    have hh := (convex_closedBall p R).norm_image_sub_le_of_norm_fderiv_le hj hder
      (mem_closedBall_self hR) hz
    have hdist : ‖z-p‖ ≤ R := mem_closedBall.mp hz
    rw [show J p = 0 from hzero t x (by omega),sub_zero] at hh
    apply (hh.trans (mul_le_mul_of_nonneg_left hdist (by positivity))).trans_eq
    rw [pow_succ]; ring

theorem taylorPoly_complex_vanish {m t x : ℕ} (h : m < t+x) (p : Plane) (c : Multi m → ℝ)
    (z : ℂ × ℂ) : mixedD t x (atComplexPoint (taylorPoly m p c)) z = 0 := by
  rw [taylorPoly_complex_mixed]
  apply Finset.sum_eq_zero
  intro a _
  have ha := a.property
  by_cases ht : t ≤ a.1.1.val
  · have hx : ¬ x ≤ a.1.2.val := by omega
    simp [powerJet,hx]
  · simp [powerJet,ht]

/-- The complex Taylor estimate for a holomorphic extension of a real function. -/
theorem complex_taylor_remainder {f : ℂ × ℂ → ℂ} {F : Plane → ℝ} (m : ℕ) (hm : 1 ≤ m) (p : Plane)
    {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hf : AnalyticOnNhd ℂ f (closedBall (realPlaneInclusion p) R))
    (hreal : ∀ v, AnalyticAt ℂ f (realPlaneInclusion v))
    (htrace : ∀ v, (F v : ℂ) = f (realPlaneInclusion v))
    (hhigh : ∀ t x, t+x = m → ∀ z ∈ closedBall (realPlaneInclusion p) R,
      ‖mixedD t x f z‖ ≤ B) :
    ∀ z ∈ closedBall (realPlaneInclusion p) R,
      ‖f z - atComplexPoint (taylorPoly (m-1) p (taylorCoefficients (m-1) F p)) z‖ ≤ B*(2*R)^m := by
  let T := taylorPoly (m-1) p (taylorCoefficients (m-1) F p)
  let h := fun z => f z - atComplexPoint T z
  have ha : AnalyticOnNhd ℂ h (closedBall (realPlaneInclusion p) R) :=
    fun z hz => (hf z hz).sub (atComplexPoint_analytic _ _)
  have hlo (t x : ℕ) (htx : t+x < m) : mixedD t x h (realPlaneInclusion p) = 0 := by
    unfold h T
    rw [complex_mixed_difference (hreal p) (atComplexPoint_analytic _ _),
      taylorPoly_complex_center _ _ _ _ _ (by omega), mixedD_real_trace t x hreal htrace,sub_self]
  have hhi (t x : ℕ) (htx : t+x = m) (z : ℂ × ℂ) (hz : z ∈ closedBall (realPlaneInclusion p) R) :
      ‖mixedD t x h z‖ ≤ B := by
    unfold h T
    rw [complex_mixed_difference (hf _ hz) (atComplexPoint_analytic _ _),
      taylorPoly_complex_vanish (by omega),sub_zero]
    exact hhigh t x htx z hz
  exact complex_flat_bound m _ hR hB ha hlo hhi m 0 0 (by omega)

/-- A quantitative bound for the entire polynomial contributed by the small real jets. -/
theorem taylorPoly_complex_small (m : ℕ) (p : Plane) (c : Multi m → ℝ) {B : ℝ}
    (hc : ∀ a, ‖c a‖ ≤ B) (z : ℂ × ℂ) (hz : ‖z-realPlaneInclusion p‖ ≤ 1) :
    ‖atComplexPoint (taylorPoly m p c) z‖ ≤ Fintype.card (Multi m) * B := by
  let v := z-realPlaneInclusion p
  change ‖mixedD 0 0 (atComplexPoint (taylorPoly m p c)) z‖ ≤ _
  rw [taylorPoly_complex_mixed,series]
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum (g := fun _ => B) (fun a _ => ?_)).trans_eq ?_
  · have h1 (u : ℂ) (hu : ‖u‖ ≤ 1) (n : ℕ) : ‖powerJet n 0 u‖ ≤ 1 :=
      (powerJet_norm (Nat.zero_le n)).trans (pow_le_one₀ (norm_nonneg _) hu)
    rw [norm_smul,norm_mul,Complex.norm_real]
    apply (mul_le_of_le_one_left (norm_nonneg _) _).trans (hc a)
    exact mul_le_one₀ (h1 v.1 ((norm_fst_le _).trans hz) _) (norm_nonneg _)
      (h1 v.2 ((norm_snd_le _).trans hz) _)
  · simp

end HyperbolicPlane.Gaussian
