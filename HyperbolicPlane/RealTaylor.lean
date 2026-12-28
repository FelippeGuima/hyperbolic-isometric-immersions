import HyperbolicSpace.Definitions
import HyperbolicPlane.JetRealization
import HyperbolicPlane.JetAlgebra
import HyperbolicPlane.TubeDisplacement
import HyperbolicPlane.ComplexReproduction
import HyperbolicPlane.WeightedCauchy

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The real Taylor polynomial and its remainder on the unbounded reference
plane in the argument preceding (6.6). -/
noncomputable section
open Metric Set MvPolynomial
open scoped ContDiff
namespace HyperbolicPlane.Gaussian
open JetRealization

/-- Every positive jet of order m+1 on the whole real ball bounds the
remainder after its lower jets vanish at the center. -/
theorem flat_jet_bound {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) (p : Plane)
    {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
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
    have hj (v : Plane) : DifferentiableAt ℝ J v :=
      (JetAlgebra.smooth_mixed hf.contDiffAt t x).differentiableAt (by simp)
    have hder (v : Plane) (hv : v ∈ closedBall p R) : ‖fderiv ℝ J v‖ ≤ 2*(B*(2*R)^n) := by
      apply (plane_operator_bound _).trans
      have h₁ := JetAlgebra.partial_mixed (p := v) hf.contDiffAt t x 0
      have h₂ := JetAlgebra.partial_mixed (p := v) hf.contDiffAt t x 1
      simp [partialD] at h₁ h₂
      change ‖(fderiv ℝ (mixedD t x f) v) (1,0)‖ + ‖(fderiv ℝ (mixedD t x f) v) (0,1)‖ ≤ _
      rw [h₁,h₂]
      linarith [ih (t+1) x (by omega) v hv,ih t (x+1) (by omega) v hv]
    have hh := (convex_closedBall p R).norm_image_sub_le_of_norm_fderiv_le (fun v _ => hj v) hder
      (mem_closedBall_self hR) hz
    have hdist : ‖z-p‖ ≤ R := mem_closedBall.mp hz
    rw [show J p = 0 from hzero t x (by omega),sub_zero] at hh
    apply (hh.trans (mul_le_mul_of_nonneg_left hdist (by positivity))).trans_eq
    rw [pow_succ]; ring

private theorem series_vanish {m t x : ℕ} (h : m < t+x) (c : Multi m → ℝ) (v : Plane) :
    series m c t x v = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  have ha := a.property
  by_cases ht : t ≤ a.1.1.val
  · have hx : ¬ x ≤ a.1.2.val := by omega
    simp [powerJet,hx]
  · simp [powerJet,ht]

theorem taylorPoly_degree (m : ℕ) (p : Plane) (c : Multi m → ℝ) : (taylorPoly m p c).totalDegree ≤ m := by
  apply totalDegree_finsetSum_le
  intro a _
  have hdeg (i : Fin 2) (y : ℝ) : (X i-C y : Bivariate).totalDegree ≤ 1 :=
    (totalDegree_sub ..).trans (max_le (by simp) (by simp))
  apply (totalDegree_mul ..).trans
  simp only [totalDegree_C,zero_add]
  apply (totalDegree_mul ..).trans
  apply le_trans _ a.property
  exact add_le_add ((totalDegree_pow ..).trans (by nlinarith [Nat.mul_le_mul_left a.1.1.val (hdeg 0 p.1)]))
    ((totalDegree_pow ..).trans (by nlinarith [Nat.mul_le_mul_left a.1.2.val (hdeg 1 p.2)]))

theorem taylorPoly_eval (m : ℕ) (p : Plane) (c : Multi m → ℝ) (u : Plane) :
    atPoint (taylorPoly m p c) u = series m c 0 0 (u-p) := by
  simp only [atPoint,taylorPoly,map_sum,map_mul,map_pow,map_sub,eval_X,eval_C,
    Matrix.cons_val_zero,Matrix.cons_val_one,series,powerJet,
    Nat.zero_le,if_true,Nat.sub_zero,Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem mixed_shift (f : Plane → ℝ) (hf : ContDiff ℝ ∞ f) (p : Plane) (t x : ℕ) :
    mixedD t x (fun u => f (u-p)) = fun u => mixedD t x f (u-p) := by
  have hiter (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) (i : Fin 2) (n : ℕ) :
      (partialD i)^[n] (fun u => g (u-p)) = fun u => ((partialD i)^[n] g) (u-p) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply',ih]
      funext u
      have hd := ((Profiles.contDiff_iter_partial hg i n).differentiable (by simp) (u-p)).hasFDerivAt
      have he := (hd.comp u (hasFDerivAt_sub_const (𝕜 := ℝ) p)).fderiv
      exact congrArg (fun A : Plane →L[ℝ] ℝ => A (if i=0 then (1,0) else (0,1))) he
  simp only [mixedD,hiter f hf 1 x,hiter _ (Profiles.contDiff_iter_partial hf 1 x) 0 t]

theorem taylorPoly_mixed (m : ℕ) (p : Plane) (c : Multi m → ℝ) (t x : ℕ) (u : Plane) :
    mixedD t x (atPoint (taylorPoly m p c)) u = series m c t x (u-p) := by
  rw [show atPoint (taylorPoly m p c) = _ from funext (taylorPoly_eval m p c),
      mixed_shift _ (series_smooth m c 0 0) p, mixed_series]
  simp

/-- Taylor's remainder with an explicit uniform constant for the plane sup norm.
The lower derivatives agree exactly with those of the given function at p. -/
theorem real_taylor_ball {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) (p u : Plane)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t x, t+x = m+1 → ∀ z ∈ closedBall p ‖u-p‖, ‖mixedD t x f z‖ ≤ B) :
    ‖f u - atPoint (taylorPoly m p (taylorCoefficients m f p)) u‖ ≤ B*(2*‖u-p‖)^(m+1) := by
  let c := taylorCoefficients m f p
  let T := atPoint (taylorPoly m p c)
  have hT : ContDiff ℝ ∞ T := by
    rw [show T = _ from funext (taylorPoly_eval m p c)]
    exact (series_smooth m c 0 0).comp (contDiff_id.sub contDiff_const)
  let g := f-T
  have hg : ContDiff ℝ ∞ g := hf.sub hT
  have hmix (t x : ℕ) (v : Plane) : mixedD t x g v = mixedD t x f v - series m c t x (v-p) := by
    have he := Profiles.mixedD_add hg hT t x
    rw [show g+T=f by dsimp [g]; abel] at he
    have he' := congrFun he v
    simp only [Pi.add_apply] at he'
    rw [← taylorPoly_mixed]; linarith
  have hz (t x : ℕ) (ht : t+x < m+1) : mixedD t x g p = 0 := by
    let a : Multi m := ⟨(⟨t,by omega⟩,⟨x,by omega⟩),by simpa using (show t+x ≤ m by omega)⟩
    have he := series_jet (K := ℝ) m c a
    rw [mixed_series] at he
    simp only [Nat.zero_add] at he
    rw [hmix,sub_self,show series m c t x 0 = mixedD t x f p from he,sub_self]
  have hh (t x : ℕ) (ht : t+x=m+1) (z : Plane) (hz : z ∈ closedBall p ‖u-p‖) : ‖mixedD t x g z‖ ≤ B := by
    rw [hmix,series_vanish (by omega),sub_zero]
    exact h t x ht z hz
  exact flat_jet_bound hg (m+1) p (norm_nonneg _) hB hz hh (m+1) 0 0 (by omega) u (by rw [mem_closedBall,dist_eq_norm])

end HyperbolicPlane.Gaussian
