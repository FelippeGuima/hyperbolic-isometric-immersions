import HyperbolicPlane.TubeChart
import HyperbolicPlane.TubeWeights

/-! Quantitative nondegeneracy of the actual tube derivative on its variable-width domain. -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles

def tubeDomain (δ : ℝ) : Set (V 4) :=
  {p | |p 2| < δ/(1+(p 0)^2) ∧ |p 3| < δ/(1+(p 0)^2)}

private theorem frame_first_bound (s : Seed) {c : ℝ} {E : Frame} (hc : 0 < c) (hf : ParallelFrame s c E) :
    ∃ M > (0:ℝ), ∀ t i, ‖deriv (fun u => E u i) t‖ ≤ M := by
  have h (i : Fin 2) : ∃ C > (0:ℝ), ∀ t, ‖deriv (fun u => E u i) t‖ ≤ C := by
    obtain ⟨C,hC,H⟩ := (parallel_frame_growth s hc hf i).mixed 1 0
    refine ⟨C,hC,fun t => ?_⟩
    have he := H (cellAt t) (t,0) (cellAt_spec t)
    rw [mixedD_timeLift (hf.1 i) 1 0] at he
    simpa using he
  choose C hC H using h
  exact ⟨∑ i, C i,Finset.sum_pos (fun i _ => hC i) Finset.univ_nonempty,fun t i =>
    (H i t).trans (Finset.single_le_sum (f := C) (fun j _ => (hC j).le) (Finset.mem_univ i))⟩

private theorem tube_slow_velocity (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L : ℕ) (hL : 2 ≤ L) : ∃ K > (0:ℝ), ∀ N ≥ 1, ∀ t,
    (1+t^2)*‖deriv (slowCurve g.seed g.speed g.c g.E L N) t - seedY g.seed g.c t‖ ≤ K/N := by
  obtain ⟨C,hC,H⟩ := ((constructed_approximates _ _ _ _ hg L hL).2.slowJet 0)
  obtain ⟨D,hD,h⟩ := tube_polynomial_weight 1
  refine ⟨D*C,mul_pos hD hC,fun N hN t => ?_⟩
  have ht : 1+t^2 ≤ D*Real.cosh t^6 := by
    have hh := h t
    rw [pow_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ (Real.one_le_cosh t) (by decide : 1 ≤ 6)) hD.le)
  have he := H N hN t
  change ‖deriv (slowCurve g.seed g.speed g.c g.E L N) t - seedY g.seed g.c t‖ ≤ _ at he
  calc
    _ ≤ (D*Real.cosh t^6)*(C/N/Real.cosh t^6) :=
      mul_le_mul ht he (norm_nonneg _) (by positivity)
    _ = _ := by field_simp [(Real.cosh_pos t).ne']

private theorem tube_perturbation (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (L N : ℕ)
    {δ K M : ℝ} (p : V 4) (hp : p ∈ tubeDomain δ)
    (hK : (1+(p 0)^2)*‖deriv (slowCurve g.seed g.speed g.c g.E L N) (p 0)-seedY g.seed g.c (p 0)‖ ≤ K)
    (hM : ∀ i, ‖deriv (fun u => g.E u i) (p 0)‖ ≤ M) (v : V 4) :
    (1+(p 0)^2)*‖fderiv ℝ (tubeChart g L N) p v - tubeColumns g.seed g.c g.E (p 0) v‖ ≤
      (K+2*δ*M)*‖v‖ := by
  let m := 1+(p 0)^2
  have hm : 0 < m := by dsimp [m]; positivity
  let Y := deriv (slowCurve g.seed g.speed g.c g.E L N) (p 0)-seedY g.seed g.c (p 0)
  let T := fun i => deriv (fun u => g.E u i) (p 0)
  have hterm (k : Fin 4) (i : Fin 2) (hk : |p k| < δ/m) : m*‖p k • T i‖ ≤ δ*M := by
    rw [norm_smul,← mul_assoc]
    exact mul_le_mul (by rw [mul_comm]; exact (lt_div_iff₀ hm).mp hk |>.le) (hM i)
      (norm_nonneg _) (by linarith [(lt_div_iff₀ hm).mp hk,mul_nonneg (abs_nonneg (p k)) hm.le])
  have hsum := (norm_add_le (Y + p 2 • T 0) (p 3 • T 1)).trans
    (add_le_add_right (norm_add_le Y (p 2 • T 0)) _)
  have hh := mul_le_mul_of_nonneg_left hsum hm.le
  rw [mul_add,mul_add] at hh
  have hb : m*‖Y + p 2 • T 0 + p 3 • T 1‖ ≤ K+2*δ*M := by
    change m*‖Y‖ ≤ K at hK
    linarith [hterm 2 0 hp.1,hterm 3 1 hp.2]
  rw [tubeChart_derivative g hg,add_sub_cancel_left,norm_smul]
  calc
    _ = (m*‖Y + p 2 • T 0 + p 3 • T 1‖)*‖v 0‖ := by dsimp [m,Y,T]; ring
    _ ≤ _ := mul_le_mul hb (norm_le_pi_norm v 0) (norm_nonneg _) ((mul_nonneg hm.le (norm_nonneg _)).trans hb)

/-- Uniform conorm of the derivative on the full tube after choosing its thickness,
then the truncation and finally the frequency threshold as in Proposition 4.1. -/
theorem tubeChart_conorm (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) :
    ∃ δ > (0:ℝ), ∃ B > (0:ℝ), ∀ L ≥ 2, ∃ N₀ ≥ 1, ∀ N ≥ N₀, ∀ p ∈ tubeDomain δ, ∀ v : V 4,
      ‖v‖ ≤ B*(1+(p 0)^2)*‖fderiv ℝ (tubeChart g L N) p v‖ := by
  obtain ⟨B,hB,hbase⟩ := tubeColumns_lower g.seed hg.2.1 hg.2.2.2.1
  obtain ⟨M,hM,hframe⟩ := frame_first_bound g.seed hg.2.1 hg.2.2.2.1
  let δ := (8*B*M)⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,2*B,by positivity,fun L hL => ?_⟩
  obtain ⟨K,hK,hslow⟩ := tube_slow_velocity g hg L hL
  obtain ⟨n,hn⟩ := exists_nat_gt (4*B*K)
  refine ⟨n+1,by omega,fun N hN p hp v => ?_⟩
  have hN' : 1 ≤ N := by omega
  have hn' : (0:ℝ) < N := by exact_mod_cast (zero_lt_one.trans_le hN')
  have hnN : (n:ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
  have hc : B*(K/N+2*δ*M) ≤ 1/2 := by
    have he : B*(2*δ*M) = 1/4 := by dsimp [δ]; field_simp [hB.ne',hM.ne']; ring
    rw [mul_add,he]
    have hl : B*K/N ≤ 1/4 := (div_le_iff₀ hn').mpr (by linarith)
    linarith only [hl,mul_div_assoc B K (N:ℝ)]
  let m := 1+(p 0)^2
  let Z := fderiv ℝ (tubeChart g L N) p v
  let X := tubeColumns g.seed g.c g.E (p 0) v
  have hbase' : ‖v‖ ≤ B*m*‖X‖ := hbase (p 0) v
  have he := tube_perturbation g hg L N p hp (hslow N hN' (p 0)) (hframe (p 0)) v
  change m*‖Z-X‖ ≤ (K/N+2*δ*M)*‖v‖ at he
  have hdist : ‖X‖ ≤ ‖Z-X‖ + ‖Z‖ := by simpa only [norm_sub_rev Z X] using norm_le_norm_sub_add X Z
  have hm : 0 ≤ B*m := by dsimp [m]; positivity
  have hh := mul_le_mul_of_nonneg_left hdist hm
  have hx := mul_le_mul_of_nonneg_left he hB.le
  have hz := mul_le_mul_of_nonneg_right hc (norm_nonneg v)
  change ‖v‖ ≤ 2*B*m*‖Z‖
  linarith only [hbase',hh,hx,hz]

end HyperbolicPlane.Profiles
