import HyperbolicPlane.TubeDisplacement
import HyperbolicPlane.TubeChartBounds

/-! The leading surface Z lies in the central quarter of the tube and has |dZ| = O(cosh t). -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles

def tubeBase (g : Geometry) (L N : ℕ) (p : Plane) : V 4 :=
  slowCurve g.seed g.speed g.c g.E L N p.1 + p.2 • (g.c • e₁) + firstWave g N p

theorem tubeBase_chart (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (L N : ℕ) (p : Plane) :
    tubeBase g L N p = tubeChart g L N (tubeParameter g L N p) := by
  rw [tubeChart_parameter g hg,tubeBase,firstWave_eq g L,smul_smul,mul_comm p.2]

theorem tubeBase_smooth (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (L N : ℕ) :
    ContDiff ℝ ∞ (tubeBase g L N) :=
  (((slowCurve_smooth g hg L N).comp contDiff_fst).add (contDiff_snd.smul contDiff_const)).add
    (oscillationTail_smooth g hg 1 N 1)

theorem tubeParameter_mem (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n ≥ 1, ∀ N ≥ n, ∀ L p, tubeParameter g L N p ∈ tubeDomain (δ/4) := by
  obtain ⟨K,hK,H⟩ := firstWave_bounds g hg
  obtain ⟨M,hM,h⟩ := tube_polynomial_weight 1
  obtain ⟨n,hn⟩ := exists_nat_gt (16*K*M/δ)
  refine ⟨n+1,by omega,fun N hN L p => ?_⟩
  let a := Real.cosh p.1
  let m := 1+p.1^2
  have ha : 0 < a := Real.cosh_pos _
  have hm : 0 < m := by dsimp [m]; positivity
  have hb : m ≤ M*a := by simpa [m,a] using h p.1
  have hN' : 1 ≤ N := by omega
  have hn' : (0:ℝ) < N := by exact_mod_cast (zero_lt_one.trans_le hN')
  have hnN : (n:ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
  have hNK : 16*K*M < δ*N := by linarith [(div_lt_iff₀ hδ).mp hn, mul_le_mul_of_nonneg_left hnN hδ.le]
  have hi (i : Fin 2) : |firstDisplacement g L N p i| < (δ/4)/m := by
    have hE : ‖g.E p.1 i‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      (frame_component_bound hg.2.2.2.1 p.1 i)
    have hw := (H N hN' p).1
    have hd := dot_norm_bound (g.E p.1 i) (firstWave g N p)
    change ‖dot (g.E p.1 i) (CollarRecursion.gluedTerm g L N 1 p).2‖ < _
    rw [← firstWave_eq g L]
    apply hd.trans_lt
    have hbound : 4*‖g.E p.1 i‖*‖firstWave g N p‖ ≤ 4*(K/N/a) := by
      nlinarith only [mul_le_mul_of_nonneg_right hE (norm_nonneg (firstWave g N p)),hw]
    apply hbound.trans_lt ((lt_div_iff₀ hm).mpr ?_)
    calc
      4*(K/N/a)*m ≤ 4*(K/N/a)*(M*a) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 4*K*M/N := by field_simp
      _ < δ/4 := (div_lt_iff₀ hn').mpr (by linarith)
  exact ⟨hi 0,hi 1⟩

theorem tubeBase_derivative_bound (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) :
    ∃ D > (0:ℝ), ∀ L ≥ 2, ∃ n ≥ 1, ∀ N ≥ n, ∀ p : Plane,
      ‖fderiv ℝ (tubeBase g L N) p‖ ≤ D*Real.cosh p.1 := by
  obtain ⟨K,hK,H⟩ := firstWave_bounds g hg
  obtain ⟨A,hA,h⟩ := slow_velocity_jet_bound g hg 0
  let T := (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (g.c • e₁)
  refine ⟨A+‖T‖+K,by positivity,fun L hL => ?_⟩
  obtain ⟨n,hn,hs⟩ := h L hL
  refine ⟨n,hn,fun N hN p => ?_⟩
  let Γ := slowCurve g.seed g.speed g.c g.E L N
  let P := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hd := (slowCurve_smooth g hg L N).differentiable (by simp) p.1
  have hm := (hd.hasFDerivAt.comp p P.hasFDerivAt).add T.hasFDerivAt
  have hw := (oscillationTail_smooth g hg 1 N 1).differentiable (by simp) p
  have he : HasFDerivAt (tubeBase g L N)
      (((fderiv ℝ Γ p.1).comp P + T) + fderiv ℝ (firstWave g N) p) p := hm.add hw.hasFDerivAt
  rw [he.fderiv]
  have hΓ : ‖fderiv ℝ Γ p.1‖ ≤ A := by simpa [← norm_deriv_eq_norm_fderiv] using hs N hN p.1
  have hp := ((fderiv ℝ Γ p.1).opNorm_comp_le P).trans (mul_le_mul hΓ (ContinuousLinearMap.norm_fst_le ..)
    (norm_nonneg _) hA.le)
  have he' := (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add_right hp ‖T‖))
    (H N (hn.trans hN) p).2)
  calc
    _ ≤ _ := he'
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left (Real.one_le_cosh p.1) (add_nonneg hA.le (norm_nonneg T))]

end HyperbolicPlane.Profiles
