import Manuscript.Planar.SeedWeights
import Manuscript.Planar.MetricPolynomial
import HyperbolicPlane.SeparatedJets
import HyperbolicPlane.SeedJetBounds

/-! Positive-order derivatives of the actual position in the cellwise expansion. -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles.Planar
open CollarRecursion

private abbrev ambientMap := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap

theorem position_jet_on_cell (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L N : ℕ) (hN : 1 ≤ N) (j h : ℕ) (hr : 0 < j+h) (p : Plane) (hc : belongs g.cell p.1) :
    let k : ℝ := N * (multiplier g.cell : ℝ)
    let Γ := slowCurve g.seed g.speed g.c g.E L N
    mixedD j h ((constructed g.seed g.speed g.c g.E).F L N) p = WithLp.toLp 2
      ((if h=0 then iteratedDeriv j Γ p.1 else 0) + (if j=0 ∧ h=1 then g.c • e₁ else 0) +
      ∑ i ∈ Finset.Icc 1 L, (k⁻¹^i*k^h) • mixedD j h ((coefficients g L).U i) (p.1,k*p.2)) := by
  let k : ℝ := N * (multiplier g.cell : ℝ)
  let Γ := slowCurve g.seed g.speed g.c g.E L N
  let S := Finset.Icc 1 L
  let U := (coefficients g L).U
  let f := fun i => k⁻¹^i • physicalPullback k (U i)
  let A := fun p : Plane => Γ p.1
  let B := fun p : Plane => p.2 • (g.c • e₁)
  let C := fun p => ∑ i ∈ S, f i p
  let F := (constructed g.seed g.speed g.c g.E).F L N
  have hk : 0 < k := mul_pos (by exact_mod_cast (show 0 < N by omega)) (by exact_mod_cast multiplier_pos g.cell)
  have hΓ := slowCurve_smooth g hg L N
  have hA : ContDiff ℝ ∞ A := hΓ.comp contDiff_fst
  have hB : ContDiff ℝ ∞ B := contDiff_snd.smul contDiff_const
  have hf (i : ℕ) : ContDiff ℝ ∞ (f i) := contDiff_const.smul
    (((coefficients_regular hg L).osc i).smooth.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))
  have hC : ContDiff ℝ ∞ C := ContDiff.sum fun i _ => hf i
  have hF := constructed_expansion g.seed g.speed g.c g.E hg L N
  have he (q : Plane) (hq : belongs g.cell q.1) : F q = ambientMap ((A+B+C) q) := by
    convert hF.position g.cell q hq using 1
    change WithLp.toLp 2 (Γ q.1 + q.2 • g.c • e₁ + _) = WithLp.toLp 2 (Γ q.1 + (g.c*q.2) • e₁ + _)
    rw [smul_smul,mul_comm q.2]
    rfl
  have hm := mixedD_eq_on_cell hF.smooth (ambientMap.contDiff.comp ((hA.add hB).add hC)) g.cell he j h p hc
  change mixedD j h F p = _
  rw [hm]
  change mixedD j h (fun q => ambientMap ((A+B+C) q)) p = _
  rw [mixedD_clm (f := A+B+C) ambientMap ((hA.add hB).add hC) j h, mixedD_add (f := A+B) (g := C) (hA.add hB) hC,
    mixedD_add (f := A) (g := B) hA hB, show mixedD j h C = _ from mixedD_sum S f (fun i _ => hf i) j h]
  have ha : mixedD j h A = _ := mixedD_timeLift hΓ j h
  have hb : mixedD j h B = _ := mixedD_translation (g.c • e₁) j h hr
  simp only [Pi.add_apply,ha,hb]
  rw [apply_ite (fun v : Plane → V 4 => v p),apply_ite (fun v : Plane → V 4 => v p)]
  simp only [Pi.zero_apply]
  have hterms : (∑ i ∈ S, mixedD j h (f i) p) =
      ∑ i ∈ S, (k⁻¹^i*k^h) • mixedD j h (U i) (p.1,k*p.2) :=
    Finset.sum_congr rfl fun i _ => congrFun (mixedD_scaledPullback hk (k⁻¹^i) (U i) j h) p
  rw [hterms]
  rfl

/-- All positive slow-curve jets are uniformly bounded as soon as the slow profiles
satisfy (3.7); this includes the contribution of the unperturbed seed. -/
theorem slowCurve_positive_jets (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (L : ℕ)
    (hm : ∀ j : ℕ, ∃ C > (0:ℝ), ∀ cell i, i ∈ Finset.Icc 1 L → ∀ t, belongs cell t →
      ‖iteratedDeriv j ((coefficients (inCell g cell) L).m i) t‖ ≤ C*Real.cosh t^(3*i-1))
    (n : ℕ) : ∃ B > (0:ℝ), ∀ N ≥ 1, ∀ t, ‖iteratedDeriv (n+1) (slowCurve g.seed g.speed g.c g.E L N) t‖ ≤ B := by
  obtain ⟨C,hC,hcm⟩ := hm n
  obtain ⟨D,hD,hδ⟩ := slow_jet_of_means g hg L n hC hcm
  obtain ⟨M,hM,hY⟩ := seedY_jets_bounded g.seed hg.2.1 hg.2.2.1 n
  refine ⟨D+M,add_pos hD hM,fun N hN t => ?_⟩
  let Γ := slowCurve g.seed g.speed g.c g.E L N
  let Y := seedY g.seed g.c
  have hΓ := (contDiff_infty_iff_deriv.mp (slowCurve_smooth g hg L N)).2
  have he := hδ N hN t
  change ‖iteratedDeriv n (deriv Γ - Y) t‖ ≤ _ at he
  rw [iteratedDeriv_sub (contDiff_infty.mp hΓ n).contDiffAt (contDiff_infty.mp (seedY_smooth _ hg.2.1 hg.2.2.1) n).contDiffAt] at he
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hsmall : D / N / Real.cosh t^6 ≤ D :=
    (div_le_self (div_nonneg hD.le (by positivity)) (one_le_pow₀ (Real.one_le_cosh _))).trans
      (div_le_self hD.le hn)
  rw [iteratedDeriv_succ']
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (he.trans hsmall) (hY t))

theorem position_frequency_factor {N i j h : ℕ} (hN : 1 ≤ N) (hi : 1 ≤ i)
    (cell : Cell) {t : ℝ} (ht : belongs cell t) :
    let k : ℝ := N * (multiplier cell : ℝ)
    k⁻¹^i * k^h * Real.cosh t^(3*i-2) ≤ (4:ℝ)^i * 256^h * (weight N t)^(j+h) := by
  let k : ℝ := N * (multiplier cell : ℝ)
  let a := Real.cosh t
  let W := weight N t
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have ha : 1 ≤ a := Real.one_le_cosh t
  have hk : 0 < k := mul_pos (zero_lt_one.trans_le hn) (by exact_mod_cast multiplier_pos cell)
  have hw : 1 ≤ W := one_le_mul_of_one_le_of_one_le hn (one_le_pow₀ (show 1 ≤ 2+Real.cosh t by linarith [Real.one_le_cosh t]))
  have hup : k ≤ 256*W := by
    have hh := (cell_frequency_bounds cell t ht).2
    have hp := pow_le_pow_left₀ (Real.cosh_pos t).le (by linarith : Real.cosh t ≤ 2 + Real.cosh t) 8
    dsimp [k,W,weight]; linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg N),
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg N)]
  have he := slow_frequency_factor hN hi cell ht
  have hz : k⁻¹ = inverseFrequency N cell := by simp [k,inverseFrequency]
  have hcoef : k⁻¹^i * a^(3*i-2) ≤ (4:ℝ)^i := by
    rw [hz]
    calc
      _ ≤ (inverseFrequency N cell)^i * a^(3*i-1) := by
        apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (by omega))
        unfold inverseFrequency; positivity
      _ ≤ _ := he
      _ ≤ _ := (div_le_self (by positivity) (one_le_pow₀ ha)).trans (div_le_self (by positivity) hn)
  calc
    _ = (k⁻¹^i*a^(3*i-2))*k^h := by ring
    _ ≤ 4^i*(256*W)^h := mul_le_mul hcoef (pow_le_pow_left₀ hk.le hup h) (pow_nonneg hk.le _) (by positivity)
    _ ≤ _ := by
      rw [mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (by omega)) (by positivity)

end HyperbolicPlane.Profiles.Planar
