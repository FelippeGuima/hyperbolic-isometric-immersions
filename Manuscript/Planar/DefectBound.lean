import Manuscript.Planar.MetricPolynomial
import HyperbolicPlane.DefectEstimates

/-! The global defect estimate (3.8) from the high-degree profile coefficient estimates. -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles.Planar
open CollarRecursion

theorem metric_error_smooth {F : Surface} (hF : ContDiff ℝ ∞ F) (s : Seed) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (i : Fin 3) :
    ContDiff ℝ ∞ (fun p => metricEntries F p i - target s c p i) := by
  have ht : ContDiff ℝ ∞ (dt F) := (hF.fderiv_right (by simp)).clm_apply contDiff_const
  have hx : ContDiff ℝ ∞ (dx F) := (hF.fderiv_right (by simp)).clm_apply contDiff_const
  have ha : ContDiff ℝ ∞ (fun p : Plane => Real.cosh p.1) := Real.contDiff_cosh.comp contDiff_fst
  have hb : ContDiff ℝ ∞ (fun p : Plane => shearRate s c p.1) :=
    (contDiff_const.mul ((IndependentApproximation.contDiff_p hc hc1).comp contDiff_fst)).div
      (ha.pow 2) (fun p => pow_ne_zero 2 (Real.cosh_pos p.1).ne')
  fin_cases i
  · exact (ht.inner ℝ ht).sub (contDiff_const.add ((ha.pow 2).mul (hb.pow 2)))
  · exact (ht.inner ℝ hx).sub ((ha.pow 2).mul hb)
  · exact (hx.inner ℝ hx).sub (ha.pow 2)

/-- Exact mixed derivative of the global metric error on any incident closed cell. -/
theorem metric_error_tail_jet (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L N : ℕ) (hL : 1 ≤ L) (hN : 1 ≤ N) (j h : ℕ) (p : Plane) (hc : belongs g.cell p.1) (i : Fin 3) :
    let k : ℝ := N * (multiplier g.cell : ℝ)
    let q : Plane := (p.1,k*p.2)
    mixedD j h (fun u => metricEntries ((constructed g.seed g.speed g.c g.E).F L N) u i -
        target g.seed g.c u i) p =
      ∑ r ∈ Finset.Icc L (2*L), (k⁻¹^r*k^h) * mixedD j h
        (fun u => (metricErrorPolynomial g L u i).coeff r) q := by
  let F := (constructed g.seed g.speed g.c g.E).F L N
  let k : ℝ := N * (multiplier g.cell : ℝ)
  let P := fun r (u : Plane) => (metricErrorPolynomial g L u i).coeff r
  let s := Finset.Icc L (2*L)
  let f := fun r => k⁻¹^r • physicalPullback k (P r)
  have hk : 0 < k := mul_pos (by exact_mod_cast (show 0 < N by omega)) (by exact_mod_cast multiplier_pos g.cell)
  have hs (r : ℕ) (hr : r ∈ s) : ContDiff ℝ ∞ (f r) :=
    contDiff_const.smul ((metricErrorPolynomial_coeff_smooth g hg L r
      (lt_of_lt_of_le (by omega : 0 < L) (Finset.mem_Icc.mp hr).1) i).comp
      (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))
  have herr := metric_error_smooth (constructed_expansion g.seed g.speed g.c g.E hg L N).smooth g.seed hg.2.1 hg.2.2.1 i
  have he (u : Plane) (hu : belongs g.cell u.1) :
      metricEntries F u i - target g.seed g.c u i = ∑ r ∈ s, f r u := by
    simpa only [f,P,s,k,F, Pi.smul_apply, smul_eq_mul,physicalPullback,mul_comm] using
      metric_error_tail g hg L N hL hN u hu i
  rw [mixedD_eq_on_cell herr (ContDiff.sum hs) g.cell he j h p hc, mixedD_sum s f hs j h]
  apply Finset.sum_congr rfl
  intro r _
  exact congrFun (mixedD_scaledPullback hk (k⁻¹^r) (P r) j h) p

/-- Once every mixed derivative of the degree-r profile coefficient grows at most like
a^(3r+2), the global metric obeys (3.8) for all physical derivatives and every N≥1. -/
theorem constructed_defect_of_coefficients (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L : ℕ) (hL : 1 ≤ L)
    (hp : ∀ j h : ℕ, ∃ B > (0:ℝ), ∀ cell r, r ∈ Finset.Icc L (2*L) → ∀ i (q : Plane),
      belongs cell q.1 → |mixedD j h (fun u => (metricErrorPolynomial (inCell g cell) L u i).coeff r) q| ≤
        B * Real.cosh q.1^(3*r+2)) :
    ∀ j h : ℕ, ∃ C > (0:ℝ), ∀ N ≥ 1, ∀ p i,
      |mixedD j h (fun u => metricEntries ((constructed g.seed g.speed g.c g.E).F L N) u i -
        target g.seed g.c u i) p| ≤ C*(N:ℝ)^((h:ℤ)-L)*Real.cosh p.1^(8*(h:ℤ)+2-5*L) := by
  intro j h
  obtain ⟨B,hB,hbound⟩ := hp j h
  let s := Finset.Icc L (2*L)
  let C := ∑ r ∈ s, B*(4:ℝ)^r * 256^h
  refine ⟨C+1,by have : 0 ≤ C := Finset.sum_nonneg (fun r _ => by positivity); linarith,?_⟩
  intro N hN p i
  obtain ⟨cell,hc⟩ := exists_cell p.1
  let g' := inCell g cell
  let k : ℝ := N * (multiplier cell : ℝ)
  let q : Plane := (p.1,k*p.2)
  let a := Real.cosh p.1
  let v := fun r => mixedD j h (fun u => (metricErrorPolynomial g' L u i).coeff r) q
  have hk : 0 < k := mul_pos (by exact_mod_cast (show 0 < N by omega)) (by exact_mod_cast multiplier_pos cell)
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ha : 0 < a := Real.cosh_pos _
  have he := metric_error_tail_jet g' hg L N hL hN j h p hc i
  change mixedD j h (fun u => metricEntries ((constructed g.seed g.speed g.c g.E).F L N) u i -
    target g.seed g.c u i) p = ∑ r ∈ s, (k⁻¹^r*k^h)*v r at he
  rw [he]
  change |∑ r ∈ s, (k⁻¹^r*k^h)*v r| ≤ _
  let W := (N:ℝ)^((h:ℤ)-L) * a^(8*(h:ℤ)+2-5*L)
  have hw : 0 ≤ W := mul_nonneg (zpow_nonneg hn.le _) (zpow_nonneg ha.le _)
  have heach (r : ℕ) (hr : r ∈ s) : |(k⁻¹^r*k^h)*v r| ≤ (B*4^r*256^h)*W := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < k⁻¹^r*k^h)]
    calc
      _ ≤ (k⁻¹^r*k^h)*(B*a^(3*r+2)) :=
        mul_le_mul_of_nonneg_left (hbound cell r hr i q hc) (by positivity)
      _ = B*(k⁻¹^r*k^h*a^(3*r+2)) := by ring
      _ ≤ B*(4^r*256^h*(N:ℝ)^((h:ℤ)-L)*a^(8*(h:ℤ)+2-5*L)) :=
        mul_le_mul_of_nonneg_left (defect_frequency_factor (h := h) hN (Finset.mem_Icc.mp hr).1 cell hc) hB.le
      _ = _ := by dsimp only [W]; ring
  calc
    _ ≤ ∑ r ∈ s, |(k⁻¹^r*k^h)*v r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ s, (B*4^r*256^h)*W := Finset.sum_le_sum heach
    _ = C*W := by rw [← Finset.sum_mul]
    _ ≤ (C+1)*W := mul_le_mul_of_nonneg_right (by linarith) hw
    _ = _ := by dsimp [W,a]; ring

end HyperbolicPlane.Profiles.Planar
