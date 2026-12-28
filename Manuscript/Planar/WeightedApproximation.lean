import Manuscript.Planar.PositiveJetBound
import HyperbolicPlane.GrowthProducts

/-! All quantitative conclusions of Proposition 3.1 follow from the two recursive bounds (3.7). -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles.Planar
open CollarRecursion

/-- The two estimates on recursively generated oscillatory and slow profiles in (3.7). -/
structure CoefficientGrowth (g : Geometry) (L : ℕ) : Prop where
  oscillations : ∀ j h : ℕ, ∃ C > (0:ℝ), ∀ cell i, i ∈ Finset.Icc 1 L → ∀ p : Plane,
    belongs cell p.1 → ‖mixedD j h ((coefficients (inCell g cell) L).U i) p‖ ≤ C*Real.cosh p.1^(3*i-2)
  means : ∀ j : ℕ, ∃ C > (0:ℝ), ∀ cell i, i ∈ Finset.Icc 1 L → ∀ t, belongs cell t →
    ‖iteratedDeriv j ((coefficients (inCell g cell) L).m i) t‖ ≤ C*Real.cosh t^(3*i-1)

theorem CoefficientGrowth.osc {g : Geometry} {L : ℕ} (H : CoefficientGrowth g L)
    (hg : Admissible g.seed g.speed g.c g.E) {i : ℕ} (hi : i ∈ Finset.Icc 1 L) :
    ProfileGrowth ((3*i-2:ℕ):ℤ) (fun cell => (coefficients (inCell g cell) L).U i) := by
  apply ProfileGrowth.of_mixed (fun cell => ((coefficients_regular (g := inCell g cell) hg L).osc i).smooth)
  intro j h
  obtain ⟨C,hC,hh⟩ := H.oscillations j h
  exact ⟨C,hC,by simpa only [zpow_natCast] using fun cell => hh cell i hi⟩

theorem CoefficientGrowth.slow {g : Geometry} {L : ℕ} (H : CoefficientGrowth g L)
    (hg : Admissible g.seed g.speed g.c g.E) {i : ℕ} (hi : i ∈ Finset.Icc 1 L) :
    ProfileGrowth ((3*i-1:ℕ):ℤ) (fun cell (p : Plane) => (coefficients (inCell g cell) L).m i p.1) := by
  apply ProfileGrowth.timeLift (fun cell => (coefficients_regular (g := inCell g cell) hg L).slow i)
  intro j
  obtain ⟨C,hC,hh⟩ := H.means j
  exact ⟨C,hC,by simpa only [zpow_natCast] using fun cell => hh cell i hi⟩

private theorem seed_growth (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) :
    ProfileGrowth 0 (fun _ (p : Plane) => seedY g.seed g.c p.1) := by
  apply ProfileGrowth.timeLift (fun _ => seedY_smooth _ hg.2.1 hg.2.2.1)
  intro j
  obtain ⟨C,hC,h⟩ := seedY_jets_bounded g.seed hg.2.1 hg.2.2.1 j
  exact ⟨C,hC,fun _ t _ => by simpa using h t⟩

/-- A common coarse bound a^(3i+1) for the actual coefficient of either velocity
suffices after cancellation, including the leading term and the zero extension. -/
theorem velocityTerm_growth (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L : ℕ) (hL : 1 ≤ L) (H : CoefficientGrowth g L) (axis : Fin 2) (i : ℕ) :
    ProfileGrowth (3*(i:ℤ)+1) (fun cell => velocityTerm (inCell g cell) L axis i) := by
  unfold velocityTerm
  by_cases ht : axis=0
  · by_cases hb : i < L+1
    · by_cases hi : i=0
      · subst i
        simpa [ht] using (seed_growth g hg).mono (show (0:ℤ) ≤ 1 by decide)
      · have hm : i ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
        have A := (H.slow hg hm).mono (show ((3*i-1:ℕ):ℤ) ≤ 3*(i:ℤ)+1 by omega)
        have B := ((H.osc hg hm).derivAxis 0).mono (show ((3*i-2:ℕ):ℤ) ≤ 3*(i:ℤ)+1 by omega)
        simpa only [if_pos ht,if_pos hb,if_neg hi,y,Pi.add_def] using A.add B
    · simpa [ht,hb] using ProfileGrowth.zero (E := V 4) (3*(i:ℤ)+1)
  · by_cases hb : i < L
    · by_cases hi : i=0
      · subst i
        have A := (ProfileGrowth.const (g.c • e₁)).mono (show (0:ℤ) ≤ 1 by decide)
        have B := (H.osc hg (Finset.mem_Icc.mpr ⟨le_rfl,hL⟩)).derivAxis 1
        have he (cell : Cell) (p : Plane) := (first_velocity_pairings (inCell g cell) hg L p.1 p.2).2
        simpa only [if_neg ht,if_pos hb,if_pos rfl,← he,Pi.add_def,Int.natCast_zero,
          mul_zero,zero_add] using A.add B
      · have hm : i+1 ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
        simpa only [if_neg ht,if_pos hb,if_neg hi,x] using
          ((H.osc hg hm).derivAxis 1).mono (show ((3*(i+1)-2:ℕ):ℤ) ≤ 3*(i:ℤ)+1 by omega)
    · simpa [ht,hb] using ProfileGrowth.zero (E := V 4) (3*(i:ℤ)+1)

theorem metric_coeff_growth (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L : ℕ) (hL : 1 ≤ L) (H : CoefficientGrowth g L) (r : ℕ) (hr : 0 < r) (i : Fin 3) :
    ProfileGrowth (3*(r:ℤ)+2) (fun cell p => (metricErrorPolynomial (inCell g cell) L p i).coeff r) := by
  simp only [metric_coeff_convolution _ _ _ hr]
  apply ProfileGrowth.sum
  intro m hm
  have h := Finset.mem_range.mp hm
  exact ((velocityTerm_growth g hg L hL H _ m).dot (velocityTerm_growth g hg L hL H _ (r-m))).mono (by omega)

/-- Finite sums and products of the bounded velocity coefficients supply all differentiated
tail coefficients, uniformly in r, the metric entry, the cell, and the independent angle. -/
theorem metric_tail_growth (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L : ℕ) (hL : 1 ≤ L) (H : CoefficientGrowth g L) (j h : ℕ) :
    ∃ B > (0:ℝ), ∀ cell r, r ∈ Finset.Icc L (2*L) → ∀ i (q : Plane), belongs cell q.1 →
      |mixedD j h (fun u => (metricErrorPolynomial (inCell g cell) L u i).coeff r) q| ≤
        B * Real.cosh q.1^(3*r+2) := by
  let S := Finset.Icc L (2*L)
  let I := {r // r ∈ S} × Fin 3
  have H' (k : I) := (metric_coeff_growth g hg L hL H k.1.val
    (lt_of_lt_of_le (by omega : 0 < L) (Finset.mem_Icc.mp k.1.property).1) k.2).mixed j h
  choose C hC hbound using H'
  let B := ∑ k, C k
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => (hC i).le
  refine ⟨B+1,by linarith,fun cell r hr i q hq => ?_⟩
  let k : I := (⟨r,hr⟩,i)
  have hh := hbound k cell q hq
  have hc : C k ≤ B := Finset.single_le_sum (f := C) (fun m _ => (hC m).le) (Finset.mem_univ k)
  have he : 3*(r:ℤ)+2 = ((3*r+2:ℕ):ℤ) := by push_cast; ring
  change |mixedD j h (fun u => (metricErrorPolynomial (inCell g cell) L u i).coeff r) q| ≤
    C k*Real.cosh q.1^(3*(r:ℤ)+2) at hh
  rw [he,zpow_natCast] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith : C k ≤ B+1) (by positivity))

/-- On the actual recursive family, the two profile estimates are exactly what is
needed for all six quantitative conclusions of Proposition 3.1. -/
theorem constructed_bounds_iff_coefficientGrowth (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L : ℕ) (hL : 1 ≤ L) :
    Bounds g.seed g.c (constructed g.seed g.speed g.c g.E) L ↔ CoefficientGrowth g L := by
  constructor
  · intro H
    constructor
    · intro j h
      obtain ⟨C,hC,hb⟩ := H.profiles j h
      exact ⟨C,hC,hb 1 le_rfl⟩
    · intro j
      obtain ⟨C,hC,hb⟩ := H.means j
      exact ⟨C,hC,hb 1 le_rfl⟩
  · intro H
    exact constructed_bounds_of_estimates g hg L H.oscillations H.means
      (constructed_defect_of_coefficients g hg L hL (metric_tail_growth g hg L hL H))
      (uniform_positive_jet_order L (constructed_positive_jet_of_profiles g hg L H.oscillations H.means))

end HyperbolicPlane.Profiles.Planar
