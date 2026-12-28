import HyperbolicPlane.AnalyticCorrection
import HyperbolicPlane.Transverse
import HyperbolicPlane.ThinSeed
import HyperbolicPlane.PlaneMotion

/-! Correct near an arbitrarily thin translating surface, then undo the shear. -/
noncomputable section
open Filter
open scoped ContDiff

namespace HyperbolicPlane
open Profiles

/-- The bounds and the inverse must refer to the same family. First choose the seed,
then the twist and translation, then the truncation and finally the frequency. -/
theorem thin_coordinates {δ : ℝ} (hδ : 0 < δ) :
    ∃ F, RealizesPlane F ∧ ∀ p, |F p 2| < δ / 2 ∧ |F p 3| < δ / 2 := by
  obtain ⟨s, hs⟩ := thinSeed (show 0 < δ / 4 by positivity)
  obtain ⟨twist, c, hadm, hinv⟩ := differentialInverse s (frameChoice s)
  let E := (frameChoice s).frameAt c
  let A := constructed s twist c E
  have hexp : Approximates s twist c E A := constructed_approximates _ _ _ _ hadm
  have hB (L : ℕ) (hL : 4 ≤ L) := (hexp L (by omega)).2
  have hsm : ∀ L : ℕ, ∀ N ≥ 2, ContDiff ℝ ∞ (A.F (L+4) N) :=
    fun L N hN => ((hexp (L+4) (by omega)).1 N (by omega)).smooth
  have hdata := correctionData_of_bounds_and_inverse s c A (target_uniformStripBounds s c) hB hinv
  have hsol := analyticCorrection (target s c) (fun L N => A.F (L+4) N) hsm 0 hdata
    (realError_of_bounds hB) 2 (by norm_num)
  obtain ⟨L, C, hC, hcorr⟩ := corrected_embeddings hsol (tube s twist c E hadm)
  obtain ⟨K, hK, happrox⟩ :=
    transverse_bound ⟨s, twist, c, E, .center⟩ hadm (L+4) (by omega)
  obtain ⟨n, hn⟩ := exists_nat_gt ((C + K) / (δ / 4))
  obtain ⟨N, ⟨f, ha, he, hp, hmet, hc⟩, hN, hN'⟩ :=
    (hcorr.and ((eventually_ge_atTop 1).and (eventually_ge_atTop n))).exists
  have hnr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hnp := zero_lt_one.trans_le hnr
  have hsmall : C / (N : ℝ)^2 + K / N < δ / 4 := by
    apply lt_of_le_of_lt (add_le_add_right
      (div_le_div_of_nonneg_left hC.le hnp (le_self_pow₀ hnr (by decide : 2 ≠ 0))) _)
    rw [← add_div, div_lt_iff₀ hnp, mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < δ / 4)).mp
      (hn.trans_le (by exact_mod_cast hN'))
  have hcoord (p : Plane) (i : Fin 4) (hi : i = 2 ∨ i = 3) : |f p i| < δ / 2 := by
    let x := A.F (L+4) N p
    let y := gamma s c p.1
    have hu : |f p i - x i| ≤ C / (N : ℝ)^2 :=
      (PiLp.norm_apply_le (f p - x) i).trans (hc p)
    have hv : |x i - y i| ≤ K / N := happrox N hN p i hi
    have hy := hs c hadm.2.1 hadm.2.2.1 p.1
    have hw : |y i| < δ / 4 := by rcases hi with rfl | rfl; exact hy.1; exact hy.2
    calc
      |f p i| = |(f p i - x i) + (x i - y i) + y i| := by ring_nf
      _ ≤ C / (N : ℝ)^2 + K / N + |y i| :=
        (abs_add_le _ _).trans (add_le_add_right ((abs_add_le _ _).trans (add_le_add hu hv)) _)
      _ < δ / 2 := by linarith
  refine ⟨f ∘ unshear (paperShear c s.p₀), ?_, fun p =>
    ⟨hcoord _ 2 (.inl rfl), hcoord _ 3 (.inr rfl)⟩⟩
  exact unshear_realization _ _ (paperShear_analyticAt c s.p₀) (paperShear_hasDerivAt c s.p₀)
    f ha he hp (induces_of_metricEntries_target hmet)

/-- The thin-tube existence part of Corollary 7.1. -/
theorem thin_embedding (E : AffineSubspace ℝ Ambient) (hd : Module.finrank ℝ E.direction = 2)
    (δ : ℝ) (hδ : 0 < δ) : ∃ F, RealizesPlane F ∧ InTube E δ F := by
  obtain ⟨F, hF, hc⟩ := thin_coordinates hδ
  exact tube_of_coordinates E hd hF hc

end HyperbolicPlane
