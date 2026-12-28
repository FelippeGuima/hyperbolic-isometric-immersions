import HyperbolicPlane.Transport
import HyperbolicPlane.Seed
import HyperbolicPlane.Chart
import HyperbolicPlane.Estimates
import HyperbolicPlane.Strip
import HyperbolicPlane.PhysicalScaling
import HyperbolicPlane.ConstructedExpansion

noncomputable section
open scoped ContDiff
namespace HyperbolicPlane
open Profiles

/-- The analytic estimate on the specified metric alone from the beginning of §7. -/
def UniformStripBounds (g : Tensor) : Prop :=
  ∃ (ρ : ℝ) (_ : 0 < ρ) (G : ℂ × ℂ → SymEntries ℂ),
    AnalyticOnNhd ℂ G (complexStrip ρ) ∧
    (∀ (p : Plane) k, G ((p.1 : ℂ), (p.2 : ℂ)) k = (g p k : ℂ)) ∧
    ∃ c₀ ≥ (0 : ℝ), ∃ C : ℕ → ℝ, (∀ r, 0 < C r) ∧
      ∀ N : ℕ, 2 ≤ N → ∀ t x : ℕ, ∀ z ∈ complexStrip ρ, ∀ k,
        ‖mixedD t x (fun u => G u k) z‖ ≤ C (t+x) * weight N z.1.re ^ ((t+x : ℕ) + c₀)

theorem correctionData_of_bounds_and_inverse (s : Seed) (c : ℝ) (B : Approximation)
    (hstrip : UniformStripBounds (target s c)) (hb : ∀ L ≥ 4, Bounds s c B L)
    (hinv : HasUniformInverse B.F) : CorrectionData (target s c) (fun L N => B.F (L+4) N) 0 := by
  obtain ⟨ρ, hρ, G, ha, hre, c₀, hc₀, Cg, hCg, hG⟩ := hstrip
  obtain ⟨q, j, hj, R, hR, D, hD, hbound⟩ := hinv
  refine ⟨ρ, hρ, G, ha, hre, c₀, D, hc₀, hD, q, j, hj, R, hR, Cg, hCg, ?_⟩
  intro L _
  obtain ⟨cL, hcL, n, hn⟩ := hbound (L+4) (by omega)
  obtain ⟨CF, hCF, hF⟩ := positiveJets_of_bounds L (hb (L+4) (by omega)) hc₀
  exact ⟨CF, hCF, cL, hcL, max 2 n, le_max_left .., fun N hN =>
    ⟨hn N (by omega), hG N (by omega), hF N (by omega)⟩⟩

/-- Composition of §7 from the named input obligations. Keeping the concrete approximation
witness here prevents an existential from being unpacked twice with unrelated families. -/
theorem main_of_paper_steps (s : Seed) (frames : FrameChoice s)
    (happrox : ∀ twist c E, Admissible s twist c E →
      Approximates s twist c E (constructed s twist c E))
    (htube : TubeStatement) (hinverse : InverseStatement) (hcorr : CorrectionStatement) :
    MainStatement := by
  obtain ⟨twist, c, hadm, hinv⟩ := hinverse s frames
  let E := frames.frameAt c
  let A := constructed s twist c E
  have hexp : Approximates s twist c E A := happrox twist c E hadm
  have hB (L : ℕ) (hL : 4 ≤ L) := (hexp L (by omega)).2
  have hsm : ∀ L : ℕ, ∀ N ≥ 2, ContDiff ℝ ∞ (A.F (L+4) N) :=
    fun L N hN => ((hexp (L+4) (by omega)).1 N (by omega)).smooth
  have hdata := correctionData_of_bounds_and_inverse s c A (target_uniformStripBounds s c) hB hinv
  have hsol := hcorr (target s c) (fun L N => A.F (L+4) N) hsm 0 hdata
    (realError_of_bounds hB) 2 (by norm_num)
  obtain ⟨f, ha, he, hp, hmetric⟩ := exists_embedding_of_correction_tube hsol (htube s twist c E hadm)
  exact mainStatement_of_paperShear c s.p₀ f ha he hp (induces_of_metricEntries_target hmetric)

end HyperbolicPlane

namespace HyperbolicPlane.Profiles

theorem approximation_of_construction
    (h : ∀ s twist c E, Admissible s twist c E →
      Approximates s twist c E (constructed s twist c E)) : ApproximationStatement :=
  fun s twist c E hadm => ⟨constructed s twist c E, h s twist c E hadm⟩

end HyperbolicPlane.Profiles

namespace HyperbolicPlane

/-- The remaining manuscript inputs, with the seed and global frame already supplied. -/
theorem main_of_construction_tube_inverse_correction
    (happrox : ∀ twist c E, Profiles.Admissible Profiles.exampleSeed twist c E →
      Profiles.Approximates Profiles.exampleSeed twist c E (Profiles.constructed Profiles.exampleSeed twist c E))
    (htube : Profiles.TubeStatement) (hinverse : Profiles.InverseStatement)
    (hcorr : CorrectionStatement) : MainStatement :=
  main_of_paper_steps Profiles.exampleSeed (Profiles.frameChoice _) happrox htube hinverse hcorr

end HyperbolicPlane

namespace HyperbolicPlane.Profiles

/-- The two geometric inputs are proved for the same twist and translation.
That single witness provides both of the manuscript's conclusions. -/
theorem inverse_and_finiteType_of_geometry (s : Seed) (frames : FrameChoice s)
    (hg : WithParameters s frames (fun F => FastDeterminantBounds F ∧ FiniteTypeConclusion F)) :
    WithParameters s frames (fun F => HasUniformInverse F ∧ FiniteTypeConclusion F) := by
  obtain ⟨twist,c,hadm,hdet,htype⟩ := hg
  refine ⟨twist,c,hadm,uniformInverse_of_fastBounds ?_ hdet htype,htype⟩
  exact fun L _ N _ => (constructed_expansion s twist c _ hadm L N).smooth

end HyperbolicPlane.Profiles
