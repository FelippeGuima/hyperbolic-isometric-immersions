import Manuscript.Annulus.FlatJoin
import Manuscript.Lemma91

/-! Evaluation of the prescribed collars and verification of the two
boundary curves in the special case of Remark 10.2. -/
noncomputable section
open scoped ContDiff Real
open HyperbolicSpace.Annulus HyperbolicSpace.Ribbon
namespace Manuscript
namespace Annular

/-- Translation in four-space preserves the unit speed and nonzero
curvature established for the angular family in §9. -/
theorem regular_translate (l : ℝ) (b : Vec) :
    regularLoop (fun s => join4 (gamma l s) 0 + b) := by
  have hd : deriv (fun s => join4 (gamma l s) 0 + b) = fun s => join4 (tangent l s) 0 := by
    funext s
    rw [deriv_add_const]
    exact (hasDerivAt_join4 (hasDerivAt_gamma l s) (hasDerivAt_const s (0:ℝ))).deriv
  have hd' (s : ℝ) : deriv (fun t => join4 (tangent l t) 0) s = join4 (accel l s) 0 :=
    (hasDerivAt_join4 (hasDerivAt_tangent l s) (hasDerivAt_const s (0:ℝ))).deriv
  refine ⟨(contDiff_join4 (smooth_slice contDiff_gamma l) contDiff_const).add contDiff_const,
    fun s => ?_, fun s => ?_⟩
  · simp only [gamma_periodic l s]
  · rw [hd,hd',join4_dot,unit_speed]
    refine ⟨by simp,fun e => ?_⟩
    have ha : 1 ≤ join4 (accel l s) 0 ⬝ᵥ join4 (accel l s) 0 := by
      simpa [join4_dot] using one_le_accel_sq l s
    norm_num [e] at ha

theorem first_regular (δ : ℝ) : regularLoop (firstLoop δ) := by
  have he : firstLoop δ = fun s => join4 (gamma 0 s) 0 + ![0,0,δ,0] := by
    funext s i
    fin_cases i <;> simp [firstLoop,gamma_zero,join4]
  rw [he]
  exact regular_translate _ _

theorem last_regular (δ : ℝ) : regularLoop (lastLoop δ) := by
  have he : lastLoop δ = fun s => join4 (gamma (π/2) s) 0 + ![0,0,-δ,0] := by
    funext s i
    fin_cases i <;> simp [lastLoop,gamma_pi_div_two,join4]
  rw [he]
  exact regular_translate _ _

theorem ends_at_period {δ : ℝ} (hδ : 0 < δ) (M : ℕ) (s : ℝ) :
    firstEnd δ 0 s = firstLoop δ s ∧ lastEnd δ (M * (2 * π * δ)) s = lastLoop δ s := by
  simp only [firstEnd,lastEnd,(h_periodic hδ).nat_mul_eq,(z_periodic hδ).nat_mul_eq]
  simp [h,z,firstLoop,lastLoop]

theorem boundary_loops {δ : ℝ} {M : ℕ} {J : Surface} (hδ : 0 < δ)
    (he : matchesEnds δ (M * (2 * π * δ)) J) (s : ℝ) :
    J (0,s) = firstLoop δ s ∧ J (M * (2 * π * δ),s) = lastLoop δ s := by
  obtain ⟨r,hr,hrT,hL,hR⟩ := he
  have hT := (hr.trans hrT).le
  obtain ⟨h₁,h₃⟩ := ends_at_period hδ M s
  exact ⟨(hL 0 ⟨le_rfl,hT⟩ hr s).trans h₁,
    (hR _ ⟨hT,le_rfl⟩ (sub_lt_self _ hr) s).trans h₃⟩

end Annular
open Annular

/-- The parameter on both boundary circles is unchanged. -/
theorem cylinder_of_flatJoin : Lemma101 → Remark102 := by
  intro H v₀ hw δ hδ hsmall
  obtain ⟨M,hM,J,hp,_,hf,_,he⟩ := H v₀ hw δ hδ hsmall
  exact ⟨first_regular δ,last_regular δ,M * (2 * π * δ),by positivity,
    J,hp,hf,boundary_loops hδ he⟩

end Manuscript
