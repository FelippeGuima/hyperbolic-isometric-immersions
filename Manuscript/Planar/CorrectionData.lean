import Manuscript.Planar.Strip
import Manuscript.Correction

/-! Section 7. Transfer the estimates without changing the truncation index L. -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles.Planar

private theorem iteratedPartialD_neg (axis : Fin 2) (k : ℕ) (f : Plane → ℝ) :
    (partialD axis)^[k] (-f) = -((partialD axis)^[k] f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext p
    simp [partialD, fderiv_neg]

private theorem mixedD_neg (j h : ℕ) (f : Plane → ℝ) :
    mixedD j h (-f) = -(mixedD j h f) := by
  simp only [mixedD, iteratedPartialD_neg]

/-- Uniform real error at every finite order, for the same approximation family for L ≥ 4. -/
theorem realError_of_bounds {s : Seed} {c : ℝ} {B : Approximation}
    (hb : ∀ L ≥ 4, Bounds s c B L) :
    RealError (target s c) B.F 4 := by
  intro m A hA
  obtain ⟨L, hL⟩ := exists_nat_gt (8*((m : ℝ) + A)+2)
  have hB := hb (L+4) (by omega)
  choose C hC hdef using hB.defect
  let constants (i : Fin (m+1) × Fin (m+1)) := C i.1.val i.2.val
  obtain ⟨K, hK⟩ := (Set.finite_range constants).bddAbove
  refine ⟨L+4, by omega, max K 1 * 3 ^ (8*A), by positivity, 2, le_rfl, ?_⟩
  intro N hN j h hjh p k
  have hn : 1 ≤ N := by omega
  have hh : (h : ℝ) ≤ m := by exact_mod_cast (show h ≤ m by omega)
  have hc : C j h ≤ max K 1 := le_trans (hK ⟨(⟨j, by omega⟩, ⟨h, by omega⟩), rfl⟩) (le_max_left _ _)
  have hcomp := defectPowers_le_weight (L := L+4) (h := h) hn hA
    (by push_cast; linarith) (by push_cast; linarith) p.1
  let f := fun u : Plane => metricEntries (B.F (L+4) N) u k - target s c u k
  have hneg : (fun u => target s c u k - metricEntries (B.F (L+4) N) u k) = -f := by
    funext u
    simp [f]
  rw [hneg, mixedD_neg, Pi.neg_apply, abs_neg]
  calc
    _ ≤ C j h * (N : ℝ)^((h : ℤ)-(L+4 : ℕ)) * Real.cosh p.1^(8*(h : ℤ)+2-5*(L+4 : ℕ)) :=
      hdef j h N hn p k
    _ ≤ max K 1 * (3^(8*A) * weight N p.1^(-A)) := by
      rw [mul_assoc]
      exact mul_le_mul hc hcomp (by positivity) (by positivity)
    _ = _ := by ring

/-- A constant at each positive jet order controls all mixed partials of that order under the
same truncation range. The exponent is valid with any nonnegative growth offset. -/
theorem positiveJets_of_bounds {s : Seed} {c : ℝ} {B : Approximation} (L : ℕ)
    (hb : Bounds s c B L) {d : ℝ} (hd : 0 ≤ d) :
    ∃ C : ℕ → ℝ, (∀ r, 0 < C r) ∧ ∀ N ≥ 2, ∀ j h : ℕ, 0 < j+h → ∀ p : Plane,
      ‖mixedD j h (B.F L N) p‖ ≤ C (j+h) * weight N p.1 ^ ((j+h : ℕ) + d) := by
  classical
  have hex (r : ℕ) : ∃ C > (0 : ℝ), ∀ N ≥ 1, ∀ j h : ℕ, j+h = r → 0 < r → ∀ p : Plane,
      ‖mixedD j h (B.F L N) p‖ ≤ C * weight N p.1 ^ r := by
    by_cases hr : 0 < r
    · obtain ⟨C, hc, hC⟩ := hb.positiveJets r hr
      exact ⟨C, hc, fun N hN j h hh _ p => hC N hN j h hh p⟩
    · exact ⟨1, zero_lt_one, fun _ _ _ _ _ h => (hr h).elim⟩
  choose C hc hC using hex
  refine ⟨C, hc, ?_⟩
  intro N hN j h hpos p
  apply (hC (j+h) N (by omega) j h rfl hpos p).trans
  apply mul_le_mul_of_nonneg_left _ (hc _).le
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le _ (by linarith)
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  exact one_le_mul_of_one_le_of_one_le hn (one_le_pow₀ (by linarith [Real.one_le_cosh p.1]))


theorem analytic_inputs {s : Seed} {Ω c : ℝ} {A : Approximation} (hc : 0 < c)
    (hc1 : c < 1) (ha : Approximates s Ω c normalFrame A) (hi : HasUniformInverse A.F) :
    Manuscript.TailSmooth A.F 4 ∧ CorrectionData (target s c) A.F 4 ∧ RealError (target s c) A.F 4 := by
  have hb (L : ℕ) (_h : 4 ≤ L) := (ha L (by omega)).2
  refine ⟨fun L hL => ⟨1,fun N hN => ((ha L (by omega)).1 N hN).smooth⟩, ?_, realError_of_bounds hb⟩
  obtain ⟨ρ,hρ,G,hG,hg,c₀,hc₀,Cg,hCg,hG'⟩ := target_uniformStripBounds s hc hc1
  obtain ⟨q,j,hj,R,hR,D,hD,hbound⟩ := hi
  refine ⟨ρ,hρ,G,hG,hg,c₀,D,hc₀,hD,q,j,hj,R,hR,Cg,hCg,?_⟩
  intro L hL
  obtain ⟨cL,hcL,n,hn⟩ := hbound L hL
  obtain ⟨CF,hCF,hF⟩ := positiveJets_of_bounds L (hb L hL) hc₀
  exact ⟨CF,hCF,cL,hcL,max 2 n,le_max_left .., fun N hN =>
    ⟨hn N (by omega), hG' N (by omega), hF N (by omega)⟩⟩

end HyperbolicPlane.Profiles.Planar
