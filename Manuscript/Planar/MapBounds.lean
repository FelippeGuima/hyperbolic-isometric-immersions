import Manuscript.Planar.MixedConversion
import Manuscript.Planar.Frame

/-! Keeping the same maps when translating the two systems of estimates.
The area coordinates are the signed t on the whole line, and x. -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles.Planar
open IndependentApproximation (boundedBy defectBounds mapBounds error partialCoord)

variable {s : Seed} {Ω c : ℝ} {E : Frame} {A : Approximation} {L : ℕ}

theorem coefficients_planar (g : Geometry) (L i : ℕ) (t : ℝ) :
    (coefficients g L).m i t 2 = 0 ∧ (coefficients g L).m i t 3 = 0 := by
  induction L with
  | zero => exact ⟨rfl,rfl⟩
  | succ L ih =>
    by_cases hi : i = L + 1
    · subst i
      have hy := IndependentApproximation.Y_planar g.c t
      simp only [coefficients, Function.update_self, nextSlow, dualCombination, Pi.add_apply,
        Pi.smul_apply, seedY, e₁, smul_eq_mul]
      simp [hy.1,hy.2]
    · simpa only [coefficients, Function.update_of_ne hi] using ih

theorem constructed_planar (s : Seed) (Ω c : ℝ) (E : Frame) (L N : ℕ) :
    ∀ cell i t, (constructed s Ω c E).m L N cell i t 2 = 0 ∧
      (constructed s Ω c E).m L N cell i t 3 = 0 :=
  fun cell i t => coefficients_planar ⟨s,Ω,c,E,cell⟩ L i t

private theorem partialCoord_eq {f : Surface} (hf : ContDiff ℝ ∞ f) (p : Plane) (i : Fin 2) :
    partialCoord i f p = partialD i f p := by
  have H := (hf.differentiable (by simp) p).hasFDerivAt
  fin_cases i
  · exact (H.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  · exact (H.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv

theorem error_entry (s : Seed) (c : ℝ) {f : Surface} (hf : ContDiff ℝ ∞ f)
    (i j : Fin 2) : ∃ k, error c f i j = fun p => metricEntries f p k - target s c p k := by
  refine ⟨if i = j then (if i = 0 then 0 else 2) else 1, ?_⟩
  funext p
  have hp := (Real.cosh_pos p.1).ne'
  unfold error
  rw [partialCoord_eq hf, partialCoord_eq hf]
  fin_cases i <;> fin_cases j <;> simp [IndependentApproximation.target,
    IndependentApproximation.a, metricEntries, target, shearRate]
  all_goals try rw [real_inner_comm (partialD 1 f p)]
  all_goals field_simp

theorem positive_bound_transfer {P : ℕ → IndependentApproximation.Expansion}
    (hA : ∀ N ≥ 1, Expansion s Ω c E A L N) (hB : Bounds s c A L)
    (he : ∀ N, (P N).F = A.F L N) : mapBounds P := by
  intro r hr
  obtain ⟨C,hC,H⟩ := hB.positiveJets r hr
  refine ⟨C,hC,?_⟩
  intro N hN j h hj p l
  rw [he, mixed_eq_mixedD (hA N hN).smooth.contDiffAt]
  exact (PiLp.norm_apply_le _ l).trans (H N hN j h hj p)

theorem defect_bound_transfer {P : ℕ → IndependentApproximation.Expansion}
    (hA : ∀ N ≥ 1, Expansion s Ω c E A L N) (hB : Bounds s c A L)
    (ht : ContDiff ℝ ∞ (target s c)) (he : ∀ N, (P N).F = A.F L N) : defectBounds c L P := by
  intro j h
  obtain ⟨C,hC,H⟩ := hB.defect j h
  refine ⟨C,hC,?_⟩
  intro N hN i l p
  have hf := (hA N hN).smooth
  have hm : ContDiff ℝ ∞ (metricEntries (A.F L N)) := by
    have hd (r : Fin 2) : ContDiff ℝ ∞ (partialD r (A.F L N)) :=
      (hf.fderiv_right (by simp)).clm_apply contDiff_const
    apply contDiff_pi.mpr
    intro k
    fin_cases k
    · exact (hd 0).inner ℝ (hd 0)
    · exact (hd 0).inner ℝ (hd 1)
    · exact (hd 1).inner ℝ (hd 1)
  obtain ⟨k,hk⟩ := error_entry s c hf i l
  have hsm := (contDiff_pi.mp hm k).sub (contDiff_pi.mp ht k)
  rw [he, hk, mixed_eq_mixedD hsm.contDiffAt]
  simpa only [IndependentApproximation.defectWeight, IndependentApproximation.a, mul_assoc] using
    H N hN p k

end HyperbolicPlane.Profiles.Planar
