import Manuscript.Planar.Data
import HyperbolicPlane.Estimates

/-! The sufficient threshold of §7 for each individual admissible truncation.
The constant is uniform in N and all derivatives of total order at most m. -/

noncomputable section
namespace HyperbolicPlane.Profiles.Planar
open private HyperbolicPlane.Profiles.mixedD_neg from HyperbolicPlane.Estimates

theorem defect_threshold {s : Seed} {c : ℝ} {B : Approximation} {L m : ℕ} {A : ℝ}
    (hb : Bounds s c B L) (hA : 0 < A) (hL : 8 * ((m : ℝ) + A) + 2 ≤ 5 * L) :
    ∃ C > (0:ℝ), ∀ N ≥ 1, ∀ j h : ℕ, j+h ≤ m → ∀ p : Plane, ∀ k,
      |mixedD j h (fun u => target s c u k - metricEntries (B.F L N) u k) p| ≤
        C * weight N p.1 ^ (-A) := by
  choose C hC hdef using hb.defect
  let constants (i : Fin (m+1) × Fin (m+1)) := C i.1.val i.2.val
  obtain ⟨K,hK⟩ := (Set.finite_range constants).bddAbove
  refine ⟨max K 1 * 3 ^ (8*A),by positivity,?_⟩
  intro N hN j h hjh p k
  have hh : (h : ℝ) ≤ m := by exact_mod_cast (show h ≤ m by omega)
  have hc : C j h ≤ max K 1 :=
    le_trans (hK ⟨(⟨j,by omega⟩,⟨h,by omega⟩),rfl⟩) (le_max_left _ _)
  have hcomp := defectPowers_le_weight (L := L) (h := h) hN hA
    (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith) p.1
  let f := fun u : Plane => metricEntries (B.F L N) u k - target s c u k
  have hneg : (fun u => target s c u k - metricEntries (B.F L N) u k) = -f := by
    funext u
    simp [f]
  rw [hneg, HyperbolicPlane.Profiles.mixedD_neg, Pi.neg_apply, abs_neg]
  calc
    _ ≤ C j h * (N : ℝ)^((h : ℤ)-L) * Real.cosh p.1^(8*(h : ℤ)+2-5*L) :=
      hdef j h N hN p k
    _ ≤ max K 1 * (3^(8*A) * weight N p.1^(-A)) := by
      rw [mul_assoc]
      exact mul_le_mul hc hcomp (by positivity) (by positivity)
    _ = _ := by ring

theorem Approximates.defect_decay {s : Seed} {c Ω : ℝ} {B : Approximation} {E : Frame}
    (ha : Approximates s Ω c E B) (m : ℕ) (A : ℝ) (hA : 0 < A) :
    ∀ L : ℕ, 2 ≤ L → 8 * ((m : ℝ) + A) + 2 ≤ 5 * L →
    ∃ C > (0:ℝ), ∀ N ≥ 1, ∀ j h : ℕ, j+h ≤ m → ∀ p : Plane, ∀ k,
      |mixedD j h (fun u => target s c u k - metricEntries (B.F L N) u k) p| ≤
        C * weight N p.1 ^ (-A) :=
  fun L hL => defect_threshold (ha L hL).2 hA

end HyperbolicPlane.Profiles.Planar
