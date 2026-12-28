import Manuscript.Planar.PhysicalMargins
import Manuscript.Ancillary.FrameGeometry
import Manuscript.Order.Uniform

/-! Physical margins and the angular order, with all constants chosen
before increasing the integer frequency, as in the last step of §5. -/

noncomputable section
open Filter
open scoped ContDiff Matrix BigOperators
namespace HyperbolicPlane.Profiles.Planar
open Gauss
variable {s : Seed} {Ω c : ℝ} {A : Approximation}

/-- The same J controls the two order bounds of the rational inverse, the
fast-coordinate sum and the physical sum. Δ uses the undoubled mixed column. -/
theorem sharp_margins (hc : 0 < c) (hc1 : c < 1)
    (ha : Approximates s Ω c normalFrame A) {δ : ℝ} (hδ : 0 < δ)
    (hs : Separation A.F δ) (ht : FiniteTypeConclusion A.F) :
    ∃ J : ℕ, ∃ η > (0:ℝ), JetAlgebra.Order.AtOrder A.F J ∧
      ∀ L ≥ 4, ∃ c₁ > (0:ℝ), ∃ c₂ > (0:ℝ), ∃ n ≥ 1, ∀ N ≥ n, ∀ cell (p : Plane),
        belongs cell p.1 →
        let F := A.F L N
        η ≤ (∑ j ∈ Finset.range (J+1), (mixedD 0 j (clearedCurl (fastMap F N cell)) p)^2) ∧
        c₁ * Real.cosh p.1 ≤ |Preliminaries.FrameGeometry.Δ F p| ∧
        c₂ * Real.cosh p.1 ^ 4 ≤ -detQ F p ∧
        η * ((N * multiplier cell : ℕ) : ℝ)^10 ≤
          DifferentialInverse.jetSum J (clearedCurl F) p := by
  obtain ⟨Jo,hmo⟩ := physicalMargins_of_separation hc hc1 ha hδ hs ht
  obtain ⟨Ja,η,hη,hjet⟩ := ht
  let J := max Jo Ja
  have hop := JetAlgebra.Order.at_order A.F J
    (fun L hL N hN => ((ha L (by omega)).1 N hN).smooth)
    (JetAlgebra.Order.raise_margins hmo (le_max_left ..))
  refine ⟨J,η,hη,hop,?_⟩
  intro L hL
  obtain ⟨hexp,hbounds⟩ := ha L (by omega)
  have hsm : ∀ n ≥ 1, ContDiff ℝ ∞ (A.F L n) := fun n hn => (hexp n hn).smooth
  obtain ⟨B,hB,hsep⟩ := hs L hL
  obtain ⟨N₀,hsep⟩ := eventually_atTop.mp hsep
  obtain ⟨N₁,_,hcurv⟩ := reference_curvature_uniform hc hc1 hbounds hL hsm
    (by norm_num : (0 : ℝ) < 1/16)
  obtain ⟨N₂,hn₂,hsum⟩ := hjet L hL
  refine ⟨δ/4,by positivity,2/(4*B)^2,by positivity,max N₀ (max N₁ N₂),by omega,?_⟩
  intro N hN cell p hp
  obtain ⟨hN₀,hN'⟩ := max_le_iff.mp hN
  obtain ⟨hN₁,hN₂⟩ := max_le_iff.mp hN'
  let F := A.F L N
  have hn : 1 ≤ N := hn₂.trans hN₂
  obtain ⟨hdet,htt,hse⟩ := hsep N hN₀ cell (p.1,frequency N cell * p.2) hp
  have hvol : 2 * (δ / 4 * Real.cosh p.1) ≤ |(frameMatrix F p).det| := by
    rw [physical_det F hn cell p]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hdet.le
      (mul_nonneg (by norm_num) (Real.cosh_pos _).le))
    linarith only [mul_le_mul_of_nonneg_left
      (cell_cosh_comparable cell hp (belongs_cellMidpoint cell)) hδ.le]
  have hD := abs_pos.mp (lt_of_lt_of_le (by have := Real.cosh_pos p.1; positivity) hvol)
  rw [Preliminaries.FrameGeometry.double_delta,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hvol
  obtain ⟨hm,hk⟩ := hcurv N hN₁ cell (p.1,Real.cosh (cellMidpoint cell) * p.2) hp
  have hF := hsm N hn
  obtain ⟨hmt,hphys⟩ := physical_curvature_margin hF cell p hp hm hk
  have hA₂ := physical_tt_bound F hn cell p hp htt
  have hS := physical_separation F hn cell p hse
  have hneg := negative_det_scaled (Real.cosh_pos p.1) (show 0 < 4*B by positivity)
    hF hmt.ne' hD hA₂ hphys hS
  have hfast (u : Plane) (hu : belongs cell u.1) :
      η ≤ ∑ j ∈ Finset.range (J+1), (mixedD 0 j (clearedCurl (fastMap F N cell)) u)^2 := by
    refine (hsum N hN₂ cell u hu).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ (le_max_right ..))) (fun _ _ _ => sq_nonneg _)
  refine ⟨hfast p hp,le_of_mul_le_mul_left hvol (by norm_num),?_,?_⟩
  · exact le_trans (by ring_nf; exact le_rfl) hneg.le
  let k : ℝ := (N * multiplier cell : ℕ)
  have hk' : 1 ≤ k := by
    dsimp only [k]
    exact_mod_cast (show 1 ≤ N * multiplier cell from Nat.mul_pos hn (multiplier_pos cell))
  have hbound : η ≤ DifferentialInverse.jetSum J (clearedCurl (fastMap F N cell))
      (p.1,k*p.2) := by
    simpa only [DifferentialInverse.jetSum, DifferentialInverse.angularJet_eq_mixedD] using
      hfast (p.1,k*p.2) hp
  have hscale := jetSum_physicalPullback_ge hk' (fastMap F N cell) J p
  rw [show physicalPullback k (fastMap F N cell) = F from
    physicalPullback_fastMap F hn cell] at hscale
  calc
    η * k^10 = k^10 * η := mul_comm _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left hbound (pow_nonneg (zero_le_one.trans hk') _)).trans hscale

end HyperbolicPlane.Profiles.Planar
