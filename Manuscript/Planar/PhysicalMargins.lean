import HyperbolicSpace.Definitions
import Manuscript.Planar.PhysicalColumns
import Manuscript.Planar.GaussMargin
import Manuscript.Planar.ReferenceCurvature
import Manuscript.Planar.CurvatureScaling

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The physical-coordinate determinant and finite-type margins in §5,
for the planar family with a single choice of twist and translation. -/

noncomputable section
open Filter
open scoped ContDiff
namespace HyperbolicPlane.Profiles.Planar
open Gauss

variable {s : Seed} {Ω c : ℝ} {A : Approximation}

/-- Separation and the reference metric estimates give both physical
determinant bounds. The jet estimate then gives a common margin with D = 0. -/
theorem signed_margins (hc : 0 < c) (hc1 : c < 1)
    (ha : Approximates s Ω c normalFrame A) {δ : ℝ} (hδ : 0 < δ)
    (hs : Separation A.F δ) (ht : FiniteTypeConclusion A.F) :
    ∃ J : ℕ, ∀ L ≥ 4, ∃ d > (0:ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p : Plane,
      d ≤ |(frameMatrix (A.F L N) p).det| ∧ d ≤ -detQ (A.F L N) p ∧
      d ≤ DifferentialInverse.jetSum J (clearedCurl (A.F L N)) p := by
  obtain ⟨J,η,hη,hjet⟩ := ht.physical
  refine ⟨J,?_⟩
  intro L hL
  obtain ⟨hexp,hbounds⟩ := ha L (by omega)
  have hsm : ∀ n ≥ 1, ContDiff ℝ ∞ (A.F L n) := fun n hn => (hexp n hn).smooth
  obtain ⟨B,hB,hsep⟩ := hs L hL
  obtain ⟨N₀,hsep⟩ := eventually_atTop.mp hsep
  obtain ⟨N₁,_,hcurv⟩ := reference_curvature_uniform hc hc1 hbounds hL hsm
    (by norm_num : (0 : ℝ) < 1/16)
  obtain ⟨N₂,hn₂,hsum⟩ := hjet L hL
  let d := min δ (min η (2 / (4 * B)^2))
  have hd : 0 < d := lt_min hδ (lt_min hη (by positivity))
  refine ⟨d,hd,max N₀ (max N₁ N₂),?_⟩
  intro N hN p
  obtain ⟨hN₀,hN'⟩ := max_le_iff.mp hN
  obtain ⟨hN₁,hN₂⟩ := max_le_iff.mp hN'
  obtain ⟨cell,hp⟩ := exists_cell p.1
  let F := A.F L N
  have hn : 1 ≤ N := hn₂.trans hN₂
  obtain ⟨hdet,htt,hse⟩ := hsep N hN₀ cell (p.1,frequency N cell * p.2) hp
  have hA : δ ≤ |(frameMatrix F p).det| := by
    rw [physical_det F hn cell p]
    exact hdet.le.trans (le_mul_of_one_le_left (abs_nonneg _)
      (by linarith [Real.one_le_cosh (cellMidpoint cell)]))
  have hD := abs_pos.mp (hδ.trans_le hA)
  obtain ⟨hm,hk⟩ := hcurv N hN₁ cell (p.1,Real.cosh (cellMidpoint cell) * p.2) hp
  have hF := hsm N hn
  obtain ⟨hmt,hphys⟩ := physical_curvature_margin hF cell p hp hm hk
  have hA₂ := physical_tt_bound F hn cell p hp htt
  have hS := physical_separation F hn cell p hse
  have hneg := negative_det_scaled (Real.cosh_pos p.1) (show 0 < 4*B by positivity)
    hF hmt.ne' hD hA₂ hphys hS
  have hQ : 2 / (4*B)^2 ≤ -detQ F p :=
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 2)
      (one_le_pow₀ (Real.one_le_cosh p.1))) (sq_nonneg _)).trans hneg.le
  let k : ℝ := (N * multiplier cell : ℕ)
  have hk' : 1 ≤ k := by
    dsimp only [k]
    exact_mod_cast (show 1 ≤ N * multiplier cell from Nat.mul_pos hn (multiplier_pos cell))
  have hda : d ≤ δ := min_le_left ..
  have hde : d ≤ η := (min_le_right ..).trans (min_le_left ..)
  have hdq : d ≤ 2 / (4*B)^2 := (min_le_right ..).trans (min_le_right ..)
  have hηk : d ≤ η * k^10 := hde.trans (le_mul_of_one_le_right hη.le (one_le_pow₀ hk'))
  exact ⟨hda.trans hA,hdq.trans hQ,hηk.trans (hsum N hN₂ cell p hp)⟩

theorem physicalMargins_of_separation (hc : 0 < c) (hc1 : c < 1)
    (ha : Approximates s Ω c normalFrame A) {δ : ℝ} (hδ : 0 < δ)
    (hs : Separation A.F δ) (ht : FiniteTypeConclusion A.F) :
    ∃ J, JetAlgebra.PhysicalMargins A.F J := by
  obtain ⟨J,hJ⟩ := signed_margins hc hc1 ha hδ hs ht
  refine ⟨J,0,le_rfl,fun L hL => ?_⟩
  obtain ⟨d,hd,n,hn⟩ := hJ L hL
  refine ⟨d,hd,n,fun N hN p => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hn N hN p
  simp only [neg_zero,Real.rpow_zero,mul_one]
  exact ⟨h₁,h₂.trans (neg_le_abs _),h₃.trans (le_abs_self _)⟩

/-- Uniform inverse for the planar approximation in Proposition 5.1. -/
theorem uniformInverse_of_separation (hc : 0 < c) (hc1 : c < 1)
    (ha : Approximates s Ω c normalFrame A) {δ : ℝ} (hδ : 0 < δ)
    (hs : Separation A.F δ) (ht : FiniteTypeConclusion A.F) :
    HasUniformInverse A.F := by
  obtain ⟨J,hm⟩ := physicalMargins_of_separation hc hc1 ha hδ hs ht
  exact JetAlgebra.uniformInverse_of_physicalMargins A.F J
    (fun L hL N hN => ((ha L (by omega)).1 N hN).smooth) hm

end HyperbolicPlane.Profiles.Planar
