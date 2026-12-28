import HyperbolicSpace.Definitions
import Manuscript.Seeley.Period

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The compact cylinder as a closed strip with periodic angular variable. -/
noncomputable section
open Set Filter
open scoped ContDiff Topology Pointwise
namespace Manuscript.Seeley

variable {l r : ℝ} {f : Field}

theorem band_unique (h : l < r) : UniqueDiffOn ℝ (band l r) :=
  (uniqueDiffOn_Icc h).prod uniqueDiffOn_univ

theorem mem_band {p : Point} : p ∈ band l r ↔ p.1 ∈ Icc l r := by
  simp [band]

theorem band_shift (l r t θ : ℝ) : (t,θ) +ᵥ band l r = band (l+t) (r+t) := by
  ext ⟨u,v⟩
  rw [mem_band,mem_vadd_set_iff_neg_vadd_mem,mem_band]
  simp only [vadd_eq_add,Prod.fst_add,Prod.fst_neg,mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem angular_jet (hf : Angular (band l r) f) (j : ℕ) (t : ℝ) (ht : t ∈ Icc l r) :
    Function.Periodic (fun u => iteratedFDerivWithin ℝ j f (band l r) (t,u)) (2*Real.pi) := by
  intro u
  let v : Point := (0,2*Real.pi)
  have hv : EqOn (fun z => f (z + v)) f (band l r) := by
    intro z hz
    change f (z.1+0,z.2+2*Real.pi) = f z
    simpa using hf z hz
  have he := iteratedFDerivWithin_congr (𝕜 := ℝ) hv ((mem_band (p := (t,u))).mpr ht) j
  rw [iteratedFDerivWithin_comp_add_right] at he
  simpa [v,band_shift,Prod.mk_add_mk] using he

theorem Smooth.bounded (h : l < r) (hf : Smooth l r f) (k : ℕ) :
    ∃ M ≥ (0:ℝ), Bounds (band l r) k f M := by
  have hb (j : ℕ) : ∃ B ≥ (0:ℝ), ∀ p ∈ band l r, ‖iteratedFDerivWithin ℝ j f (band l r) p‖ ≤ B := by
    let S := Icc l r ×ˢ Icc 0 (2*Real.pi)
    have hs : IsCompact S := isCompact_Icc.prod isCompact_Icc
    have hc := (hf.1.continuousOn_iteratedFDerivWithin (m := j) (by exact WithTop.coe_le_coe.mpr le_top) (band_unique h)).mono
      (show S ⊆ band l r from fun _ hp => mem_band.mpr hp.1)
    obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn hc
    refine ⟨|B|,abs_nonneg _,fun p hp => ?_⟩
    have ht := mem_band.mp hp
    obtain ⟨u,hu,he⟩ := (angular_jet hf.2 j p.1 ht).exists_mem_Ico₀ Real.two_pi_pos p.2
    exact le_trans (le_of_eq (congrArg norm he)) ((hB (p.1,u) ⟨ht,hu.1,hu.2.le⟩).trans (le_abs_self B))
  choose B hB hbound using hb
  refine ⟨∑ j ∈ Finset.range (k+1), B j,Finset.sum_nonneg (fun j _ => hB j),?_⟩
  intro j hj p hp
  exact (hbound j p hp).trans (Finset.single_le_sum (f := B) (fun i _ => hB i)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

end Manuscript.Seeley
