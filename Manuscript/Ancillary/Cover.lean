import HyperbolicSpace.Definitions
import Manuscript.Cyclic.Complete

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Closed formulas for the enlarged strip and its translates from the last
paragraphs of §11, including local finiteness and consistency on overlaps. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
open HyperbolicSpace

namespace Manuscript.Cyclic

variable {r : ℕ} {L η : ℝ}

theorem slab_open (r : ℕ) (L η : ℝ) (k : ℤ) : IsOpen (slab r L η k) :=
  isOpen_Ioo.preimage continuous_fst

theorem slab_translate (L η : ℝ) (p : Point r) (k : ℤ) :
    (D r L ^ k) p ∈ slab r L η k ↔ p.1 ∈ Ioo (-η) (L+η) := by
  change ((D r L ^ k) p).1 ∈ Ioo _ _ ↔ _
  rw [height]
  simp only [mem_Ioo]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem slab_cover (hL : 0 < L) (hη : 0 < η) (p : Point r) :
    ∃ k : ℤ, p ∈ slab r L η k := by
  obtain ⟨k,hk⟩ := to_strip hL p
  rw [height] at hk
  refine ⟨-k,?_⟩
  unfold slab
  simp only [mem_setOf_eq,mem_Ioo,Int.cast_neg,neg_mul]
  constructor <;> linarith [hk.1,hk.2]

theorem overlap_only_adjacent (hL : 0 < L) (hη : 2*η < L)
    {i j : ℤ} (h : (slab r L η i ∩ slab r L η j).Nonempty) :
    j-1 ≤ i ∧ i ≤ j+1 := by
  obtain ⟨p,⟨hi,hi'⟩,hj,hj'⟩ := h
  constructor
  · by_contra! hn
    have h' : (i:ℝ) + 2 ≤ j := by exact_mod_cast (show i+2 ≤ j by omega)
    linarith [mul_le_mul_of_nonneg_right h' hL.le]
  · by_contra! hn
    have h' : (j:ℝ) + 2 ≤ i := by exact_mod_cast (show j+2 ≤ i by omega)
    linarith [mul_le_mul_of_nonneg_right h' hL.le]

theorem slab_locallyFinite (r : ℕ) (hη : 0 < η) (h : 2*η < L) :
    LocallyFinite (slab r L η) := by
  have hL : 0 < L := by linarith
  intro p
  obtain ⟨j,hj⟩ := slab_cover hL hη p
  refine ⟨slab r L η j, (slab_open ..).mem_nhds hj, ?_⟩
  exact (Set.finite_Icc (j-1) (j+1)).subset fun _ hi => overlap_only_adjacent hL h hi

variable {G : Point r → Target r} {P₀ : Equiv.Perm (Target r)}

theorem glue_open_strip (hη : 0 < η) (h : 2*η < L)
    (hm : ∀ q : Point r, |q.1| < η → G (D r L q) = P₀ (G q))
    (p : Point r) (hp : p.1 ∈ Ioo (-η) (L+η)) : glue L G P₀ p = G p := by
  have hL : 0 < L := by linarith
  have e (q : Point r) : glue L G P₀ (D r L q) = P₀ (glue L G P₀ q) := by
    simpa only [zpow_one] using glue_equivariant hL G P₀ 1 q
  rcases lt_or_ge p.1 0 with hlo|hlo
  · have h' : (D r L p).1 ∈ Ico 0 L := by
      rw [D_fst]
      constructor <;> linarith [hp.1]
    apply P₀.injective
    rw [← e,glue_strip hL G P₀ _ h',hm p (abs_lt.mpr ⟨hp.1,by linarith⟩)]
  rcases lt_or_ge p.1 L with hhi|hhi
  · exact glue_strip hL G P₀ _ ⟨hlo,hhi⟩
  let q := (D r L).symm p
  have hq : q.1 = p.1 - L := rfl
  have hqp : D r L q = p := Equiv.apply_symm_apply _ _
  have hsmall : |q.1| < η := abs_lt.mpr ⟨by linarith,by linarith [hp.2]⟩
  have hq' : q.1 ∈ Ico 0 L := ⟨by linarith,by linarith [hp.2]⟩
  rw [← hqp,e,glue_strip hL G P₀ _ hq',hm q hsmall]

theorem global_extension (hη : 0 < η) (h : 2*η < L)
    (hm : ∀ q : Point r, |q.1| < η → G (D r L q) = P₀ (G q))
    (k : ℤ) (p : Point r) (hp : p.1 ∈ Ioo (-η) (L+η)) :
    glue L G P₀ ((D r L ^ k) p) = (P₀ ^ k) (G p) := by
  rw [glue_equivariant (by linarith : 0 < L), glue_open_strip hη h hm _ hp]

theorem overlap_consistent (hη : 0 < η) (h : 2*η < L)
    (hm : ∀ q : Point r, |q.1| < η → G (D r L q) = P₀ (G q))
    {i j : ℤ} {p q : Point r} (hp : p.1 ∈ Ioo (-η) (L+η)) (hq : q.1 ∈ Ioo (-η) (L+η))
    (he : (D r L ^ i) p = (D r L ^ j) q) : (P₀ ^ i) (G p) = (P₀ ^ j) (G q) := by
  rw [← global_extension hη h hm i p hp,← global_extension hη h hm j q hq,he]

end Manuscript.Cyclic
