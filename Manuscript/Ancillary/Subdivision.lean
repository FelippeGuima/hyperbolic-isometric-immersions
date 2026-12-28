import Manuscript.Join.Interpolation

/-! The strictly increasing subdivision of §10.1. A monotone partition
from compactness can have repeated entries. We remove those repetitions
before translating the one-period pieces. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set
open scoped Real
open HyperbolicSpace.Annulus HyperbolicSpace.Ribbon
namespace Manuscript.Join

private theorem prune (P : Angles → Angles → Prop) (t : ℕ → Angles) (ht : Monotone t)
    (hp : ∀ i, P (t i) (t (i+1))) (N : ℕ) :
    ∃ M : ℕ, ∃ s : ℕ → Angles, s 0 = t 0 ∧ s M = t N ∧
      ∀ i < M, s i < s (i+1) ∧ P (s i) (s (i+1)) := by
  induction N with
  | zero => exact ⟨0,t,rfl,rfl,fun i hi => by omega⟩
  | succ N ih =>
    obtain ⟨M,s,hs,he,hstep⟩ := ih
    rcases (ht (Nat.le_succ N)).eq_or_lt with h|h
    · exact ⟨M,s,hs,he.trans h,hstep⟩
    refine ⟨M+1,fun i => if i ≤ M then s i else t (N+1),by simp [hs],by simp,?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
    · simp only [le_refl,if_true, Nat.not_succ_le_self, if_false,he]
      exact ⟨h,hp _⟩
    · simp only [if_pos hlt.le,if_pos (show i+1 ≤ M from hlt)]
      exact hstep i hlt

variable {δ : ℝ}

theorem strict_steps (h : localStep δ) :
    ∃ M : ℕ, 0 < M ∧ ∃ s : ℕ → Angles, (s 0 : ℝ) = 0 ∧ (s M : ℝ) = π/2 ∧
      ∀ i < M, s i < s (i+1) ∧ ∃ A : Set Angles, IsOpen A ∧ s i ∈ A ∧ s (i+1) ∈ A ∧
        ∀ x ∈ A, ∀ y ∈ A, segment δ x y (2*π*δ) := by
  choose A ho hl hs using open_steps h
  have hc : (univ : Set Angles) ⊆ ⋃ i, A i := fun x _ => mem_iUnion.mpr ⟨x,hl x⟩
  obtain ⟨t,ht,hmono,⟨N,hN⟩,hcover⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc (by positivity : (0:ℝ) ≤ π/2) ho hc
  have hstep (i : ℕ) : ∃ j, t i ∈ A j ∧ t (i+1) ∈ A j := by
    obtain ⟨j,hj⟩ := hcover i
    have hi := hmono (Nat.le_succ i)
    exact ⟨j,hj (left_mem_Icc.mpr hi),hj (right_mem_Icc.mpr hi)⟩
  obtain ⟨M,s,h₀,hM,H⟩ := prune (fun x y => ∃ j, x ∈ A j ∧ y ∈ A j) t hmono hstep N
  have h₁ : (s 0 : ℝ) = 0 := by rw [h₀,ht]
  have h₂ : (s M : ℝ) = π/2 := by rw [hM,hN N le_rfl]
  have hm : 0 < M := Nat.pos_of_ne_zero (fun e => by
    rw [e,h₁] at h₂
    linarith [Real.pi_pos])
  refine ⟨M,hm,s,h₁,h₂,?_⟩
  intro i hi
  obtain ⟨hlt,j,hj,hk⟩ := H i hi
  exact ⟨hlt,A j,ho j,hj,hk,hs j⟩

theorem strict_join (h : localStep δ)
    (href : ∀ l ∈ Icc (0:ℝ) (π/2), flatReference δ (bent δ l)) :
    ∃ M : ℕ, 0 < M ∧ (∃ s : ℕ → Angles, (s 0 : ℝ) = 0 ∧ (s M : ℝ) = π/2 ∧
      ∀ i < M, s i < s (i+1) ∧ segment δ (s i) (s (i+1)) (2*π*δ)) ∧
      ∃ J : Surface, Annular.flatJoin δ (M * (2*π*δ)) J := by
  obtain ⟨M,hM,s,h₀,h₁,hsteps⟩ := strict_steps h
  have hstep (i : ℕ) (hi : i < M) : segment δ (s i) (s (i+1)) (2*π*δ) := by
    obtain ⟨_,A,_,hx,hy,hs⟩ := hsteps i hi
    exact hs _ hx _ hy
  have hall (i : ℕ) (hi : i < M) : segment δ 0 (s (i+1)) (↑(i+1 : ℕ) * (2*π*δ)) := by
    induction i with
    | zero => simpa [h₀] using hstep 0 hi
    | succ i ih =>
      convert segment_trans (ih (by omega)) (hstep (i+1) hi)
        (href _ (s _).property) (href _ (s _).property) using 1
      push_cast
      ring
  have hend := hall (M-1) (by omega)
  rw [Nat.sub_add_cancel hM,h₁] at hend
  exact ⟨M,hM,⟨s,h₀,h₁,fun i hi => ⟨(hsteps i hi).1,hstep i hi⟩⟩,segment_ends hend⟩

end Manuscript.Join
