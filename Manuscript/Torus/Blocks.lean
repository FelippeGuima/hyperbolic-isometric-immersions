import Manuscript.Torus.Space
import Manuscript.Torus.Single
import Manuscript.Hamilton.Bare

/-! Exponentially spaced Fourier blocks. A single Banach space of bounded
sequences is used at all levels. Only the indicated band is read on projection. -/
noncomputable section
open Real
namespace Manuscript.Torus
open Hamilton

abbrev Index := ℤ × ℤ
abbrev Block := BoundedContinuousFunction Index ℂ
def bin (j : Index) := ⌊log (size j)⌋₊

theorem bin_lo (j : Index) : exp (bin j : ℝ) ≤ size j :=
  (le_log_iff_exp_le (size_pos j)).mp (Nat.floor_le (log_nonneg (one_le_size j)))

theorem bin_hi (j : Index) : size j ≤ exp ((bin j:ℝ)+1) :=
  (log_le_iff_le_exp (size_pos j)).mp (Nat.lt_floor_add_one _).le

def block (c : Index → ℂ) (h : ∃ M : ℝ, ∀ j, ‖c j‖ ≤ M) (i : ℕ) : Block := by
  let u (j : Index) := if bin j = i then c j else 0
  have hu (j : Index) : ‖u j‖ ≤ h.choose := by
    unfold u
    split
    · exact h.choose_spec j
    · rw [norm_zero]
      exact (norm_nonneg _).trans (h.choose_spec j)
  exact BoundedContinuousFunction.mkOfBound ⟨u,continuous_of_discreteTopology⟩
    (h.choose+h.choose) (fun x y => (dist_le_norm_add_norm (u x) (u y)).trans (add_le_add (hu x) (hu y)))

theorem block_apply (c : Index → ℂ) (h : ∃ M : ℝ, ∀ j, ‖c j‖ ≤ M) (i : ℕ) (j : Index) :
    block c h i j = if bin j = i then c j else 0 := rfl

theorem block_bound {c : Index → ℂ} (h : ∃ M : ℝ, ∀ j, ‖c j‖ ≤ M)
    {C : ℝ} (hC : 0 ≤ C) {n : ℕ} (hb : ∀ j, ‖c j‖ ≤ C / size j ^ (n+1)) (i : ℕ) :
    exp ((n:ℝ)*i) * ‖block c h i‖ ≤ C * exp (-(i:ℝ)) := by
  have h₁ : ‖block c h i‖ ≤ C / exp (i:ℝ) ^ (n+1) := by
    apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro j
    rw [block_apply]
    split
    next he =>
      rw [← he]
      exact (hb j).trans (div_le_div_of_nonneg_left hC (by positivity)
        (pow_le_pow_left₀ (exp_pos _).le (bin_lo j) _))
    next => rw [norm_zero]; positivity
  refine (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le).trans ?_
  rw [exp_nat_mul,exp_neg,pow_succ]
  have hi := exp_pos (i:ℝ)
  exact le_of_eq (by field_simp)

theorem fast_block {c : Index → ℂ} (h : ∃ M : ℝ, ∀ j, ‖c j‖ ≤ M)
    (hb : ∀ n : ℕ, ∃ C ≥ (0:ℝ), ∀ j, ‖c j‖ ≤ C / size j ^ (n+1)) : fast (block c h) := by
  intro n
  obtain ⟨C,hC,hh⟩ := hb n
  exact Summable.of_nonneg_of_le (fun _ => by positivity)
    (block_bound h hC hh) (summable_exp_neg_nat.mul_left C)

theorem fast_point {x : ℕ → Block} (h : fast x) (m : ℕ) (j : Index) :
    ‖x (bin j) j‖ * size j ^ m ≤ exp (m:ℝ) * weight m x := by
  have hi : exp ((m:ℝ)*bin j) * ‖x (bin j)‖ ≤ weight m x :=
    (h m).le_tsum (bin j) (fun _ _ => by positivity)
  have hs := pow_le_pow_left₀ (size_pos j).le (bin_hi j) m
  rw [← exp_nat_mul,mul_add,mul_one,add_comm,exp_add] at hs
  refine (mul_le_mul ((x (bin j)).norm_coe_le_norm j) hs (pow_nonneg (size_pos j).le _)
    (norm_nonneg _)).trans ?_
  rw [mul_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left hi (exp_pos _).le

theorem fast_decay {x : ℕ → Block} (h : fast x) (m : ℕ) (j : Index) :
    ‖x (bin j) j‖ * size j ^ m ≤
      (exp ((m+4:ℕ):ℝ) * weight (m+4) x) * (1 / size j ^ 4) := by
  rw [← div_eq_mul_one_div,le_div_iff₀ (pow_pos (size_pos j) 4),mul_assoc,← pow_add]
  exact fast_point h _ _

end Manuscript.Torus
