import Manuscript.Torus.Blocks
import Manuscript.Torus.Decay

/-! Analysis map to a single weighted sequence space. We lose one
derivative to sum all the blocks at the desired exponential weight. -/
noncomputable section
namespace Manuscript.Torus
open Hamilton Real
variable {L : ℝ} (hL : 0 < L)

include hL in
theorem coeff_bdd (f : space L) : ∃ M : ℝ, ∀ j, ‖coeff L f j‖ ≤ M := by
  obtain ⟨C,_,h⟩ := coeff_decay hL 0
  refine ⟨C * (grading hL).norm 0 f,fun j => ?_⟩
  simpa using h f.property (apply_nonneg _ _) (grade_bound hL f 0) j

def analysis : space L →ₗ[ℝ] (ℕ → Block) where
  toFun f := block _ (coeff_bdd hL f)
  map_add' f g := by
    ext i j
    have he := coeff_linear hL f.property g.property 1 j
    simp only [one_smul] at he
    change block _ (coeff_bdd hL (f+g)) i j =
      block _ (coeff_bdd hL f) i j + block _ (coeff_bdd hL g) i j
    simp only [block_apply,Submodule.coe_add,he]
    split <;> simp
  map_smul' r f := by
    ext i j
    have he := coeff_linear hL f.property (space L).zero_mem r j
    change coeff L (r • (f : ℝ × ℝ → ℝ) + 0) j = r • coeff L f j + coeff L 0 j at he
    have hz : coeff L 0 j = 0 := by simp [coeff,single]
    rw [hz,add_zero,add_zero] at he
    change block _ (coeff_bdd hL (r • f)) i j = r • block _ (coeff_bdd hL f) i j
    simp only [block_apply,Submodule.coe_smul_of_tower,he]
    split <;> simp

theorem analysis_bin (f : space L) (j : Index) : analysis hL f (bin j) j = coeff L f j := by
  change block _ (coeff_bdd hL f) (bin j) j = _
  rw [block_apply,if_pos rfl]

theorem analysis_fast (f : space L) : fast (analysis hL f) := by
  apply fast_block (coeff_bdd hL f)
  intro n
  obtain ⟨C,hC,h⟩ := coeff_decay hL (n+1)
  exact ⟨C * (grading hL).norm (n+1) f,mul_nonneg hC.le (apply_nonneg _ _),
    h f.property (apply_nonneg _ _) (grade_bound hL f (n+1))⟩

theorem analysis_bound (n : ℕ) : ∃ C > (0:ℝ), ∀ f : space L,
    weight n (analysis hL f) ≤ C * (grading hL).norm (n+1) f := by
  obtain ⟨C,hC,h⟩ := coeff_decay hL (n+1)
  let K := ∑' i : ℕ, exp (-(i:ℝ))
  have hK : 0 < K := summable_exp_neg_nat.tsum_pos (fun i => (exp_pos _).le) 0 (exp_pos _)
  refine ⟨C*K,mul_pos hC hK,fun f => ?_⟩
  let B := (grading hL).norm (n+1) f
  have hb : 0 ≤ B := apply_nonneg _ _
  have he := block_bound (coeff_bdd hL f) (mul_nonneg hC.le hb)
    (h f.property hb (grade_bound hL f (n+1)))
  have hm := (analysis_fast hL f n).tsum_le_tsum he (summable_exp_neg_nat.mul_left (C*B))
  rw [tsum_mul_left] at hm
  exact hm.trans (le_of_eq (by dsimp only [B,K]; ring))

end Manuscript.Torus
