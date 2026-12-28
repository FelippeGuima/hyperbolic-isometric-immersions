import HyperbolicSpace.Definitions
import Manuscript.Cyclic.Motion
import HyperbolicSpace.Change

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The cyclic choice of radii in §11. Indices start at zero and
the number of horizontal coordinates is n+1, allowing n=0. -/
noncomputable section
open HyperbolicSpace HyperbolicSpace.Blocks
namespace Manuscript.Cyclic
variable {n : ℕ}

def factor (r : ℕ) := Real.exp (width r)

def passive (n : ℕ) := ∑ i ∈ Finset.univ.erase (0 : Fin (n+1)), scale i ^ 2

def radii (a : ℝ) (k : ℕ) (i : Fin (n+1)) := if i = 0 then radius a k else a * scale i

theorem width_pos (n : ℕ) : 0 < width (n+1) :=
  div_pos (Real.log_pos (by norm_num)) (by positivity)

theorem factor_pos (r : ℕ) : 0 < factor r := Real.exp_pos _

theorem scale_pos (i : Fin (n+1)) : 0 < scale i := Real.exp_pos _

theorem passive_nonneg (n : ℕ) : 0 ≤ passive n :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem factor_pow (n : ℕ) : factor (n+1) ^ (n+1) = 3 := by
  rw [factor,← Real.exp_nat_mul,width,mul_div_cancel₀ _ (by positivity : ((n+1:ℕ):ℝ) ≠ 0),
    Real.exp_log (by norm_num : (0:ℝ) < 3)]

theorem initial_radii (a : ℝ) (i : Fin (n+1)) : radii a 0 i = a * scale i := by
  by_cases hi : i = 0
  · simp [radii,radius,scale,hi]
  · exact if_neg hi

theorem cyclic_radii (a : ℝ) (i : Fin (n+1)) :
    factor (n+1) * radii a 1 (finRotate (n+1) i) = radii a 0 i := by
  rw [initial_radii]
  by_cases hi : i = Fin.last n
  · subst i
    rw [finRotate_last,radii,if_pos rfl,radius,pow_one]
    have h : scale (Fin.last n) * 3 = factor (n+1) := by
      rw [scale,Fin.val_last,← Real.exp_log (by norm_num : (0:ℝ) < 3),← Real.exp_add,factor]
      congr 1
      unfold width
      push_cast
      field_simp
      ring
    rw [← h]; ring
  · have hn : finRotate (n+1) i ≠ 0 :=
      fun he => hi ((finRotate _).injective (he.trans finRotate_last.symm))
    rw [radii,if_neg hn,mul_left_comm]
    congr 1
    rw [factor,scale,scale,coe_finRotate_of_ne_last hi,← Real.exp_add]
    congr 1
    push_cast
    ring

theorem radius_sum (n : ℕ) (a : ℝ) (k : ℕ) :
    ∑ i : Fin (n+1), (radii a k i)^2 = passive n * a^2 + (radius a k)^2 := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0:Fin (n+1))),passive,Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [radii,if_neg (Finset.mem_erase.mp hi).1,mul_pow,mul_comm]

theorem cyclic_sum (n : ℕ) (a : ℝ) :
    factor (n+1)^2 * (passive n * a^2 + (radius a 1)^2) =
      passive n * a^2 + (radius a 0)^2 := by
  rw [← radius_sum,← radius_sum,← Equiv.sum_comp (finRotate (n+1))
    (fun i => (radii a 1 i)^2),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_pow,cyclic_radii]

theorem two_dimensional : passive 0 = 0 ∧ width 1 = Real.log 3 := by
  simp [passive,width,Finset.univ_unique]

end Manuscript.Cyclic
