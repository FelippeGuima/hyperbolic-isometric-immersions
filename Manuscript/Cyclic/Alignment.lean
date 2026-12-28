import Manuscript.Cyclic.Radii
import Manuscript.Cyclic.Orthogonal

/-! Pairwise identities for the two open collars of §11. The axial
constant is obtained by shifting the lower limit of the primitive. -/
noncomputable section
open HyperbolicSpace HyperbolicSpace.Blocks
namespace Manuscript.Cyclic
variable {n : ℕ}

def budget (n : ℕ) (a : ℝ) (m : ℕ) := passive n * a^2 + (radius a m)^2

def boundary (a : ℝ) (m : ℕ) (p : Point (n+1)) : Space (n+1)
  | none => ![0, axial (budget n a m) p.1]
  | some j => if j = 0 then circle a m p.1 (p.2 j) else circle (a * scale j) 0 p.1 (p.2 j)

def displacement (n : ℕ) (a : ℝ) : Space (n+1)
  | none => ![0, axial (budget n a 1) (width (n+1))]
  | some _ => 0

theorem shifted_axial (n : ℕ) (a t : ℝ) :
    axial (budget n a 1) (t + width (n+1)) =
      axial (budget n a 0) t + axial (budget n a 1) (width (n+1)) := by
  let L := width (n+1)
  let F (u : ℝ) := Real.sqrt (1 - budget n a 1 * Real.exp (2*u))
  have hf : Continuous F := by unfold F; fun_prop
  have he : axial (budget n a 0) t = ∫ u in L..t+L, F u := by
    have hc := intervalIntegral.integral_comp_add_right (a := 0) (b := t) F L
    rw [zero_add] at hc
    rw [← hc]
    apply intervalIntegral.integral_congr
    intro u _
    have hshift : Real.exp (2*(u+L)) = factor (n+1)^2 * Real.exp (2*u) := by
      rw [mul_add,Real.exp_add,two_mul L,Real.exp_add,← sq,mul_comm]
      rfl
    have hbudget : factor (n+1)^2 * budget n a 1 = budget n a 0 := cyclic_sum n a
    dsimp [F]
    rw [hshift,← mul_assoc,mul_comm (budget n a 1),hbudget]
  rw [he,add_comm (∫ u in L..t+L, F u)]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 L) (hf.intervalIntegrable L (t+L))).symm

theorem scaled_circle (b c L x t : ℝ) (m : ℕ)
    (hr : Real.exp L * radius b m = c) :
    circle b m (t+L) (Real.exp (-L)*x) =
      ![(-1:ℝ)^m * circle c 0 t x 0, circle c 0 t x 1] := by
  have harg : Real.exp (-L)*x / radius b m = x/c := by
    rw [Real.exp_neg,← hr,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
    ring
  have he : radius b m * Real.exp (t+L) = c * Real.exp t := by
    rw [Real.exp_add,← hr]
    ring
  simp only [circle,harg,show radius c 0 = c by simp [radius],pow_zero,one_mul,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [he,mul_assoc ((-1:ℝ)^m),he,mul_assoc]

theorem lower_boundary (a : ℝ) (p : Point (n+1)) (i : Fin (n+1)) :
    boundary a 0 p (some i) = circle (radii a 0 i) 0 p.1 (p.2 i) := by
  rw [boundary,initial_radii]
  by_cases hi : i = 0
  · simp [hi,scale]
  · rw [if_neg hi]

theorem shifted_boundary (a : ℝ) (p : Point (n+1)) :
    boundary a 1 (D (n+1) (width (n+1)) p) =
      turn n (boundary a 0 p) + displacement n a := by
  funext j
  rw [Pi.add_apply]
  cases j with
  | none =>
    change ![0, axial (budget n a 1) (p.1 + width (n+1))] =
      ![0, axial (budget n a 0) p.1] + ![0, axial (budget n a 1) (width (n+1))]
    rw [shifted_axial]
    funext i
    fin_cases i <;> simp
  | some j =>
    obtain ⟨i,rfl⟩ := (finRotate (n+1)).surjective j
    rw [displacement,add_zero,turn_next,lower_boundary,boundary,D_fst,D_snd]
    have hr := cyclic_radii a i
    by_cases hi : i = Fin.last n
    · subst i
      rw [finRotate_last,if_pos rfl,if_pos rfl]
      rw [finRotate_last,radii,if_pos rfl] at hr
      rw [scaled_circle _ _ _ _ _ _ hr]
      funext l
      fin_cases l <;> simp [reflect]
    · have hn : finRotate (n+1) i ≠ 0 :=
        fun he => hi ((finRotate _).injective (he.trans finRotate_last.symm))
      rw [radii,if_neg hn] at hr
      rw [if_neg hn,if_neg hi]
      have h : factor (n+1) * radius (a * scale (finRotate (n+1) i)) 0 = radii a 0 i := by
        simpa only [radius,pow_zero,div_one] using hr
      rw [scaled_circle _ _ _ _ _ _ h]
      funext l
      fin_cases l <;> simp

end Manuscript.Cyclic
