import HyperbolicPlane.Cells

/-! The locally finite closed frequency intervals, including their common endpoints (§3.1). -/
noncomputable section
open Set
namespace HyperbolicPlane.Profiles

/-- Outward cell number, with the center assigned 0 on either half-line. -/
def cellOnSide (negative : Bool) : ℕ → Cell
  | 0 => .center
  | n+1 => if negative then .negative n else .positive n

def outwardCoordinate (negative : Bool) : ℝ ≃ₜ ℝ where
  toFun t := (if negative then -t else t) / width
  invFun r := if negative then -(r*width) else r*width
  left_inv := by intro t; cases negative <;> simp [width_pos.ne']
  right_inv := by intro t; cases negative <;> simp [width_pos.ne']
  continuous_toFun := by cases negative <;> simp <;> fun_prop
  continuous_invFun := by cases negative <;> simp <;> fun_prop

private theorem coordinate_apply (neg : Bool) (t : ℝ) :
    outwardCoordinate neg t = (if neg then -t else t) / width := rfl

theorem belongs_on_side (neg : Bool) (m : ℕ) (t : ℝ) (ht : 0 ≤ outwardCoordinate neg t) :
    belongs (cellOnSide neg m) t ↔
      (m : ℝ) ≤ outwardCoordinate neg t ∧ outwardCoordinate neg t ≤ m+1 := by
  cases m with
  | zero =>
    cases neg <;> simp only [coordinate_apply,
      ite_false, ite_true, Bool.false_eq_true, Nat.cast_zero, zero_add,
      cellOnSide, belongs] at ht ⊢
    · rw [abs_of_nonneg (by simpa only [zero_mul] using (le_div_iff₀ width_pos).mp ht), and_iff_right ht,
        div_le_iff₀ width_pos, one_mul]
    · rw [abs_of_nonpos (by have := (le_div_iff₀ width_pos).mp ht; linarith) ,
        and_iff_right ht, div_le_iff₀ width_pos, one_mul]
  | succ n =>
    cases neg <;> simp only [coordinate_apply,
      cellOnSide, Bool.false_eq_true, ite_false, ite_true, belongs, Nat.cast_succ,
      le_div_iff₀ width_pos, div_le_iff₀ width_pos] <;> ring_nf

theorem cell_on_active_side {neg : Bool} {t : ℝ} (ht : 0 < outwardCoordinate neg t)
    {cell : Cell} (hc : belongs cell t) :
    ∃ m : ℕ, cell = cellOnSide neg m ∧ (m : ℝ) ≤ outwardCoordinate neg t ∧
      outwardCoordinate neg t ≤ m+1 := by
  suffices h : ∃ m, cell = cellOnSide neg m by
    obtain ⟨m,rfl⟩ := h
    exact ⟨m, rfl, (belongs_on_side neg m t ht.le).mp hc⟩
  cases cell with
  | center => exact ⟨0,rfl⟩
  | positive n =>
    cases neg with
    | false => exact ⟨n+1,rfl⟩
    | true =>
      have ht' : 0 < -t := (div_pos_iff_of_pos_right width_pos).mp ht
      have hpos : 0 < ((n:ℝ)+1)*width := mul_pos (by positivity) width_pos
      have hl := hc.1
      linarith
  | negative n =>
    cases neg with
    | true => exact ⟨n+1,rfl⟩
    | false =>
      have ht' : 0 < t := (div_pos_iff_of_pos_right width_pos).mp ht
      have hpos : 0 < ((n:ℝ)+1)*width := mul_pos (by positivity) width_pos
      have hl := hc.1
      linarith

theorem switching_cellOnSide (s : Seed) (neg : Bool) (n : ℕ) (t : ℝ) :
    switching s (cellOnSide neg (n+1)) t = s.χ (outwardCoordinate neg t - n - 1) := by
  cases neg <;> rfl

theorem cellOnSide_multiplier (neg : Bool) (n : ℕ) :
    multiplier (cellOnSide neg (n+1)) = 2^n := by cases neg <;> rfl

/-- A noninteger outward coordinate lies in precisely one interval. -/
theorem unique_interior_cell {neg : Bool} {t : ℝ} {m : ℕ}
    (hl : (m : ℝ) < outwardCoordinate neg t) (hr : outwardCoordinate neg t < m+1)
    {cell : Cell} (hc : belongs cell t) : cell = cellOnSide neg m := by
  obtain ⟨j,rfl,hj,hj'⟩ := cell_on_active_side ((Nat.cast_nonneg m).trans_lt hl) hc
  congr 1
  apply le_antisymm
  · exact Nat.le_of_lt_succ (by exact_mod_cast lt_of_le_of_lt hj hr)
  · exact Nat.le_of_lt_succ (by exact_mod_cast lt_of_lt_of_le hl hj')

end HyperbolicPlane.Profiles
