import Manuscript.Hamilton.Step

/-! Exponential scale and inequalities for the smoothed Newton iteration.
The parameter grows by a factor of 3/2. The high seminorm bound uses 3n/4,
so that even its previous value fits inside the enlarged bound at the next step. -/
noncomputable section
namespace Manuscript.Hamilton
open Real Filter

def scale (T : ℝ) : ℕ → ℝ
  | 0 => T
  | i+1 => 3/2 * scale T i

theorem scale_lower {T : ℝ} (hT : 2 ≤ T) (i : ℕ) : T + i ≤ scale T i := by
  induction i with
  | zero => simp [scale]
  | succ i ih =>
    rw [scale,Nat.cast_succ]
    linarith [Nat.cast_nonneg (α := ℝ) i]

theorem scale_ge {T : ℝ} (hT : 2 ≤ T) (i : ℕ) : T ≤ scale T i :=
  (le_add_of_nonneg_right (Nat.cast_nonneg i)).trans (scale_lower hT i)

theorem scale_top {T : ℝ} (hT : 2 ≤ T) : Tendsto (scale T) atTop atTop :=
  tendsto_atTop_mono (fun i => (show (i:ℝ) ≤ T + i by linarith).trans (scale_lower hT i))
    tendsto_natCast_atTop_atTop

def grade (d : ℕ) (a : ℝ) (n : ℕ) : Prop :=
  8*((d:ℝ)+1) ≤ n ∧ 4*(d:ℝ)+6*(a+1)+4 ≤ n

theorem choose_grade (d : ℕ) (a : ℝ) : ∃ n : ℕ, d ≤ n ∧ grade d a n := by
  obtain ⟨n,hn⟩ := exists_nat_ge (max (8*((d:ℝ)+1)) (4*(d:ℝ)+6*(a+1)+4))
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  exact ⟨n,by exact_mod_cast (show (d:ℝ) ≤ n by linarith [Nat.cast_nonneg (α := ℝ) d]),h₁,h₂⟩

/-- Low residual at scale t buys a full unit of improvement in decay rate. -/
theorem improve_rate {t C B a r X Y : ℝ} {n d : ℕ} (ht : 2 ≤ t)
    (hc : 0 ≤ C) (hb : 0 ≤ B) (hy : 0 ≤ Y) (ha : 8*(d:ℝ)+12 ≤ a)
    (hn : grade d a n) (hcost : C * (1 + B + Y + 1) ≤ exp t)
    (hr : 0 ≤ r) (hr' : r ≤ exp (-a*t)) (hx : X ≤ B * exp (3/4*(n:ℝ)*t)) :
    C * (exp (((d:ℝ)-n)*t) * (1+X+Y) + exp ((2*(d:ℝ))*t) * r^2)
       ≤ exp (-(a+1)*(3/2*t)) := by
  have ht' : 0 ≤ t := by linarith
  let z := (-(a+1)*(3/2)-1)*t
  have he : 1 ≤ exp (3/4*(n:ℝ)*t) := one_le_exp_iff.mpr (by positivity)
  have hx' : 1+X+Y ≤ (1+B+Y) * exp (3/4*(n:ℝ)*t) := by
    linarith only [hx,le_mul_of_one_le_right hy he,he]
  have h₁ : exp (((d:ℝ)-n)*t) * (1+X+Y) ≤ (1+B+Y)*exp z := by
    refine (mul_le_mul_of_nonneg_left hx' (exp_pos _).le).trans ?_
    rw [mul_left_comm,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp,← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hn.2]) ht'
  have h₂ : exp ((2*(d:ℝ))*t) * r^2 ≤ exp z := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hr' 2) (exp_pos _).le).trans ?_
    rw [sq,← exp_add,← exp_add,exp_le_exp,← add_mul,← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [ha,Nat.cast_nonneg (α := ℝ) d]) ht'
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hc).trans ?_
  rw [← add_one_mul,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hcost (exp_pos z).le).trans
  rw [← exp_add]
  unfold z
  exact le_of_eq (congrArg exp (by ring))

/-- In any fixed seminorm the step is eventually smaller than this telescoping difference. -/
theorem small_step {t C a D r : ℝ} (ht : 2 ≤ t) (hc : 0 ≤ C)
    (hcost : C ≤ exp t) (ha : D+3 ≤ a) (hr : 0 ≤ r) (hr' : r ≤ exp (-a*t)) :
    C * exp (D*t) * r ≤ exp (-t) - exp (-(3/2*t)) := by
  have ht' : 0 ≤ t := by linarith
  have he : 2 ≤ exp (t/2) := by linarith [add_one_le_exp (t/2)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hcost (exp_pos _).le) hr' hr
    (by positivity)).trans ?_
  rw [← exp_add,← exp_add]
  have h : t + D*t + -a*t ≤ -(3/2*t) := by nlinarith only [mul_le_mul_of_nonneg_right ha ht',ht']
  rw [le_sub_iff_add_le]
  refine (add_le_add_right (exp_le_exp.mpr h) _).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

theorem carry_grade {t C B r : ℝ} {d n : ℕ} (ht : 2 ≤ t)
    (hc : 0 ≤ C) (hb : C ≤ B) (hr : r ≤ 1) (hn : 8*((d:ℝ)+1) ≤ n) :
    B * exp (3/4*(n:ℝ)*t) + C * exp (((n:ℝ)+d)*t) * r ≤
      B * exp (3/4*(n:ℝ)*(3/2*t)) := by
  have ht' : 0 ≤ t := by linarith
  have hb' := hc.trans hb
  have he : 2 ≤ exp t := by linarith [add_one_le_exp t]
  let z := (3/4*(n:ℝ)*(3/2)-1)*t
  have h₁ : exp (3/4*(n:ℝ)*t) ≤ exp z := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) d]) ht')
  have h₂ : exp (((n:ℝ)+d)*t) ≤ exp z := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith) ht')
  have h₃ := (mul_le_of_le_one_right (mul_nonneg hc (exp_pos _).le) hr).trans
    (mul_le_mul hb h₂ (exp_pos _).le hb')
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ hb') h₃).trans ?_
  rw [← mul_add,← two_mul]
  apply mul_le_mul_of_nonneg_left _ hb'
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
  rw [← exp_add]
  unfold z
  exact le_of_eq (congrArg exp (by ring))

end Manuscript.Hamilton
