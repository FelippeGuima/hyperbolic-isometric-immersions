import Manuscript.Hamilton.Smoothing

/-! Interpolation in a form adapted to the higher chain rule. A single
high norm controls each input derivative by the corresponding power of D. -/
noncomputable section
namespace Manuscript.Hamilton
open Real
universe u w
variable {E : Type u} [AddCommGroup E] [Module ℝ E] {p : ℕ → Seminorm ℝ E}
  {S : ℝ → E →ₗ[ℝ] E} {d b : ℕ}

theorem Smoothing.middle (hs : Smoothing p S d b)
    (hm : ∀ x, Monotone fun n => p n x) {R : ℝ} (hR : 1 ≤ R)
    (n i : ℕ) (hi : i ≤ n) :
    ∃ C ≥ (1:ℝ), ∀ x, p (b+d) x ≤ R → ∀ t ≥ (0:ℝ),
      p (n+(b+d)) x ≤ exp ((n:ℝ)*t) → p i x ≤ C * exp ((i:ℝ)*t) := by
  by_cases hlow : i ≤ b+d
  · refine ⟨R,hR,fun x hx t ht _ => ((hm _ hlow).trans hx).trans ?_⟩
    exact le_mul_of_one_le_right (zero_le_one.trans hR) (one_le_exp_iff.mpr (by positivity))
  obtain ⟨A,hA,h₁⟩ := hs i (by omega) (b+d) (by omega)
  obtain ⟨B,hB,h₂⟩ := hs i (by omega) (n+(b+d)) (by omega)
  have hR₀ := zero_le_one.trans hR
  refine ⟨A*R+B+1,le_add_of_nonneg_left (by positivity),?_⟩
  intro x hx t ht hn
  have hlo : max ((i:ℝ)-(b+d:ℕ)) 0 + d ≤ i := by
    have hz : ((b+d:ℕ):ℝ) ≤ i := by exact_mod_cast (le_of_not_ge hlow)
    rw [max_eq_left (sub_nonneg.mpr hz),Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) b]
  have hu : p i (S t x) ≤ A*R*exp ((i:ℝ)*t) := by
    rw [mul_right_comm]
    exact (h₁ t ht x).1.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlo ht)) hA.le)
      hx (apply_nonneg _ _) (by positivity))
  have hv : p i (x-S t x) ≤ B * exp ((i:ℝ)*t) := by
    refine ((h₂ t ht x).2 (by omega)).trans
      ((mul_le_mul_of_nonneg_left hn (by positivity)).trans ?_)
    rw [mul_assoc,← exp_add,← add_mul]
    apply mul_le_mul_of_nonneg_left _ hB.le
    rw [exp_le_exp]
    apply mul_le_mul_of_nonneg_right _ ht
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) b]
  refine (le_map_add_map_sub (p i) x (S t x)).trans ((add_le_add hu hv).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (exp_pos _).le

def ChainBounds (p : ℕ → Seminorm ℝ E) (m : ℕ) : Prop :=
  ∀ R ≥ (1:ℝ), ∀ n : ℕ, ∃ B ≥ (1:ℝ), ∀ x, p m x ≤ R →
    ∃ D ≥ (1:ℝ), D^n ≤ B * (1 + p (n+m) x) ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n → p i x ≤ D^i

theorem tameSpace.chainBounds [UniformSpace E] (he : tameSpace.{u,w} p) :
    ∃ m : ℕ, ChainBounds p m := by
  obtain ⟨S,d,b,h⟩ := he.smoothing
  refine ⟨b+d,fun R hR n => ?_⟩
  by_cases hn : n = 0
  · subst n
    refine ⟨1,le_rfl,fun x _ => ⟨1,le_rfl,?_,fun i hi hi' => by omega⟩⟩
    rw [pow_zero,one_mul]
    exact le_add_of_nonneg_right (apply_nonneg _ _)
  have hw (i : ℕ) := h.middle he.2.2.2.2.2.1 hR n (min i n) (min_le_right ..)
  choose C hc hh using hw
  let A := (∑ i ∈ Finset.range (n+1), C i) + 1
  have hA : 1 ≤ A := le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => zero_le_one.trans (hc i))
  refine ⟨A^n,one_le_pow₀ hA,fun x hx => ?_⟩
  let q := 1+p (n+(b+d)) x
  have hq : 1 ≤ q := le_add_of_nonneg_right (apply_nonneg _ _)
  let t := log q / (n:ℝ)
  have ht : 0 ≤ t := div_nonneg (log_nonneg hq) (by positivity)
  have heq : exp ((n:ℝ)*t) = q := by
    unfold t
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn),exp_log (zero_lt_one.trans_le hq)]
  refine ⟨A * exp t,one_le_mul_of_one_le_of_one_le hA (one_le_exp_iff.mpr ht),?_,?_⟩
  · rw [mul_pow,← exp_nat_mul,heq]
  intro i hi hi'
  have hp := hh i x hx t ht (by rw [heq]; exact le_add_of_nonneg_left zero_le_one)
  rw [min_eq_left hi',exp_nat_mul] at hp
  rw [mul_pow]
  have hle : C i ≤ A := (Finset.single_le_sum (f := C) (fun j _ => zero_le_one.trans (hc j))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi'))).trans (le_add_of_nonneg_right zero_le_one)
  exact hp.trans (mul_le_mul_of_nonneg_right
    (hle.trans (le_self_pow₀ hA (by omega))) (by positivity))

end Manuscript.Hamilton
