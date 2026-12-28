import HyperbolicSpace.SolveControl
import HyperbolicSpace.Stability

/-! Extract a single threshold and constant for all normalized right hand
sides, and spend four equal gaps to estimate the correction through order 3. -/

noncomputable section
open Filter
open scoped ContDiff
namespace HyperbolicSpace.Annulus

/-- Data used in the estimate. The size of the forcing has been normalized to one. -/
structure Input (M : ℝ) where
  A : ℝ
  J : Surface
  H : Tensor
  surface : SurfaceControl A M J
  guard : Guard M J
  equivariant : IsEquivariant J
  periodic : IsPeriodic J
  invariant : IsInvariant H
  periodicH : ∀ i, IsPeriodic (H i)
  data : ∀ i, Control A 1 (H i)

namespace Input

variable {M : ℝ}

def scales (M : ℝ) : Filter (Input M) := comap Input.A atTop

theorem regular (hM : 0 ≤ M) : RegularFamily (scales M) Input.A Input.J := by
  refine ⟨tendsto_comap, .of_forall fun t => t.surface.smooth, ?_, ?_, ?_⟩
  · exact fun i l hl => ⟨M,hM,.of_forall fun t => t.surface i l hl⟩
  · exact ⟨M,hM,.of_forall fun t p => (t.guard p).1⟩
  · exact ⟨M,hM,.of_forall fun t p => (t.guard p).2⟩

theorem bound (hM : 0 ≤ M) (i : Fin 4) :
    OneLoss (scales M) Input.A (fun t p => linearInverse t.J t.H p i) :=
  (regular hM).inverse_bound (H := Input.H)
    (fun i => ⟨1, zero_le_one, .of_forall fun t => t.data i⟩)
    (.of_forall fun t => ⟨t.equivariant,t.periodic,t.invariant,t.periodicH⟩) i

theorem common_bound (hM : 0 ≤ M) :
    ∃ A₀ C : ℝ, 1 ≤ A₀ ∧ 0 ≤ C ∧ ∀ t : Input M, A₀ ≤ t.A →
      ∀ (i : Fin 4) (s : ℝ), 0 < s →
        Control (t.A+s) (C * Real.exp (t.A+t.A^2/s)) (fun p => linearInverse t.J t.H p i) := by
  choose c hc he using bound hM
  have hev := eventually_all.mpr he
  obtain ⟨A₀,hA⟩ := eventually_atTop.1 (eventually_comap.mp hev)
  refine ⟨max A₀ 1, ∑ i, c i, le_max_right _ _, Finset.sum_nonneg (fun i _ => hc i), ?_⟩
  intro t h i u hu
  exact (hA _ ((le_max_left _ _).trans h) t rfl i _ hu).mono
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => hc j)
      (Finset.mem_univ i)) (Real.exp_pos _).le)

end Input

theorem Control.word {f : Scalar} {x y s C : ℝ}
    (hf : Control x C f) (hx : 0 ≤ x) (hs : 0 < s)
    (l : List Bool) (hy : x + l.length * s ≤ y) :
    Control y (C * Real.exp (l.length * (y+y^2/s))) (pd l f) := by
  induction l generalizing x C f with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, zero_mul, add_zero, Real.exp_zero,
      mul_one, pd_nil] at hy ⊢
    exact hf.raise hy
  | cons i l ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one] at hy ⊢
    have hy' : x ≤ y := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) l.length) hs.le]
    have h := ih (hf.partialD i hs) (by positivity) (by linarith)
    refine h.mono ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hf.nonneg
    linarith [div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hy' 2) hs.le]

private theorem loss_budget {C A y s : ℝ} (hc : 0 ≤ C) (ha : 1 ≤ A)
    (hy : A ≤ y) (hs : 0 < s) (hs' : s ≤ 1) (n : ℕ) (hn : n ≤ 3) :
    9 * (C * Real.exp (A+A^2/(s/4)) * Real.exp (n * (y+y^2/(s/4)))) ≤
      Real.exp ((9*C + 4*(y+4*y^2))/s) := by
  have hp : 0 ≤ y := by linarith
  have hn' : (n:ℝ) ≤ 3 := by exact_mod_cast hn
  rw [← mul_assoc, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show 9*C ≤ Real.exp (9*C) by linarith [Real.add_one_le_exp (9*C)])
    (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h₁ := pow_le_pow_left₀ (by linarith : 0 ≤ A) hy 2
  have h₂ : 0 ≤ y+y^2/(s/4) := by positivity
  have h₃ := mul_le_mul_of_nonneg_right hn' h₂
  have h₄ := div_le_div_of_nonneg_right h₁ (by positivity : 0 ≤ s/4)
  have h₅ : 9*C + 4*(y+y^2/(s/4)) ≤ (9*C + 4*(y+4*y^2))/s := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hs' hc, mul_le_mul_of_nonneg_left hs' hp]
  linarith

/-- For all normalized data in a fixed bounded family, the cost from
scale A to scale A+s is at most exp(K/s). The factor 9 allows for two
scalar multiplications in the subsequent normalization of the error. -/
theorem inverse_estimate (M : ℝ) (hM : 0 ≤ M) (Amin : ℝ) :
    ∃ A₀ K : ℝ, 1 ≤ A₀ ∧ Amin ≤ A₀ ∧ 0 ≤ K ∧
      ∀ (t : Input M) (s : ℝ), A₀ ≤ t.A → 0 < s → t.A+s ≤ A₀+1 →
      SurfaceControl (t.A+s) (Real.exp (K/s) / 9) (linearInverse t.J t.H) := by
  obtain ⟨a,C,ha,hc,h⟩ := Input.common_bound hM
  let A₀ := max a Amin
  let b := A₀ + 1
  have ha' : 1 ≤ A₀ := ha.trans (le_max_left _ _)
  have hb : 0 ≤ b := by unfold b; linarith
  refine ⟨A₀, 9*C + 4*(b+4*b^2), ha', le_max_right _ _, by positivity, ?_⟩
  intro t s ht hs hy i l hl
  have h₁ : 1 ≤ t.A := ha'.trans ht
  have h₂ : 0 < s/4 := by positivity
  have hn : (l.length : ℝ) ≤ 3 := by exact_mod_cast hl
  have h₃ := h t ((le_max_left _ _).trans ht) i (s/4) h₂
  refine (h₃.word (y := t.A+s) (by linarith) h₂ l (by nlinarith)).mono ?_
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 9), mul_comm _ 9]
  refine (loss_budget hc h₁ (le_add_of_nonneg_right hs.le) hs (by linarith) _ hl).trans ?_
  apply Real.exp_monotone
  apply div_le_div_of_nonneg_right _ hs.le
  have hh : t.A + s ≤ b := hy
  nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ t.A+s) hh 2]

end HyperbolicSpace.Annulus
