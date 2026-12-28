import Manuscript.Hamilton.Data

/-!
The algebraic input for a tame grading in §8. Monotonicity and a
sequence-space retraction suffice, before any topology is chosen.
-/

noncomputable section
namespace Manuscript.Hamilton

universe u v w z

def BareTame {E : Type u} [AddCommGroup E] [Module ℝ E]
    (p : ℕ → Seminorm ℝ E) : Prop :=
  (∀ x : E, Monotone (fun n => p n x)) ∧
  ∃ (B : Type w) (_ : NormedAddCommGroup B) (_ : NormedSpace ℝ B) (_ : CompleteSpace B)
    (i : E →ₗ[ℝ] (ℕ → B)) (r : (ℕ → B) → E),
    (∀ x, fast (i x)) ∧ Function.LeftInverse r i ∧
    (∀ x y, fast x → fast y → ∀ c : ℝ, r (c • x + y) = c • r x + r y) ∧
    (∃ d b : ℕ, ∀ n ≥ b, ∃ C : ℝ, 0 < C ∧
      ∀ x, weight n (i x) ≤ C * p (n + d) x) ∧
    (∃ d b : ℕ, ∀ n ≥ b, ∃ C : ℝ, 0 < C ∧
      ∀ x, fast x → p n (r x) ≤ C * weight (n + d) x)

variable {E : Type u} [AddCommGroup E] [Module ℝ E]
  {F : Type v} [AddCommGroup F] [Module ℝ F]
  {p : ℕ → Seminorm ℝ E} {q : ℕ → Seminorm ℝ F}

def sumGrading (p : ℕ → Seminorm ℝ E) (q : ℕ → Seminorm ℝ F) (n : ℕ) :
    Seminorm ℝ (E × F) :=
  (p n).comp (LinearMap.fst ℝ E F) + (q n).comp (LinearMap.snd ℝ E F)

@[simp] theorem sumGrading_apply (n : ℕ) (x : E × F) :
    sumGrading p q n x = p n x.1 + q n x.2 := rfl

theorem tameSpace.bare [UniformSpace E] (h : tameSpace.{u,w} p) :
    BareTame.{u,w} p := h.2.2.2.2.2

theorem BareTame.summand (h : BareTame.{u,w} p)
    (hm : ∀ x : F, Monotone (fun n => q n x))
    (i : F →ₗ[ℝ] E) (r : E →ₗ[ℝ] F) (hri : Function.LeftInverse r i)
    (hi : ∃ d b : ℕ, ∀ n ≥ b, ∃ C : ℝ, 0 < C ∧ ∀ x, p n (i x) ≤ C * q (n+d) x)
    (hr : ∃ d b : ℕ, ∀ n ≥ b, ∃ C : ℝ, 0 < C ∧ ∀ x, q n (r x) ≤ C * p (n+d) x) :
    BareTame.{v,w} q := by
  obtain ⟨_, B, _, _, _, I, R, hf, hl, hR, ⟨d,b,h₁⟩, ⟨D,B₀,h₂⟩⟩ := h
  obtain ⟨a,c,h₃⟩ := hi
  obtain ⟨A,C,h₄⟩ := hr
  refine ⟨hm, B, inferInstance, inferInstance, inferInstance, I.comp i, fun x => r (R x),
    fun x => hf (i x), fun x => ?_, fun x y hx hy t => ?_, ?_, ?_⟩
  · exact (congrArg r (hl (i x))).trans (hri x)
  · simp only [hR x y hx hy t, map_add, map_smul]
  · refine ⟨d+a, max b c, fun n hn => ?_⟩
    obtain ⟨u, hu, hU⟩ := h₁ n (by omega)
    obtain ⟨v, hv, hV⟩ := h₃ (n+d) (by omega)
    refine ⟨u*v, mul_pos hu hv, fun x => ?_⟩
    rw [← Nat.add_assoc, mul_assoc]
    exact (hU (i x)).trans (mul_le_mul_of_nonneg_left (hV x) hu.le)
  · refine ⟨A+D, max B₀ C, fun n hn => ?_⟩
    obtain ⟨u, hu, hU⟩ := h₄ n (by omega)
    obtain ⟨v, hv, hV⟩ := h₂ (n+A) (by omega)
    refine ⟨u*v, mul_pos hu hv, fun x hx => ?_⟩
    rw [← Nat.add_assoc, mul_assoc]
    exact (hU (R x)).trans (mul_le_mul_of_nonneg_left (hV x hx) hu.le)

variable {B : Type w} [NormedAddCommGroup B] {x y : ℕ → B}

theorem fast.sub (hx : fast x) (hy : fast y) : fast (x-y) := by
  intro n
  refine ((hx n).add (hy n)).of_nonneg_of_le (fun _ => by positivity) ?_
  intro i
  simp only [Pi.sub_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le

theorem fast.weight_mono (hx : fast x) : Monotone (fun n => weight n x) := by
  intro n m h
  refine (hx n).tsum_le_tsum ?_ (hx m)
  intro i
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity))) (norm_nonneg _)

theorem weight_nonneg (n : ℕ) (x : ℕ → B) : 0 ≤ weight n x :=
  tsum_nonneg fun _ => by positivity

theorem fast.coord_le_weight_zero (hx : fast x) (j : ℕ) : ‖x j‖ ≤ weight 0 x := by
  simpa [weight] using (hx 0).le_tsum j (fun _ _ => by positivity)

end Manuscript.Hamilton
