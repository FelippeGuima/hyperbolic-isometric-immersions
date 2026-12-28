import Manuscript.Hamilton.Smoothing
import Manuscript.Hamilton.Step
import Manuscript.Hamilton.RightStep

/-! # Bounds for a smoothed Newton correction

Both estimates apply to the same truncated right inverse. Choose d large
enough to absorb the fixed losses before allowing the high grade n to vary. -/

noncomputable section
open Set Real
namespace Manuscript.Hamilton

universe u v

private theorem absorb {x y z C L a A t : ℝ} (hC : 0 < C) (hL : 0 < L)
    (ha : a ≤ A) (ht : 0 ≤ t) (hz : 0 ≤ z)
    (h : x ≤ C * exp (a*t) * y) (hy : y ≤ L * z) :
    x ≤ C * L * exp (A*t) * z := by
  calc
    x ≤ C * exp (a*t) * (L * z) := h.trans (mul_le_mul_of_nonneg_left hy (by positivity))
    _ = C * L * exp (a*t) * z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha ht)) (by positivity)) hz

variable {E : Type u} [AddCommGroup E] [Module ℝ E] {e : ℕ → Seminorm ℝ E}
  {S : ℝ → E →ₗ[ℝ] E} {s b : ℕ}

theorem Smoothing.step_size (hs : Smoothing e S s b) {n : ℕ} (hn : b ≤ n)
    {L : ℝ} (hL : 0 < L) :
    ∃ C > (0:ℝ), ∀ A : ℝ, (n:ℝ)+s ≤ A → ∀ t ≥ (0:ℝ), ∀ v z, 0 ≤ z → e b v ≤ L*z →
      e n (S t v) ≤ C * exp (A*t) * z := by
  obtain ⟨C,hC,h⟩ := hs n hn b le_rfl
  refine ⟨C*L,mul_pos hC hL,fun A hA t ht v z hz hv => ?_⟩
  have hle : max ((n:ℝ)-b) 0 + s ≤ A := by
    refine le_trans (add_le_add_right (max_le ?_ (Nat.cast_nonneg _)) _) hA
    exact sub_le_self _ (Nat.cast_nonneg _)
  exact absorb hC hL hle ht hz (h t ht v).1 hv

theorem Smoothing.step_tail (hs : Smoothing e S s b) {m j : ℕ} (hm : b ≤ m)
    (hj : m+s ≤ j) {L : ℝ} (hL : 0 < L) :
    ∃ C > (0:ℝ), ∀ A : ℝ, (m:ℝ)-j+s ≤ A → ∀ t ≥ (0:ℝ), ∀ v z, 0 ≤ z → e j v ≤ L*z →
      e m (S t v - v) ≤ C * exp (A*t) * z := by
  obtain ⟨C,hC,h⟩ := hs m hm j (by omega)
  refine ⟨C*L,mul_pos hC hL,fun A hA t ht v z hz hv => ?_⟩
  rw [← neg_sub v (S t v), map_neg_eq_map]
  exact absorb hC hL hA ht hz ((h t ht v).2 hj) hv

private theorem residual_estimate {h q T A B C α β z w : ℝ}
    (hT : 0 < T) (h₁ : T*A^2 ≤ C) (h₂ : T*B ≤ C) (hw : 0 ≤ w)
    (hh : 0 ≤ h) (hs : h ≤ A * exp α * z) (ht : q ≤ B * exp β * w) :
    T * (h^2 + q) ≤ C * (exp β * w + exp (2*α) * z^2) := by
  have he : exp (2*α) = (exp α)^2 := by rw [two_mul, exp_add, sq]
  calc
    T * (h^2 + q) ≤ T * ((A * exp α * z)^2 + B * exp β * w) :=
      mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ hh hs 2) ht) hT.le
    _ = T*B * (exp β * w) + T*A^2 * (exp (2*α) * z^2) := by rw [he]; ring
    _ ≤ _ := by
      rw [mul_add C]
      exact add_le_add (mul_le_mul_of_nonneg_right h₂ (by positivity))
        (mul_le_mul_of_nonneg_right h₁ (by positivity))

variable {F : Type v} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  {f : ℕ → Seminorm ℝ F} {Φ : E → F} {R : E × F → E} {N : Set E}
  {k a : ℕ} {ρ : ℝ}

/-- Upgrade the right inverse and one fixed Taylor estimate to all Newton
bounds. The smoothed direction is independent of the grade n. -/
theorem RightStep.newtonControl (hr : RightStep e f Φ R N b k a ρ)
    (hs : Smoothing e S s b) {p : E} {m : ℕ} (hm : b ≤ m)
    {r T : ℝ} (hrρ : r ≤ ρ) (hN : ∀ x, e m (x-p) ≤ r → x ∈ N)
    (hT : 0 < T) (htay : TaylorControl e f Φ p k m r T) :
    NewtonControl e f Φ p k m (m+s+2*a) r (fun t x y => S t (R (x, y-Φ x))) := by
  let d := m+s+2*a
  obtain ⟨L,hL,hlo⟩ := hr.low
  obtain ⟨B,hB,hB'⟩ := hs.step_size hm hL
  intro n hn
  let j := n-a
  have hja : a ≤ j := by unfold j; omega
  have hjm : m+s ≤ j := by unfold j; omega
  obtain ⟨D,hD,hhi⟩ := hr.high j hja
  rw [show j+a = n by unfold j; omega] at hhi
  obtain ⟨A,hA,hA'⟩ := hs.step_size (show b ≤ n by omega) hL
  obtain ⟨G,hG,hG'⟩ := hs.step_tail hm hjm hD
  let C := max 1 (max A (max B (max (T*B^2) (T*G))))
  have hc : 1 ≤ C ∧ A ≤ C ∧ B ≤ C ∧ T*B^2 ≤ C ∧ T*G ≤ C := by
    unfold C
    simp
  refine ⟨C,hc.1,?_⟩
  intro t ht x y hx hy
  let z := y-Φ x
  let v := R (x,z)
  let h := S t v
  let w := 1 + e n x + f n y
  have hx' := hN _ hx
  have hw : 0 ≤ w := add_nonneg (add_nonneg zero_le_one (apply_nonneg _ _)) (apply_nonneg _ _)
  have hz := apply_nonneg (f k) z
  have hv : e b v ≤ L * f k z := hlo x hx' z
  have hsize : e m h ≤ B * exp ((d:ℝ)*t) * f k z :=
    hB' d (by exact_mod_cast (show m+s ≤ d by unfold d; omega)) t ht v _ hz hv
  have hlarge : e n h ≤ A * exp (((n:ℝ)+d)*t) * f k z :=
    hA' ((n:ℝ)+d) (by exact_mod_cast (show n+s ≤ n+d by unfold d; omega)) t ht v _ hz hv
  refine ⟨hlarge.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc.2.1 (exp_pos _).le) hz),hsize.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc.2.2.1 (exp_pos _).le) hz),?_⟩
  intro hxh
  have hexp : (m:ℝ)-j+s ≤ (d:ℝ)-n := by
    have hja' : (j:ℝ)+a = n := by exact_mod_cast (show j+a = n by unfold j; omega)
    unfold d
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) a]
  have htail : e m (h-v) ≤ G * exp (((d:ℝ)-n)*t) * w :=
    hG' _ hexp t ht v w hw (hhi x hx' y (hy.trans hrρ))
  have hres := htay x h v z hx hxh (hr.variation x hx' z)
  change f k (y-Φ (x+h)) ≤ C *
    (exp (((d:ℝ)-n)*t) * w + exp ((2*(d:ℝ))*t) * (f k z)^2)
  rw [show y-Φ (x+h) = -(Φ (x+h) - Φ x - z) by unfold z; abel, map_neg_eq_map, mul_assoc 2]
  exact hres.trans (residual_estimate hT hc.2.2.2.1 hc.2.2.2.2 hw
    (apply_nonneg _ _) hsize htail)

end Manuscript.Hamilton
