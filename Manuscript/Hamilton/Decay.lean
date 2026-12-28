import Manuscript.Hamilton.Orbit

/-! Bootstrapping the decay rate costs one new high grade each time.
Only the first estimate requires a restriction on the target. -/
noncomputable section
open Filter Set Real
open scoped Topology
namespace Manuscript.Hamilton

universe u v w z
variable {E : Type u} [AddCommGroup E] [Module ℝ E]
  {F : Type v} [AddCommGroup F] [Module ℝ F]
  {e : ℕ → Seminorm ℝ E} {f : ℕ → Seminorm ℝ F} {Φ : E → F} {p : E}
  {k m d : ℕ} {r : ℝ} {H : ℝ → E → F → E}

variable {T : ℝ} {y : F}

theorem NewtonControl.gain (hc : NewtonControl e f Φ p k m d r H)
    (ho : AdmissibleOrbit e f Φ p k m r T H y)
    {a : ℝ} (ha : 8*(d:ℝ)+12 ≤ a)
    (hr : ∀ᶠ i in atTop, f k (y-Φ (orbit H p T y i)) ≤ exp (-a*scale T i)) :
    ∀ᶠ i in atTop, f k (y-Φ (orbit H p T y i)) ≤ exp (-(a+1)*scale T i) := by
  obtain ⟨n,hn,hg⟩ := choose_grade d a
  obtain ⟨C,hC,h⟩ := hc n hn
  let X := orbit H p T y
  let B := e n p + C
  have hC₀ : 0 ≤ C := by linarith
  have hB : C ≤ B := le_add_of_nonneg_left (apply_nonneg _ _)
  have ht (i : ℕ) := ho.1.trans (scale_ge ho.1 i)
  have hhi (i : ℕ) : e n (X i) ≤ B * exp (3/4*(n:ℝ)*scale T i) := by
    induction i with
    | zero =>
      have hT := ho.1
      have hT₀ : 0 < T := by linarith
      exact (le_add_of_nonneg_right hC₀).trans
        (le_mul_of_one_le_right (hC₀.trans hB) (one_le_exp_iff.mpr
          (show 0 ≤ 3/4*(n:ℝ)*T by positivity)))
    | succ i ih =>
      obtain ⟨hx,hr₀,hr₁⟩ := ho.2 i
      have he := (h (scale T i) (by linarith [ht i]) (X i) y hx hr₀).1
      exact (map_add_le_add (e n) (X i) (H (scale T i) (X i) y)).trans
        ((add_le_add ih he).trans (carry_grade (ht i) hC₀ hB hr₁ hg.1))
  have htend := tendsto_exp_atTop.comp (scale_top ho.1)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hr.and (htend.eventually (eventually_ge_atTop (C*(1+B+f n y+1)))))
  refine eventually_atTop.mpr ⟨N+1,?_⟩
  rintro (_|i) hi
  · omega
  obtain ⟨hres,hcost⟩ := hN i (by omega)
  obtain ⟨hx,hr₀,_⟩ := ho.2 i
  have hh := (h (scale T i) (by linarith [ht i]) (X i) y hx hr₀).2.2 (ho.2 (i+1)).1
  exact hh.trans (improve_rate (ht i) hC₀ (hC₀.trans hB)
    (apply_nonneg _ _) ha hg hcost (apply_nonneg _ _) hres (hhi i))

def Rapid (f : ℕ → Seminorm ℝ F) (Φ : E → F) (p : E) (k d : ℕ) (T : ℝ)
    (H : ℝ → E → F → E) (y : F) : Prop :=
  ∀ j : ℕ, ∀ᶠ i in atTop,
    f k (y-Φ (orbit H p T y i)) ≤ exp (-(8*(d:ℝ)+12+j)*scale T i)

theorem NewtonControl.rapid (hc : NewtonControl e f Φ p k m d r H)
    (ho : AdmissibleOrbit e f Φ p k m r T H y)
    (hr : ∀ i, f k (y-Φ (orbit H p T y i)) ≤ exp (-(8*(d:ℝ)+12)*scale T i)) :
    Rapid f Φ p k d T H y := by
  intro j
  induction j with
  | zero => simpa using (Eventually.of_forall hr : ∀ᶠ i in atTop, _)
  | succ j ih =>
    simpa only [Nat.cast_succ,← add_assoc] using hc.gain ho
      (le_add_of_nonneg_right (Nat.cast_nonneg j)) ih

theorem NewtonControl.step_bound (hc : NewtonControl e f Φ p k m d r H)
    (ho : AdmissibleOrbit e f Φ p k m r T H y)
    (hr : Rapid f Φ p k d T H y) (n : ℕ) (hn : d ≤ n) :
    ∀ᶠ i in atTop, e n (orbit H p T y (i+1) - orbit H p T y i) ≤
      exp (-scale T i) - exp (-scale T (i+1)) := by
  obtain ⟨C,hC,h⟩ := hc n hn
  filter_upwards [hr n,(tendsto_exp_atTop.comp (scale_top ho.1)).eventually
    (eventually_ge_atTop C)] with i hi hi'
  obtain ⟨hx,hr₀,_⟩ := ho.2 i
  have ht := ho.1.trans (scale_ge ho.1 i)
  rw [orbit,add_sub_cancel_left]
  refine (h _ (by linarith : 0 ≤ scale T i) _ _ hx hr₀).1.trans ?_
  exact small_step ht (by linarith) hi' (by linarith [Nat.cast_nonneg (α := ℝ) d])
    (apply_nonneg _ _) hi

end Manuscript.Hamilton
