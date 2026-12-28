import Manuscript.Hamilton.Rate
import Manuscript.Hamilton.Ball

/-! One finite high grade bounds an entire smoothed Newton orbit.
The radius of the neighborhood of targets uses only this grade and the residual grade. -/
noncomputable section
open Filter Set Real
open scoped Topology
namespace Manuscript.Hamilton

universe u v w z
variable {E : Type u} [AddCommGroup E] [Module ℝ E]
  {F : Type v} [AddCommGroup F] [Module ℝ F]
  {e : ℕ → Seminorm ℝ E} {f : ℕ → Seminorm ℝ F} {Φ : E → F} {p : E}
  {k m d : ℕ} {r : ℝ} {H : ℝ → E → F → E}

def orbit (H : ℝ → E → F → E) (p : E) (T : ℝ) (y : F) : ℕ → E
  | 0 => p
  | i+1 => let x := orbit H p T y i; x + H (scale T i) x y

def AdmissibleOrbit (e : ℕ → Seminorm ℝ E) (f : ℕ → Seminorm ℝ F)
    (Φ : E → F) (p : E) (k m : ℕ) (r T : ℝ) (H : ℝ → E → F → E) (y : F) : Prop :=
  2 ≤ T ∧ ∀ i : ℕ, let x := orbit H p T y i
    e m (x-p) ≤ r ∧ f k (y-Φ x) ≤ r ∧ f k (y-Φ x) ≤ 1

theorem find_scale (hr : 0 < r) (C : ℝ) :
    ∃ T : ℝ, 2 ≤ T ∧ C ≤ exp T ∧ exp (-T) ≤ r := by
  have h : Tendsto (fun t : ℝ => exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  obtain ⟨T,hT,he,h'⟩ := ((eventually_ge_atTop (2:ℝ)).and
    ((tendsto_exp_atTop.eventually (eventually_ge_atTop C)).and
      (h.eventually (gt_mem_nhds hr)))).exists
  exact ⟨T,hT,he,h'.le⟩

theorem exp_residual_le {a T t : ℝ} (ha : 1 ≤ a) (ht : T ≤ t) (hT : 2 ≤ T) :
    exp (-a*t) ≤ exp (-T) ∧ exp (-a*t) ≤ 1 := by
  have h := le_mul_of_one_le_left (by linarith : 0 ≤ t) ha
  exact ⟨exp_le_exp.mpr (by linarith),exp_le_one_iff.mpr (by linarith)⟩

theorem NewtonControl.start [UniformSpace F] (hc : NewtonControl e f Φ p k m d r H)
    (hf : tameSpace.{v,z} f) (hr : 0 < r) :
    ∃ T : ℝ, ∀ᶠ y in 𝓝 (Φ p),
      AdmissibleOrbit e f Φ p k m r T H y ∧
      ∀ i, f k (y-Φ (orbit H p T y i)) ≤ exp (-(8*(d:ℝ)+12)*scale T i) := by
  let a : ℝ := 8*(d:ℝ)+12
  have ha : 1 ≤ a := by unfold a; linarith [Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨n,hn,hg⟩ := choose_grade d a
  obtain ⟨C,hC,h⟩ := hc n hn
  let B := e n p + C
  let Y := 1 + f n (Φ p)
  have hC₀ : 0 ≤ C := by linarith
  have hB : C ≤ B := le_add_of_nonneg_left (apply_nonneg _ _)
  have hY : 0 ≤ Y := add_nonneg zero_le_one (apply_nonneg _ _)
  obtain ⟨T,hT,hcost,hsmall⟩ := find_scale hr (max C (C * (1+B+Y+1)))
  refine ⟨T,?_⟩
  filter_upwards [hf.ball_mem_nhds (Φ p) k (exp_pos (-a*T)),hf.ball_mem_nhds (Φ p) n zero_lt_one]
    with y hy hy'
  have hy₀ : f n y ≤ Y := by
    have hv : f n (y-Φ p) ≤ 1 := hy'
    have hh := map_add_le_add (f n) (y-Φ p) (Φ p)
    rw [sub_add_cancel] at hh
    exact hh.trans (add_le_add_right hv _)
  let X := orbit H p T y
  have induct (i : ℕ) :
      e m (X i-p) + exp (-(scale T i)) ≤ r ∧
      f k (y-Φ (X i)) ≤ exp (-a*scale T i) ∧
      e n (X i) ≤ B * exp (3/4*(n:ℝ)*scale T i) := by
    induction i with
    | zero =>
      simp only [X,orbit,scale,sub_self,map_zero,zero_add]
      refine ⟨hsmall,hy,?_⟩
      have : 0 < T := by linarith
      exact (le_add_of_nonneg_right hC₀).trans
        (le_mul_of_one_le_right (hC₀.trans hB) (one_le_exp_iff.mpr (by positivity)))
    | succ i ih =>
      let t := scale T i
      let x := X i
      let u := H t x y
      have ht : 2 ≤ t := hT.trans (scale_ge hT i)
      have hco := max_le_iff.mp (hcost.trans (exp_le_exp.mpr (scale_ge hT i)))
      have hres := exp_residual_le ha (scale_ge hT i) hT
      have hx : e m (x-p) ≤ r := (le_add_of_nonneg_right (exp_pos _).le).trans ih.1
      have hu : f k (y-Φ x) ≤ r := ih.2.1.trans (hres.1.trans hsmall)
      obtain ⟨hhi,hlo,he⟩ := h t (by linarith) x y hx hu
      have hs : e m u ≤ exp (-t) - exp (-(3/2*t)) :=
        hlo.trans (small_step ht hC₀ hco.1
          (by unfold a; linarith [Nat.cast_nonneg (α := ℝ) d] : (d:ℝ)+3 ≤ a)
          (apply_nonneg _ _) ih.2.1)
      have hv : e m (x+u-p) + exp (-(3/2*t)) ≤ r := by
        rw [add_sub_right_comm]
        have hw : e m (x-p) + exp (-t) ≤ r := ih.1
        linarith only [map_add_le_add (e m) (x-p) u,hw,hs]
      have hv' : e m (x+u-p) ≤ r := (le_add_of_nonneg_right (exp_pos _).le).trans hv
      refine ⟨hv,(he hv').trans ?_,(map_add_le_add (e n) x u).trans ((add_le_add ih.2.2 hhi).trans
        (carry_grade ht hC₀ hB (ih.2.1.trans hres.2) hg.1))⟩
      have hcost' : C*(1+B+f n y+1) ≤ exp t := by
        apply le_trans _ hco.2
        exact mul_le_mul_of_nonneg_left (by linarith only [hy₀]) hC₀
      refine (improve_rate ht hC₀ (hC₀.trans hB) (apply_nonneg _ _) (le_refl a)
        hg hcost' (apply_nonneg _ _) ih.2.1 ih.2.2).trans ?_
      change exp (-(a+1)*(3/2*t)) ≤ exp (-a*(3/2*t))
      rw [exp_le_exp]
      linarith
  refine ⟨⟨hT,fun i => ?_⟩,fun i => (induct i).2.1⟩
  obtain ⟨hx,hres,_⟩ := induct i
  obtain ⟨h₁,h₂⟩ := exp_residual_le ha (scale_ge hT i) hT
  exact ⟨(le_add_of_nonneg_right (exp_pos _).le).trans hx,hres.trans (h₁.trans hsmall),hres.trans h₂⟩

end Manuscript.Hamilton
