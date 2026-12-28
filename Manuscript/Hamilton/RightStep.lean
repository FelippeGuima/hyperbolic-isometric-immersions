import Manuscript.Hamilton.Ball
import Manuscript.Hamilton.Separation

/-! # Tame estimates for an unsmoothed right inverse

At a fixed low output grade, linearity in the residual turns the local tame
estimate into a homogeneous estimate. For the high grades we keep the local
tame estimate and insert the difference between the target and the current value. -/

noncomputable section
open Set Filter Topology
namespace Manuscript.Hamilton

universe u v w z
variable {E : Type u} [AddCommGroup E] [Module ℝ E]
  {F : Type v} [AddCommGroup F] [Module ℝ F]

theorem smoothTameOn.local_bound [TopologicalSpace E] [TopologicalSpace F]
    {p : ℕ → E → ℝ} {q : ℕ → F → ℝ} {U : Set E} {Φ : E → F}
    (hΦ : smoothTameOn p q U Φ) {x : E} (hx : x ∈ U) :
    ∃ V ∈ 𝓝 x, V ⊆ U ∧ ∃ d b : ℕ, ∀ n ≥ b,
      ∃ C > (0:ℝ), ∀ y ∈ V, q n (Φ y) ≤ C * (1 + p (n+d) y) := by
  obtain ⟨_,D,hD,_,ht⟩ := hΦ
  obtain ⟨N,hN,hNU,d,b,h⟩ := (ht 0).2 (x,0) ⟨hx,mem_univ _⟩
  let g : E → E × (Fin 0 → E) := fun y => (y,0)
  have hg : Continuous g := continuous_id.prodMk continuous_const
  have hs : g ⁻¹' N ⊆ U := fun _ hy => (hNU hy).1
  refine ⟨g ⁻¹' N,hg.continuousAt.preimage_mem_nhds hN,hs,d,b,?_⟩
  intro n hn
  obtain ⟨C,hC,hC'⟩ := h n hn
  refine ⟨C,hC,fun y hy => ?_⟩
  simpa [g, Function.uncurry, hD y (hs hy)] using hC' (g y) hy

theorem linear_bound_of_ball {e : Seminorm ℝ E} {f : Seminorm ℝ F} {R : F → E}
    (hR : IsLinearMap ℝ R) (hsep : ∀ z, f z = 0 → z = 0)
    {ρ A : ℝ} (hρ : 0 < ρ) (h : ∀ z, f z ≤ ρ → e (R z) ≤ A) (z : F) :
    e (R z) ≤ (A / ρ) * f z := by
  rcases (apply_nonneg f z).eq_or_lt with hz | hz
  · rw [hsep z hz.symm, hR.map_zero, map_zero, map_zero, mul_zero]
  · have ht : 0 < ρ / f z := div_pos hρ hz
    have h' := h ((ρ / f z) • z) (by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht, div_mul_cancel₀ _ hz.ne'])
    rw [hR.map_smul, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht] at h'
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
    rw [div_mul_eq_mul_div, div_le_iff₀ hz] at h'
    exact (mul_comm _ _).trans_le h'

variable {e : ℕ → Seminorm ℝ E} {f : ℕ → Seminorm ℝ F} {U : Set E} {Φ : E → F}

/-- Uniform estimates on a fixed neighborhood, at one low output grade l
and with one loss a for all high grades. -/
structure RightStep [TopologicalSpace F] (e : ℕ → Seminorm ℝ E) (f : ℕ → Seminorm ℝ F)
    (Φ : E → F) (R : E × F → E) (N : Set E) (l k a : ℕ) (ρ : ℝ) : Prop where
  variation : ∀ x ∈ N, ∀ z, hasVariation Φ x (R (x,z)) z
  low : ∃ C > (0:ℝ), ∀ x ∈ N, ∀ z, e l (R (x,z)) ≤ C * f k z
  high : ∀ j ≥ a, ∃ C > (0:ℝ), ∀ x ∈ N, ∀ y, f k (y - Φ x) ≤ ρ →
    e j (R (x,y - Φ x)) ≤ C * (1 + e (j+a) x + f (j+a) y)

variable [UniformSpace E] [UniformSpace F]

theorem rightStep_of_tame (he : tameSpace.{u,w} e) (hf : tameSpace.{v,z} f)
    {p : E} (hp : p ∈ U)
    (hΦ : smoothTameOn (fun n x => e n x) (fun n y => f n y) U Φ)
    {W : Set E} {R : E × F → E} (hpW : p ∈ W)
    (hR : smoothTameOn (fun n t => e n t.1 + f n t.2) (fun n x => e n x) (W ×ˢ univ) R)
    (hlin : ∀ q ∈ W, IsLinearMap ℝ (fun d => R (q,d)) ∧ ∀ d, hasVariation Φ q (R (q,d)) d)
    (l : ℕ) :
    ∃ k a : ℕ, ∃ ρ > (0:ℝ), ∃ N ∈ 𝓝 p, (∀ z, f k z = 0 → z = 0) ∧
      RightStep e f Φ R N l k a ρ := by
  have em := he.2.2.2.2.2.1
  have fm := hf.2.2.2.2.2.1
  obtain ⟨P,hP,_,dΦ,bΦ,hΦ'⟩ := hΦ.local_bound hp
  obtain ⟨Q,hQ,hQW,dR,bR,hR'⟩ := hR.local_bound (x := (p,0)) ⟨hpW,mem_univ _⟩
  obtain ⟨X,hX,Y,hY,hXY⟩ := mem_nhds_prod_iff.mp hQ
  obtain ⟨bY,ρ,hρ,hρ'⟩ := hf.ball hY
  obtain ⟨b₀,hsep⟩ := hf.separates
  let j₀ := max l bR
  let k := max (j₀+dR) (max bY b₀)
  let N := P ∩ X ∩ {x : E | e k (x-p) ≤ 1}
  have hN : N ∈ 𝓝 p := inter_mem (inter_mem hP hX) (he.ball_mem_nhds p k zero_lt_one)
  have hk := hsep k (by unfold k; omega)
  have hw (x : E) (hx : x ∈ N) : x ∈ W :=
    (hQW (hXY (show (x,(0:F)) ∈ X ×ˢ Y from ⟨hx.1.2,mem_of_mem_nhds hY⟩))).1
  have hq (x : E) (hx : x ∈ N) (z : F) (hz : f k z ≤ ρ) : (x,z) ∈ Q := by
    apply hXY
    refine ⟨hx.1.2,hρ' z ?_⟩
    rw [sub_zero]
    exact (fm z (show bY ≤ k by unfold k; omega)).trans hz
  refine ⟨k,dR+dΦ+bΦ+bR,ρ,hρ,N,hN,hk,fun x hx => (hlin x (hw x hx)).2,?_,?_⟩
  · obtain ⟨C,hC,hC'⟩ := hR' j₀ (le_max_right ..)
    have hp0 := apply_nonneg (e k) p
    refine ⟨C * (1 + (e k p + 1 + ρ)) / ρ,by positivity,?_⟩
    intro x hx z
    refine linear_bound_of_ball (hlin x (hw x hx)).1 hk hρ ?_ z
    intro u hu
    have hx' : e k x ≤ e k p + 1 :=
      (le_map_add_map_sub _ _ _).trans (add_le_add le_rfl hx.2)
    have hle : j₀+dR ≤ k := le_max_left ..
    refine (em _ (show l ≤ j₀ from le_max_left ..)).trans ((hC' (x,u) (hq x hx u hu)).trans ?_)
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (add_le_add ((em x hle).trans hx') ((fm u hle).trans hu))) hC.le
  · intro j hj
    obtain ⟨C,hC,hC'⟩ := hR' j (by omega)
    obtain ⟨D,hD,hD'⟩ := hΦ' (j+dR) (by omega)
    refine ⟨C * (1 + D),by positivity,?_⟩
    intro x hx y hy
    let n := j+(dR+dΦ+bΦ+bR)
    have h₁ : e (j+dR) x ≤ e n x := em x (by unfold n; omega)
    have h₂ : f (j+dR) y ≤ f n y := fm y (by unfold n; omega)
    have h₃ : f (j+dR) (Φ x) ≤ D * (1 + e n x + f n y) := by
      refine (hD' x hx.1.1).trans (mul_le_mul_of_nonneg_left ?_ hD.le)
      exact (add_le_add le_rfl (em x (show j+dR+dΦ ≤ n by unfold n; omega))).trans
        (le_add_of_nonneg_right (apply_nonneg _ _))
    refine (hC' (x,y-Φ x) (hq x hx _ hy)).trans ?_
    rw [mul_assoc C]
    apply mul_le_mul_of_nonneg_left _ hC.le
    change 1 + (e (j+dR) x + f (j+dR) (y-Φ x)) ≤ (1+D)*(1+e n x+f n y)
    linarith only [h₁,h₂,h₃,map_sub_le_add (f (j+dR)) y (Φ x)]

end Manuscript.Hamilton
