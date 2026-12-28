import Manuscript.Hamilton.StepBounds

/-! # Choice of a smoothed Newton correction near the base point

The order k of the residual is fixed before invoking the Taylor estimate.
After choosing the Taylor grade, shrink one neighborhood to keep both the
inverse estimates and the required target neighborhood valid. -/

noncomputable section
open Set Filter Topology
namespace Manuscript.Hamilton

universe u v w z
variable {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  {F : Type v} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  {e : ℕ → Seminorm ℝ E} {f : ℕ → Seminorm ℝ F} {U : Set E} {Φ : E → F}

theorem TaylorControl.mono (he : tameSpace.{u,w} e) {p : E} {k i m : ℕ}
    {r R C : ℝ} (ht : TaylorControl e f Φ p k i R C) (hC : 0 ≤ C)
    (him : i ≤ m) (hr : r ≤ R) : TaylorControl e f Φ p k m r C := by
  have h (x : E) : e i x ≤ e m x := he.2.2.2.2.2.1 x him
  intro x a v z hx hxa hv
  exact (ht x a v z ((h _).trans (hx.trans hr)) ((h _).trans (hxa.trans hr)) hv).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add (pow_le_pow_left₀ (apply_nonneg _ _) (h a) 2) (h _)) hC)

/-- Choose a single correction map, radius, and loss for all high grades. -/
theorem newtonControl (he : tameSpace.{u,w} e) (hf : tameSpace.{v,z} f)
    (p : E) (hU : IsOpen U) (hp : p ∈ U)
    (hΦ : smoothTameOn (fun n x => e n x) (fun n y => f n y) U Φ)
    (hR : ∃ (W : Set E) (R : E × F → E), IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧
      smoothTameOn (fun n t => e n t.1 + f n t.2) (fun n x => e n x) (W ×ˢ univ) R ∧
      ∀ q ∈ W, IsLinearMap ℝ (fun d => R (q,d)) ∧ ∀ d, hasVariation Φ q (R (q,d)) d)
    (ht : ∀ k : ℕ, ∃ m : ℕ, ∃ r > (0:ℝ), ∃ C > (0:ℝ), TaylorControl e f Φ p k m r C)
    (V : Set E) (hV : V ∈ 𝓝 p) :
    ∃ k m d : ℕ, ∃ r > (0:ℝ), ∃ H : ℝ → E → F → E,
      (∀ x, e m (x-p) ≤ r → x ∈ V ∩ U) ∧ (∀ z, f k z = 0 → z = 0) ∧
      NewtonControl e f Φ p k m d r H := by
  obtain ⟨S,s,b,hs⟩ := he.smoothing
  obtain ⟨W,R,_,hpW,_,hR',hlin⟩ := hR
  obtain ⟨k,a,ρ,hρ,N,hN,hsep,hright⟩ := rightStep_of_tame he hf hp hΦ hpW hR' hlin b
  obtain ⟨i,τ,hτ,T,hT,htay⟩ := ht k
  obtain ⟨j,δ,hδ,hball⟩ := he.ball (inter_mem (inter_mem hV (hU.mem_nhds hp)) hN)
  let m := max b (max i j)
  let r := min ρ (min τ δ)
  have hr : 0 < r := lt_min hρ (lt_min hτ hδ)
  have hmem (x : E) (hx : e m (x-p) ≤ r) : x ∈ (V ∩ U) ∩ N :=
    hball x ((he.2.2.2.2.2.1 _ (show j ≤ m by unfold m; omega)).trans
      (hx.trans ((min_le_right ..).trans (min_le_right ..))))
  have htm : TaylorControl e f Φ p k m r T :=
    htay.mono he hT.le (by unfold m; omega) ((min_le_right ..).trans (min_le_left ..))
  refine ⟨k,m,m+s+2*a,r,hr,fun t x y => S t (R (x,y-Φ x)),
    fun x hx => (hmem x hx).1,hsep,?_⟩
  exact hright.newtonControl hs (show b ≤ m from le_max_left ..) (min_le_left ..)
    (fun x hx => (hmem x hx).2) hT htm

end Manuscript.Hamilton
