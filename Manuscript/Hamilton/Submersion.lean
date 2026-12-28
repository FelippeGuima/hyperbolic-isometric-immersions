import Manuscript.Hamilton.NewtonControl
import Manuscript.Hamilton.Limit

/-! The image of every neighborhood of the base point contains a neighborhood
of its value. The only high seminorm constraint on y is used to start the iteration. -/
noncomputable section
open Filter Set Real
open scoped Topology
namespace Manuscript.Hamilton

universe u v w z
variable {E : Type u} [AddCommGroup E] [Module ℝ E]
  {F : Type v} [AddCommGroup F] [Module ℝ F]
  {e : ℕ → Seminorm ℝ E} {f : ℕ → Seminorm ℝ F} {Φ : E → F} {p : E}
  {k m d : ℕ} {r : ℝ} {H : ℝ → E → F → E}

theorem smoothTameOn.continuousAt [TopologicalSpace E] [TopologicalSpace F]
    {p : ℕ → E → ℝ} {q : ℕ → F → ℝ} {U : Set E}
    (h : smoothTameOn p q U Φ) {x : E} (hx : x ∈ U) : ContinuousAt Φ x := by
  obtain ⟨ho,D,hD,_,ht⟩ := h
  let g : E → E × (Fin 0 → E) := fun y => (y,0)
  have hc : Continuous g := continuous_id.prodMk continuous_const
  have h₀ := (ht 0).1.continuousAt
    ((ho.prod isOpen_univ).mem_nhds (show g x ∈ U ×ˢ univ from ⟨hx,mem_univ _⟩))
  apply (h₀.comp hc.continuousAt).congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hx] with y hy
  exact (hD y hy 0).symm

theorem submersion_of_taylor [UniformSpace E] [UniformSpace F]
    (he : tameSpace.{u,w} e) (hf : tameSpace.{v,z} f)
    {U : Set E} (hU : IsOpen U) (hp : p ∈ U)
    (hΦ : smoothTameOn (fun n x => e n x) (fun n y => f n y) U Φ)
    (hR : ∃ (W : Set E) (R : E × F → E), IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧
      smoothTameOn (fun n t => e n t.1 + f n t.2) (fun n x => e n x) (W ×ˢ univ) R ∧
      ∀ q ∈ W, IsLinearMap ℝ (fun d => R (q,d)) ∧ ∀ d, hasVariation Φ q (R (q,d)) d)
    (ht : ∀ k : ℕ, ∃ m : ℕ, ∃ r > (0:ℝ), ∃ C > (0:ℝ), TaylorControl e f Φ p k m r C) :
    ∀ V ∈ 𝓝 p, Φ '' (V ∩ U) ∈ 𝓝 (Φ p) := by
  intro V hV
  obtain ⟨k,m,d,r,hr,H,hball,hsep,hc⟩ := newtonControl he hf p hU hp hΦ hR ht V hV
  obtain ⟨T,hT⟩ := hc.start hf hr
  refine Filter.mem_of_superset hT ?_
  intro y hy
  obtain ⟨x,hx,hy'⟩ := hc.solve he hf hsep
    (fun x hx => hΦ.continuousAt (hball x hx).2) hy.1 hy.2
  exact ⟨x,hball x hx,hy'⟩

end Manuscript.Hamilton
