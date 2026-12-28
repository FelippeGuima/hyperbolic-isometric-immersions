import Manuscript.Hamilton.Ball
import Manuscript.Hamilton.Step
import Manuscript.Hamilton.TaylorLines

/-!
Local Taylor control for a smooth tame map. For each fixed output
grade, joint continuity of the derivatives on the diagonal supplies
one input grade and a common neighborhood for all scalar tests.
-/

noncomputable section
open Set Filter Topology
namespace Manuscript.Hamilton

universe u v w z
variable {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  {F : Type v} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  {e : ℕ → Seminorm ℝ E} {f : ℕ → Seminorm ℝ F} {U : Set E} {Φ : E → F}

namespace Taylor

private theorem derivatives [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {p : E} (hU : IsOpen U) (hp : p ∈ U)
    (hΦ : smoothTameOn (fun n x => e n x) (fun n y => f n y) U Φ) :
    ∃ D H : E → E → F, ContinuousAt (Function.uncurry D) (p, 0) ∧
      ContinuousAt (Function.uncurry H) (p, 0) ∧
      ∀ L : F →L[ℝ] ℝ, LineData U (fun y => L (Φ y))
        (fun y v => L (D y v)) (fun y v => L (H y v)) := by
  obtain ⟨_, J, hzero, hd, hc⟩ := hΦ
  let A (n : ℕ) (x h : E) := J n x (fun _ => h)
  have hA (n : ℕ) : ContinuousAt (Function.uncurry (A n)) (p, 0) := by
    let g (u : E × E) : E × (Fin n → E) := (u.1, fun _ => u.2)
    have hg : Continuous g := by unfold g; fun_prop
    have hm : U ×ˢ (univ : Set (Fin n → E)) ∈ 𝓝 (g (p, 0)) :=
      prod_mem_nhds (hU.mem_nhds hp) univ_mem
    exact ((hc n).1.continuousAt hm).comp hg.continuousAt
  have hcons (n : ℕ) (h : E) :
      (Fin.cons h (fun _ : Fin n => h) : Fin (n+1) → E) = fun _ => h := by
    ext i
    cases i using Fin.cases <;> simp
  have hJ (n : ℕ) (x h : E) (hx : x ∈ U) :
      hasVariation (fun y => A n y h) x h (A (n+1) x h) := by
    have hj := hd n x hx (fun _ => h) h
    rw [hcons] at hj
    exact hj
  refine ⟨A 1, A 2, hA 1, hA 2, fun L => ⟨?_, ?_⟩⟩
  · intro x h t ht
    apply (line_derivative L t (hJ 0 _ h ht)).congr_of_eventuallyEq
    have he : ∀ᶠ a : ℝ in 𝓝 t, x + a • h ∈ U :=
      (show Continuous (fun a : ℝ => x + a • h) by fun_prop).continuousAt.eventually
        (hU.mem_nhds ht)
    filter_upwards [he] with a ha
    exact congrArg L (hzero _ ha (fun _ => h)).symm
  · intro x h t ht
    exact line_derivative L t (hJ 1 _ h ht)

private theorem local_bound (he : tameSpace.{u,w} e) (hf : tameSpace.{v,z} f)
    {p : E} (hU : IsOpen U) (hp : p ∈ U) (k : ℕ)
    {D H : E → E → F} (hD : ContinuousAt (Function.uncurry D) (p, 0))
    (hH : ContinuousAt (Function.uncurry H) (p, 0)) :
    ∃ m : ℕ, ∃ δ > (0:ℝ), ∃ K > (0:ℝ), ∀ x, e m (x-p) ≤ δ → x ∈ U ∧
      ∀ h, e m h ≤ δ → f k (D x h) ≤ K ∧ f k (H x h) ≤ K := by
  let K := f k (D p 0) + f k (H p 0) + 1
  let W := {z : E × E | f k (D z.1 z.2) + f k (H z.1 z.2) < K}
  have hfk := hf.2.2.2.2.1.continuous_seminorm k
  have hW : W ∈ 𝓝 (p, (0 : E)) := by
    have hc := (hfk.continuousAt.comp hD).add (hfk.continuousAt.comp hH)
    exact hc (gt_mem_nhds (show f k (D p 0) + f k (H p 0) < K by unfold K; linarith))
  obtain ⟨S, hS, T, hT, hST⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨m, a, ha, hs⟩ := he.ball (inter_mem (hU.mem_nhds hp) hS)
  obtain ⟨n, b, hb, ht⟩ := he.ball hT
  have hmono := he.2.2.2.2.2.1
  have hK : 0 < K := by
    unfold K
    linarith [apply_nonneg (f k) (D p 0), apply_nonneg (f k) (H p 0)]
  refine ⟨max m n, min a b, lt_min ha hb, K, hK, fun x hx => ?_⟩
  obtain ⟨hxu, hxs⟩ := hs x ((hmono _ (le_max_left m n)).trans (hx.trans (min_le_left _ _)))
  refine ⟨hxu, fun h hh => ?_⟩
  have hht : h ∈ T := ht h (by
    rw [sub_zero]
    exact (hmono _ (le_max_right m n)).trans (hh.trans (min_le_right _ _)))
  have hsum : f k (D x h) + f k (H x h) < K := hST (show (x,h) ∈ S ×ˢ T from ⟨hxs, hht⟩)
  constructor <;> linarith [apply_nonneg (f k) (D x h), apply_nonneg (f k) (H x h)]

end Taylor

/-- Hamilton's local Taylor estimate in any prescribed output grade. -/
theorem taylorControl (he : tameSpace.{u,w} e) (hf : tameSpace.{v,z} f)
    (p : E) (hU : IsOpen U) (hp : p ∈ U)
    (hΦ : smoothTameOn (fun n x => e n x) (fun n y => f n y) U Φ) :
    ∀ k : ℕ, ∃ m : ℕ, ∃ r > (0:ℝ), ∃ C > (0:ℝ), TaylorControl e f Φ p k m r C := by
  letI : IsUniformAddGroup E := he.2.1
  letI : ContinuousSMul ℝ E := he.2.2.2.1
  letI : IsUniformAddGroup F := hf.2.1
  obtain ⟨D, H, hD, hH, hlines⟩ := Taylor.derivatives hU hp hΦ
  intro k
  obtain ⟨m, δ, hδ, K, hK, hb⟩ := Taylor.local_bound he hf hU hp k hD hH
  refine ⟨m, δ/2, half_pos hδ, max (K/δ) (K/δ^2), lt_max_of_lt_left (div_pos hK hδ), ?_⟩
  intro x h v z hx hh hz
  obtain ⟨L, heq, hL⟩ := Taylor.support (f k) (hf.2.2.2.2.1.continuous_seminorm k)
    (Φ (x+h) - Φ x - z)
  have d := hlines L
  have h₁ (y : E) (hy : e m (y-p) ≤ δ) (u : E) :
      |L (D y u)| ≤ K / δ * e m u := by
    have hhom (a : E) (c : ℝ) : L (D y (c • a)) = c^1 * L (D y a) := by
      rw [pow_one]
      exact d.first_smul (hb y hy).1 a c
    simpa only [pow_one] using Taylor.bound_homogeneous (e m) 1 (fun a => L (D y a))
      hδ hhom (fun a ha => (hL _).trans ((hb y hy).2 a ha).1) u
  have h₂ (y : E) (hy : e m (y-p) ≤ δ) (u : E) :
      |L (H y u)| ≤ K / δ^2 * (e m u)^2 :=
    Taylor.bound_homogeneous (e m) 2 (fun a => L (H y a)) hδ
      (d.second_smul hU (hb y hy).1) (fun a ha => (hL _).trans ((hb y hy).2 a ha).2) u
  rw [← heq, map_sub, map_sub]
  exact (le_abs_self _).trans (d.estimate (fun y hy => (hb y hy).1) h₁ h₂
    (hx.trans_lt (half_lt_self hδ)) (hh.trans (half_lt_self hδ).le) v (Taylor.line_zero L hz))

end Manuscript.Hamilton
