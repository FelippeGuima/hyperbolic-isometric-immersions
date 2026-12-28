import Manuscript.Hamilton.Data

/-! A quadratic identity along one line determines its directional derivative.
Testing the identity by any injective linear map is enough, since the remainder
coefficient can always be recovered by setting the line parameter equal to 1. -/

noncomputable section
open Filter Topology
namespace Manuscript.Hamilton

universe u v w a
variable {E : Type u} [AddCommGroup E] [Module ℝ E]
  {F : Type v} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  {Y : Type w} [AddCommGroup Y] [Module ℝ Y]
  {q : ℕ → Seminorm ℝ F} {Φ : E → F} {x h : E} {w : F}

theorem hasVariation_quadratic (hf : tameSpace.{v,a} q)
    (hy : ∃ r : F, ∀ t : ℝ, Φ (x + t • h) = Φ x + t • w + t^2 • r) :
    hasVariation Φ x h w := by
  letI := hf.2.1
  letI := hf.2.2.2.1
  obtain ⟨r,hr⟩ := hy
  have hc : Tendsto (fun t : ℝ => w + t • r) (𝓝[≠] 0) (𝓝 w) := by
    simpa using (show Continuous (fun t : ℝ => w + t • r) by fun_prop).continuousWithinAt
      (x := (0:ℝ)) (s := {0}ᶜ) |>.tendsto
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ht
  rw [hr, add_assoc, add_sub_cancel_left, sq, mul_smul, ← smul_add, inv_smul_smul₀ hn]

theorem hasVariation_quadratic_of_injective (hf : tameSpace.{v,a} q)
    (L : F →ₗ[ℝ] Y) (hi : Function.Injective L)
    (hy : ∃ r : Y, ∀ t : ℝ, L (Φ (x + t • h)) = L (Φ x) + t • L w + t^2 • r) :
    hasVariation Φ x h w := by
  obtain ⟨r,hr⟩ := hy
  let R := Φ (x + h) - (Φ x + w)
  have he : L R = r := by
    have h₁ := hr 1
    simp only [one_pow,one_smul] at h₁
    rw [show R = _ by rfl, map_sub, map_add, h₁, add_sub_cancel_left]
  apply hasVariation_quadratic hf
  refine ⟨R,fun t => hi ?_⟩
  rw [hr t, map_add, map_add, map_smul, map_smul, he]

end Manuscript.Hamilton
