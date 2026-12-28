import Manuscript.Hamilton.Data

/-! # Neighborhoods for a monotone grading -/

noncomputable section
open Set Filter Topology
namespace Manuscript.Hamilton

universe u w
variable {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E] {e : ℕ → Seminorm ℝ E}

theorem tameSpace.ball (he : tameSpace.{u,w} e) {p : E} {V : Set E} (hV : V ∈ 𝓝 p) :
    ∃ m : ℕ, ∃ r > (0:ℝ), ∀ x, e m (x-p) ≤ r → x ∈ V := by
  obtain ⟨s,r,hr,h⟩ := (he.2.2.2.2.1.mem_nhds_iff p V).mp hV
  refine ⟨s.sup id, r/2, half_pos hr, ?_⟩
  intro x hx
  apply h
  rw [Seminorm.mem_ball]
  apply Seminorm.finset_sup_apply_lt hr
  intro n hn
  have hle : n ≤ s.sup id := Finset.le_sup (f := id) hn
  exact lt_of_le_of_lt ((he.2.2.2.2.2.1 (x-p) hle).trans hx) (half_lt_self hr)

theorem tameSpace.ball_mem_nhds (he : tameSpace.{u,w} e) (p : E) (m : ℕ)
    {r : ℝ} (hr : 0 < r) : {x : E | e m (x-p) ≤ r} ∈ 𝓝 p := by
  have h : Tendsto (fun x : E => x) (𝓝 p) (𝓝 p) := tendsto_id
  exact (((he.2.2.2.2.1.tendsto_nhds _ _).mp h) m r hr).mono (fun _ hlt => hlt.le)

end Manuscript.Hamilton
