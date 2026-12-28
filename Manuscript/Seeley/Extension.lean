import Manuscript.Seeley.Collars

/-! Theorem 8.2, on a closed cylinder with arbitrary radial endpoints. -/
noncomputable section
open Set
namespace Manuscript.Seeley

variable {l r : ℝ} {k : ℕ} {M : ℝ} {f : Field}

theorem to_zero (hf : Smooth l r f) : Smooth 0 (r-l) (move l f) :=
  Smooth.move (by simpa using hf)

theorem to_zero_bound (hf : Bounds (band l r) k f M) : Bounds (band 0 (r-l)) k (move l f) M :=
  Bounds.move (by simpa using hf)

theorem to_zero_mem {p : Point} (hp : p ∈ band l r) : (p.1 + -l,p.2) ∈ band 0 (r-l) := by
  obtain ⟨h,h'⟩ := mem_band.mp hp
  exact mem_band.mpr ⟨by dsimp; linarith,by dsimp; linarith⟩

theorem from_zero_mem {p : Point} (hp : p ∈ band 0 (r-l)) : (p.1 + l,p.2) ∈ band l r := by
  obtain ⟨h,h'⟩ := mem_band.mp hp
  exact mem_band.mpr ⟨by dsimp; linarith,by dsimp; linarith⟩

def extend (h : l < r) (f : Field) : Field := move (-l) (patch (sub_pos.mpr h) (move l f))

theorem extend_spec (h : l < r) : Extends l r (extend h) := by
  obtain ⟨hs,hc,hl,hb⟩ := patch_extends (sub_pos.mpr h)
  refine ⟨fun f hf => ⟨?_,move_double (-l) (hs _ (to_zero hf)).2⟩,?_,?_,?_⟩
  · intro p hp
    unfold extend
    rw [move_eq,(hs _ (to_zero hf)).1 (to_zero_mem hp),move_eq]
    simp
  · intro f g hf hg he
    have hfg : EqOn (move l f) (move l g) (band 0 (r-l)) := by
      intro p hp
      rw [move_eq,move_eq]
      exact he (from_zero_mem hp)
    unfold extend
    rw [hc _ _ (to_zero hf) (to_zero hg) hfg]
  · intro f g hf hg t
    unfold extend
    rw [show move l (t • f + g) = t • move l f + move l g from rfl,
      hl _ _ (to_zero hf) (to_zero hg) t]
    rfl
  · intro k
    obtain ⟨C,hC,hb'⟩ := hb k
    exact ⟨C,hC,fun f hf M hM hm => (hb' _ (to_zero hf) M hM (to_zero_bound hm)).move_univ _⟩

theorem extension : Theorem82 := fun _ _ h => ⟨extend h,extend_spec h⟩

end Manuscript.Seeley
