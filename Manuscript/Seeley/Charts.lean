import Manuscript.Seeley.Cylinder

/-! Radial translations and reversal preserve the norms of all differentials. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff Pointwise
namespace Manuscript.Seeley

def move (t : ℝ) (f : Field) (p : Point) := f (p + (t,0))
def rev (d : ℝ) (f : Field) (p : Point) := f (d-p.1,p.2)

def mirror : Point ≃ₗᵢ[ℝ] Point where
  toFun p := (-p.1,p.2)
  invFun p := (-p.1,p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by ext <;> simp [add_comm]
  map_smul' t p := by ext <;> simp
  norm_map' p := by simp [Prod.norm_def]

variable {l r t d : ℝ} {f : Field} {k : ℕ} {M : ℝ}

theorem move_eq (t : ℝ) (f : Field) (p : Point) :
    move t f p = f (p.1+t,p.2) := by
  change f (p.1+t,p.2+0) = _
  rw [add_zero]

theorem Smooth.move (hf : Smooth (l+t) (r+t) f) : Smooth l r (Seeley.move t f) := by
  have hs : MapsTo (fun p : Point => p + (t,0)) (band l r) (band (l+t) (r+t)) := by
    intro p hp
    rw [mem_band] at *
    exact ⟨add_le_add_right hp.1 _,add_le_add_right hp.2 _⟩
  refine ⟨hf.1.comp (contDiff_id.add contDiff_const).contDiffOn hs,?_⟩
  intro p hp
  rw [move_eq,move_eq]
  exact hf.2 (p.1+t,p.2) (mem_band.mpr ((mem_band.mp (hs hp))))

theorem Bounds.move (hf : Bounds (band (l+t) (r+t)) k f M) :
    Bounds (band l r) k (Seeley.move t f) M := by
  intro i hi p hp
  unfold Seeley.move
  rw [iteratedFDerivWithin_comp_add_right,band_shift]
  have hh := mem_band.mp hp
  exact hf i hi _ (mem_band.mpr ⟨add_le_add_right hh.1 _,add_le_add_right hh.2 _⟩)

theorem move_double (t : ℝ) (hf : Double 0 (r-l) f) : Double l r (move t f) := by
  refine ⟨hf.1.comp (contDiff_id.add contDiff_const),?_,?_⟩
  · intro p _
    rw [move_eq,move_eq]
    exact hf.2.1 (p.1+t,p.2) trivial
  · intro p
    rw [move_eq,move_eq]
    simpa only [sub_zero,add_right_comm p.1 (2*(r-l)) t] using hf.2.2 (p.1+t,p.2)

theorem Bounds.move_univ (hf : Bounds univ k f M) (t : ℝ) :
    Bounds univ k (Seeley.move t f) M := by
  intro i hi p _
  have hm := hf i hi (p+(t,0)) trivial
  unfold Seeley.move
  simpa only [Seeley.move,iteratedFDerivWithin_univ,iteratedFDeriv_comp_add_right] using hm

theorem rev_maps {p : Point} (hp : p ∈ band 0 d) : (d-p.1,p.2) ∈ band 0 d := by
  obtain ⟨h,h'⟩ := mem_band.mp hp
  exact mem_band.mpr ⟨sub_nonneg.mpr h',sub_le_self _ h⟩

theorem Smooth.rev (hf : Smooth 0 d f) : Smooth 0 d (Seeley.rev d f) :=
  ⟨hf.1.comp (show ContDiffOn ℝ ∞ (fun p : Point => (d-p.1,p.2)) _ by fun_prop)
    (fun _ h => rev_maps h),fun p hp => hf.2 _ (rev_maps hp)⟩

theorem rev_comp (d : ℝ) (f : Field) : rev d f = move d f ∘ mirror := by
  funext p
  simp only [Function.comp_apply,move_eq,rev]
  change _ = f (-p.1+d,p.2)
  rw [sub_eq_neg_add]

theorem Bounds.rev (hd : 0 < d) (hf : Bounds (band 0 d) k f M) :
    Bounds (band 0 d) k (Seeley.rev d f) M := by
  have he : band 0 d = mirror ⁻¹' band (-d) 0 := by
    ext p
    rw [mem_preimage,mem_band,mem_band]
    change (0 ≤ p.1 ∧ p.1 ≤ d) ↔ -d ≤ -p.1 ∧ -p.1 ≤ 0
    simp [and_comm]
  have hm : Bounds (band (-d) 0) k (Seeley.move d f) M := Bounds.move (by simpa using hf)
  intro i hi p hp
  rw [he] at hp
  rw [rev_comp, he,mirror.norm_iteratedFDerivWithin_comp_right _
    (band_unique (neg_lt_zero.mpr hd)) (show mirror p ∈ band (-d) 0 from hp)]
  exact hm i hi _ (show mirror p ∈ band (-d) 0 from hp)

theorem Double.rev (hf : Double 0 d f) : Double 0 d (Seeley.rev d f) := by
  refine ⟨hf.1.comp (show ContDiff ℝ ∞ (fun p : Point => (d-p.1,p.2)) by fun_prop),
    fun p _ => hf.2.1 (d-p.1,p.2) trivial,?_⟩
  intro p
  have h := hf.2.2 (d-(p.1+2*(d-0)),p.2)
  dsimp only at h
  rw [show d - (p.1 + 2*(d-0)) + 2*(d-0) = d - p.1 by ring] at h
  exact h.symm

theorem Bounds.rev_univ (hf : Bounds univ k f M) (d : ℝ) :
    Bounds univ k (Seeley.rev d f) M := by
  intro i hi p _
  rw [rev_comp,iteratedFDerivWithin_univ,mirror.norm_iteratedFDeriv_comp_right]
  simpa only [iteratedFDerivWithin_univ] using hf.move_univ d i hi (mirror p) trivial

end Manuscript.Seeley
