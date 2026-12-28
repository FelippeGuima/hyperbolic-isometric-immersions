import Manuscript.Seeley.Cylinder
import Manuscript.Seeley.HalfSpace

/-! Split the cylinder between the two boundary collars. The cutoff is flat
before the opposite boundary. Its multiplication preserves every Cᵏ estimate. -/
noncomputable section
open Set Filter Real
open scoped Topology ContDiff
namespace Manuscript.Seeley

def mask (d : ℝ) (p : Point) := smoothTransition (3/2 - 2*p.1/d)
def trim (d : ℝ) (f : Field) (p : Point) := mask d p * f p

variable {d : ℝ} {f g : Field}

theorem mask_smooth (d : ℝ) : Smooth 0 d (mask d) :=
  ⟨(smoothTransition.contDiff.comp (show ContDiff ℝ ∞
    (fun p : Point => 3/2 - 2*p.1/d) by fun_prop)).contDiffOn, fun _ _ => rfl⟩

theorem mask_add (hd : 0 < d) (p : Point) : mask d p + mask d (d-p.1,p.2) = 1 := by
  have he : 3/2 - 2*(d-p.1)/d = 1 - (3/2 - 2*p.1/d) := by field_simp; ring
  dsimp only [mask]
  rw [he]
  generalize (3/2-2*p.1/d) = u
  unfold Real.smoothTransition
  rw [sub_sub_cancel, add_comm (expNegInvGlue (1 - u)), ← add_div,
    div_self (Real.smoothTransition.pos_denom u).ne']

theorem trim_zero (hd : 0 < d) (f : Field) (p : Point) (hp : 3*d/4 ≤ p.1) :
    trim d f p = 0 := by
  have he : 3/2 - 2*p.1/d ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ hd).mpr (by linarith))
  simp [trim,mask,smoothTransition.zero_of_nonpos he]

theorem trim_germ (hd : 0 < d) (f : Field) (p : Point) (hp : d ≤ p.1) :
    trim d f =ᶠ[𝓝 p] (fun _ => 0) := by
  have hl : 3*d/4 < p.1 := by linarith
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hl)] with q hq
  exact trim_zero hd f q (le_of_lt hq)

theorem half_germ (p : Point) (hp : p.1 < d) : Half =ᶠ[𝓝 p] band 0 d := by
  filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hp)] with q hq
  exact propext (show 0 ≤ q.1 ↔ q ∈ band 0 d by rw [mem_band]; simp [hq.le])

theorem trim_smooth (hd : 0 < d) (hf : Smooth 0 d f) : ContDiffOn ℝ ∞ (trim d f) Half := by
  intro p hp
  rcases lt_or_ge p.1 d with h|h
  · rw [contDiffWithinAt_congr_set (half_germ p h)]
    exact ((mask_smooth d).1.mul hf.1) p (mem_band.mpr ⟨hp,h.le⟩)
  · exact (contDiffAt_const.congr_of_eventuallyEq (trim_germ hd f p h)).contDiffWithinAt

theorem trim_angular (hd : 0 < d) (hf : Smooth 0 d f) : Angular Half (trim d f) := by
  intro p hp
  rcases lt_or_ge p.1 d with h|h
  · unfold trim
    rw [hf.2 p (mem_band.mpr ⟨hp,h.le⟩)]
    rfl
  · rw [trim_zero hd _ p (by linarith),trim_zero hd _ _ (by dsimp; linarith)]

theorem trim_congr (hd : 0 < d) (h : EqOn f g (band 0 d)) :
    EqOn (trim d f) (trim d g) Half := by
  intro p hp
  rcases lt_or_ge p.1 d with hx|hx
  · unfold trim
    rw [h (mem_band.mpr ⟨hp,hx.le⟩)]
  · rw [trim_zero hd _ p (by linarith),trim_zero hd _ p (by linarith)]

theorem trim_bound (hd : 0 < d) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ f, Smooth 0 d f → ∀ M ≥ (0:ℝ),
      Bounds (band 0 d) k f M → Bounds Half k (trim d f) (C*M) := by
  obtain ⟨B,hB,h⟩ := Smooth.bounded hd (mask_smooth d) k
  let A (j : ℕ) := ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)*B
  have ha (j : ℕ) : 0 ≤ A j := Finset.sum_nonneg (fun _ _ => by positivity)
  let C := ∑ j ∈ Finset.range (k+1), A j
  have hc : 0 ≤ C := Finset.sum_nonneg (fun _ _ => ha _)
  refine ⟨C+1,by positivity,?_⟩
  intro f hf M hm hb j hj p hp
  rcases lt_or_ge p.1 d with hx|hx
  · rw [iteratedFDerivWithin_congr_set (half_germ p hx)]
    have hmem : p ∈ band 0 d := mem_band.mpr ⟨hp,hx.le⟩
    have hs : A j ≤ C := Finset.single_le_sum (f := A) (fun i _ => ha i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    refine (norm_iteratedFDerivWithin_mul_le (mask_smooth d).1 hf.1 (band_unique hd)
      hmem (n := j) (by exact WithTop.coe_le_coe.mpr le_top)).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (show A j ≤ C+1 by linarith) hm)
    unfold A
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact mul_le_mul (mul_le_mul_of_nonneg_left (h i (by omega) p hmem) (by positivity))
      (hb (j-i) (by omega) p hmem) (norm_nonneg _) (by positivity)
  · have he := trim_germ hd f p hx
    rw [(he.filter_mono (nhdsWithin_le_nhds (s := Half))).iteratedFDerivWithin_eq
      he.self_of_nhds j,iteratedFDerivWithin_zero_fun]
    simp only [Pi.zero_apply,norm_zero]
    positivity

theorem trim_bounded (hd : 0 < d) (hf : Smooth 0 d f) : BoundedJets (trim d f) := by
  intro j
  obtain ⟨M,hm,h⟩ := Smooth.bounded hd hf j
  obtain ⟨C,hc,hb⟩ := trim_bound hd j
  exact ⟨C*M,by positivity,hb f hf M hm h j le_rfl⟩

end Manuscript.Seeley
