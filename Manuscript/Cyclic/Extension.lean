import HyperbolicSpace.Definitions
import Manuscript.Cyclic.Motion

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Glue one cyclic strip directly, retaining the full rotation in the
domain and the full signed rotation and translation in the range. -/
noncomputable section
open scoped ContDiff Topology
open HyperbolicSpace Filter
namespace Manuscript.Cyclic
variable {r : ℕ} {L : ℝ} {G F : Point r → Target r}
  {Q : Target r ≃ₗᵢ[ℝ] Target r} {v : Target r}

theorem glue_equivariant (hL : 0 < L) (G : Point r → Target r)
    (P₀ : Equiv.Perm (Target r)) (k : ℤ) (p : Point r) :
    glue L G P₀ ((D r L ^ k) p) = (P₀ ^ k) (glue L G P₀ p) := by
  have hfloor : ⌊((D r L ^ k) p).1 / L⌋ = ⌊p.1 / L⌋ + k := by
    rw [height,add_div,mul_div_cancel_right₀ _ hL.ne',Int.floor_add_intCast]
  simp only [glue,hfloor,← Equiv.Perm.mul_apply,← zpow_add]
  rw [show -(⌊p.1/L⌋ + k) + k = -⌊p.1/L⌋ by abel,add_comm]

theorem glue_strip (hL : 0 < L) (G : Point r → Target r) (P₀ : Equiv.Perm (Target r))
    (p : Point r) (hp : p.1 ∈ Set.Ico 0 L) : glue L G P₀ p = G p := by
  have hfloor : ⌊p.1 / L⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg hp.1 hL.le,(div_lt_one hL).mpr hp.2⟩
  simp [glue,hfloor]

theorem glue_germ (hL : 0 < L) (P₀ : Equiv.Perm (Target r))
    (hm : ∀ p : Point r, p.1 = 0 → ∀ᶠ q in 𝓝 p, G (D r L q) = P₀ (G q))
    (p : Point r) (hp : p.1 ∈ Set.Ico 0 L) : glue L G P₀ =ᶠ[𝓝 p] G := by
  rcases hp.1.eq_or_lt with he | ht
  · have hnear : ∀ᶠ q : Point r in 𝓝 p, q.1 ∈ Set.Ioo (-L) L :=
      continuous_fst.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (he ▸ neg_neg_of_pos hL) hp.2)
    filter_upwards [hnear,hm p he.symm] with q hq hmatch
    rcases le_or_gt 0 q.1 with h | h
    · exact glue_strip hL G P₀ q ⟨h,hq.2⟩
    have htop : (D r L q).1 ∈ Set.Ico 0 L := by
      rw [D_fst]
      exact ⟨by linarith [hq.1],by linarith⟩
    have hshift := glue_equivariant hL G P₀ 1 q
    rw [zpow_one,zpow_one,glue_strip hL G P₀ _ htop,hmatch] at hshift
    exact (P₀.injective hshift).symm
  · have hnear : ∀ᶠ q : Point r in 𝓝 p, q.1 ∈ Set.Ioo 0 L :=
      continuous_fst.continuousAt.preimage_mem_nhds (Ioo_mem_nhds ht hp.2)
    filter_upwards [hnear] with q hq
    exact glue_strip hL G P₀ q ⟨hq.1.le,hq.2⟩

theorem smooth_glue (hL : 0 < L)
    (hs : ∀ p, p.1 ∈ Set.Icc 0 L → ContDiffAt ℝ ∞ G p)
    (hm : ∀ p : Point r, p.1 = 0 → ∀ᶠ q in 𝓝 p, G (D r L q) = P Q v (G q)) :
    ContDiff ℝ ∞ (glue L G (P Q v)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  obtain ⟨k,hk⟩ := to_strip hL p
  have hd := power_smooth (D_smooth r L) (D_inv_smooth r L) k
  have hr := power_smooth (P_smooth Q v) (P_inv_smooth Q v) (-k)
  have hc := (hs _ ⟨hk.1,hk.2.le⟩).comp p hd.contDiffAt
  apply (hr.contDiffAt.comp p hc).congr_of_eventuallyEq
  filter_upwards [hd.continuous.continuousAt.eventually (glue_germ hL _ hm _ hk)] with q hq
  simp only [Function.comp_apply,← hq,glue_equivariant hL,zpow_neg,Equiv.Perm.inv_apply_self]

end Manuscript.Cyclic
