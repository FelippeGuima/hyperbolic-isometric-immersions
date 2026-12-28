import Manuscript.Relative.Statement

/-! Extension by zero for flat fields, used at the two seams of §10. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open Set Filter Topology
open scoped ContDiff Classical

namespace Manuscript.Relative

theorem strip_uniqueDiff {a b : ℝ} (hab : a < b) : UniqueDiffOn ℝ (strip a b) :=
  fun p hp => (((uniqueDiffOn_Icc hab).prod (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ))) p
    ⟨hp, mem_univ _⟩).mono (fun _ hq => hq.1)

/-- Smooth gluing when a single series represents the jets on each of two closed pieces. -/
theorem taylor_of_closed_cover {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {s t : Set E} (hs : IsClosed s) (ht : IsClosed t)
    (hc : s ∪ t = univ) {g : E → Y} {G : E → FormalMultilinearSeries ℝ E Y}
    (h₁ : HasFTaylorSeriesUpToOn ∞ g G s) (h₂ : HasFTaylorSeriesUpToOn ∞ g G t) :
    HasFTaylorSeriesUpTo ∞ g G := by
  have hd (j : ℕ) (p : E) : HasFDerivAt (fun q => G q j) (G p (j+1)).curryLeft p := by
    have hj : (j : WithTop ℕ∞) < ∞ := WithTop.coe_lt_coe.mpr (ENat.coe_lt_top j)
    rw [← hasFDerivWithinAt_univ, ← hc]
    apply HasFDerivWithinAt.union
    · by_cases hp : p ∈ s
      · exact h₁.fderivWithin j hj p hp
      · exact .of_notMem_closure (by rwa [hs.closure_eq])
    · by_cases hp : p ∈ t
      · exact h₂.fderivWithin j hj p hp
      · exact .of_notMem_closure (by rwa [ht.closure_eq])
  refine ⟨?_,fun j _ p => hd j p, fun j _ => continuous_iff_continuousAt.mpr
    (fun p => (hd j p).continuousAt)⟩
  intro p
  have hp : p ∈ s ∪ t := hc.symm ▸ mem_univ p
  exact hp.elim (h₁.zero_eq p) (h₂.zero_eq p)

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {a b : ℝ} {f : Plane → Y} {p : Plane}

def zeroExtend (a b : ℝ) (f : Plane → Y) (p : Plane) : Y :=
  if p ∈ strip a b then f p else 0

omit [NormedSpace ℝ Y] in
theorem zeroExtend_eq (f : Plane → Y) (hp : p ∈ strip a b) :
    zeroExtend a b f p = f p := if_pos hp

omit [NormedSpace ℝ Y] in
theorem zeroExtend_eq_zero (f : Plane → Y) (hp : p ∉ strip a b) :
    zeroExtend a b f p = 0 := if_neg hp

def zeroExtendJets (a b : ℝ) (f : Plane → Y) (p : Plane) : FormalMultilinearSeries ℝ Plane Y :=
  if p ∈ strip a b then ftaylorSeriesWithin ℝ f (strip a b) p else 0

theorem zeroExtendJets_zero (hz : flat a b f) (hp : p.1 ≤ a ∨ b ≤ p.1) :
    zeroExtendJets a b f p = 0 := by
  unfold zeroExtendJets
  split_ifs with h
  · exact funext fun n => hz p.1
      (hp.imp (fun h₁ => h₁.antisymm h.1) (fun h₁ => h.2.antisymm h₁)) p.2 n
  · rfl

theorem zeroExtend_taylor (hab : a < b) (hf : ContDiffOn ℝ ∞ f (strip a b))
    (hz : flat a b f) : HasFTaylorSeriesUpTo ∞ (zeroExtend a b f) (zeroExtendJets a b f) := by
  have h₁ : HasFTaylorSeriesUpToOn ∞ (zeroExtend a b f) (zeroExtendJets a b f) (strip a b) :=
    ((hf.ftaylorSeriesWithin (strip_uniqueDiff hab)).congr
      (fun _ hp => zeroExtend_eq f hp)).congr_series
        (fun _ _ _ hp => by simp [zeroExtendJets, hp])
  let t : Set Plane := {p | p.1 ≤ a ∨ b ≤ p.1}
  have ht : IsClosed t := (isClosed_le continuous_fst continuous_const).union
    (isClosed_le continuous_const continuous_fst)
  have hc : strip a b ∪ t = univ := by
    apply eq_univ_of_forall
    intro p
    by_cases h : p.1 ≤ a ∨ b ≤ p.1
    · exact Or.inr h
    · push Not at h
      exact Or.inl ⟨h.1.le,h.2.le⟩
  refine taylor_of_closed_cover (isClosed_Icc.preimage continuous_fst) ht hc h₁ ?_
  have h0 : HasFTaylorSeriesUpToOn ∞ (0 : Plane → Y) (0 : Plane →
      FormalMultilinearSeries ℝ Plane Y) t := by
    refine ⟨fun _ _ => rfl,fun n _ p _ => ?_, fun _ _ => continuousOn_const⟩
    exact (hasFDerivAt_const (0 : ContinuousMultilinearMap ℝ (fun _ : Fin n => Plane) Y)
      p (𝕜 := ℝ)).hasFDerivWithinAt
  refine (h0.congr ?_).congr_series (fun n _ _ hp => congrFun (zeroExtendJets_zero hz hp).symm n)
  intro p hp
  by_cases h : p ∈ strip a b
  · have h' := (h₁.zero_eq p h).symm
    rw [zeroExtendJets_zero hz hp] at h'
    exact h'
  · exact zeroExtend_eq_zero f h

theorem zeroExtend_smooth (hab : a < b) (hf : ContDiffOn ℝ ∞ f (strip a b))
    (hz : flat a b f) : ContDiff ℝ ∞ (zeroExtend a b f) :=
  (zeroExtend_taylor hab hf hz).contDiff

theorem zeroExtend_jet (hab : a < b) (hf : ContDiffOn ℝ ∞ f (strip a b))
    (hz : flat a b f) (n : ℕ) (hp : p ∈ strip a b) :
    iteratedFDeriv ℝ n (zeroExtend a b f) p = iteratedFDerivWithin ℝ n f (strip a b) p := by
  rw [← (zeroExtend_taylor hab hf hz).eq_iteratedFDeriv (m := n)
    (WithTop.coe_le_coe.mpr le_top) p, zeroExtendJets, if_pos hp]
  rfl

theorem zeroExtend_jet_zero (hab : a < b) (hf : ContDiffOn ℝ ∞ f (strip a b))
    (hz : flat a b f) (n : ℕ) (hp : p.1 ≤ a ∨ b ≤ p.1) :
    iteratedFDeriv ℝ n (zeroExtend a b f) p = 0 := by
  rw [← (zeroExtend_taylor hab hf hz).eq_iteratedFDeriv (m := n)
    (WithTop.coe_le_coe.mpr le_top) p, zeroExtendJets_zero hz hp]
  rfl

end Manuscript.Relative
