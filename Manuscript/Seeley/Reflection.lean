import Manuscript.Seeley.ReflectedJets

/-! # Smooth half-space extension with estimates at the same derivative order

The reflected jets are continuous on the closed lower half-plane. Differentiate
the series in its interior and take limits up to the boundary. The moment
identities identify these jets with those on the upper half-plane. -/

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace Manuscript.Seeley

variable {f : ℝ × ℝ → ℝ}

private def lowerOpen : Set (ℝ × ℝ) := {p | p.1 < 0}

private theorem lowerOpen_open : IsOpen lowerOpen :=
  isOpen_lt continuous_fst continuous_const

private theorem lowerOpen_subset : lowerOpen ⊆ Lower :=
  fun p h => (show p.1 < 0 from h).le

private theorem lowerOpen_convex : Convex ℝ lowerOpen :=
  convex_halfSpace_lt (ContinuousLinearMap.fst ℝ ℝ ℝ).isLinear 0

private theorem lowerOpen_closure : closure lowerOpen = Lower := by
  have he : lowerOpen = Iio (0:ℝ) ×ˢ (univ : Set ℝ) := by ext; simp [lowerOpen]
  rw [he, closure_prod_eq, closure_univ, closure_Iio]
  ext
  simp [Lower]

private theorem reflectedJets_hasFDerivAt (hf : ContDiffOn ℝ ∞ f Half) (hb : BoundedJets f)
    (j : ℕ) {p : ℝ × ℝ} (hp : p ∈ lowerOpen) :
    HasFDerivAt (fun q => reflectedJets f q j) (reflectedJets f p (j+1)).curryLeft p := by
  obtain ⟨M,_,hm⟩ := hb (j+1)
  let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => ℝ × ℝ) ℝ
  change HasFDerivAt _ (e.toContinuousLinearEquiv
    (∑' n, iteratedFDerivWithin ℝ (j+1) (term f n) Lower p)) p
  rw [e.toContinuousLinearEquiv.map_tsum]
  refine hasFDerivAt_tsum_of_isPreconnected
    (f := fun n => iteratedFDerivWithin ℝ j (term f n) Lower)
    (f' := fun n q => (iteratedFDerivWithin ℝ (j+1) (term f n) Lower q).curryLeft)
    ((summable_abs (j+1)).mul_right M) lowerOpen_open lowerOpen_convex.isPreconnected
    ?_ ?_ hp (term_jet_summable hf hb j (lowerOpen_subset hp)) hp
  · intro n q hq
    have h := ((term_contDiffOn hf n).ftaylorSeriesWithin uniqueDiffOn_lower).fderivWithin
      j (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top j)) q (lowerOpen_subset hq)
    exact h.hasFDerivAt (mem_of_superset (lowerOpen_open.mem_nhds hq) lowerOpen_subset)
  · intro n q hq
    rw [ContinuousMultilinearMap.curryLeft_norm]
    exact term_jet_bound hf (j+1) hm n q (lowerOpen_subset hq)

theorem reflectedJets_hasFDerivWithinAt (hf : ContDiffOn ℝ ∞ f Half) (hb : BoundedJets f)
    (j : ℕ) {p : ℝ × ℝ} (hp : p ∈ Lower) :
    HasFDerivWithinAt (fun q => reflectedJets f q j)
      (reflectedJets f p (j+1)).curryLeft Lower p := by
  rw [← lowerOpen_closure]
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun q hq => (reflectedJets_hasFDerivAt hf hb j hq).differentiableAt.differentiableWithinAt)
    lowerOpen_convex lowerOpen_open ?_ ?_
  · intro q hq
    rw [lowerOpen_closure] at hq
    exact (reflectedJets_continuousOn hf hb j q hq).mono lowerOpen_subset
  · let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => ℝ × ℝ) ℝ
    have h := e.continuous.comp_continuousOn (reflectedJets_continuousOn hf hb (j+1))
    refine ((h p hp).mono lowerOpen_subset).tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (reflectedJets_hasFDerivAt hf hb j hq).fderiv.symm

theorem reflectedJets_taylor (hf : ContDiffOn ℝ ∞ f Half) (hb : BoundedJets f) :
    HasFTaylorSeriesUpToOn ∞ (reflectExtend f) (reflectedJets f) Lower := by
  refine ⟨?_,fun j _ _ hp => reflectedJets_hasFDerivWithinAt hf hb j hp,
    fun j _ => reflectedJets_continuousOn hf hb j⟩
  intro p hp
  rw [reflectExtend_eq_series f hp]
  let e := continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) ℝ
  change e.toContinuousLinearEquiv (∑' n, iteratedFDerivWithin ℝ 0 (term f n) Lower p) = _
  rw [e.toContinuousLinearEquiv.map_tsum]
  exact tsum_congr fun n => ((term_contDiffOn hf n).ftaylorSeriesWithin
    uniqueDiffOn_lower).zero_eq p hp

def extensionJets (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ :=
  if 0 ≤ p.1 then ftaylorSeriesWithin ℝ f Half p else reflectedJets f p

theorem extensionJets_half (f : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ Half) :
    extensionJets f p = ftaylorSeriesWithin ℝ f Half p := if_pos hp

theorem extensionJets_lower (hf : ContDiffOn ℝ ∞ f Half) (hb : BoundedJets f)
    {p : ℝ × ℝ} (hp : p ∈ Lower) : extensionJets f p = reflectedJets f p := by
  rcases (show p.1 ≤ 0 from hp).eq_or_lt with h | h
  · rw [extensionJets_half f (show p ∈ Half from h.ge)]
    exact funext fun j => (reflectedJets_boundary hf hb j h).symm
  · exact if_neg h.not_ge

private theorem union_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × ℝ → E} {g' : (ℝ × ℝ) →L[ℝ] E} {p : ℝ × ℝ}
    (hh : p ∈ Half → HasFDerivWithinAt g g' Half p)
    (hl : p ∈ Lower → HasFDerivWithinAt g g' Lower p) :
    HasFDerivAt g g' p := by
  have h₁ : HasFDerivWithinAt g g' Half p := by
    by_cases hp : p ∈ Half
    · exact hh hp
    · have hc : IsClosed Half := isClosed_le continuous_const continuous_fst
      exact .of_notMem_closure (by rwa [hc.closure_eq])
  have h₂ : HasFDerivWithinAt g g' Lower p := by
    by_cases hp : p ∈ Lower
    · exact hl hp
    · have hc : IsClosed Lower := isClosed_le continuous_fst continuous_const
      exact .of_notMem_closure (by rwa [hc.closure_eq])
  have hu : Half ∪ Lower = univ := eq_univ_of_forall (fun q => le_total 0 q.1)
  rw [← hasFDerivWithinAt_univ, ← hu]
  exact h₁.union h₂

/-- The two series agree on the seam. Their derivative identities therefore
glue on the two closed half-planes. -/
theorem reflectExtend_taylor (hf : ContDiffOn ℝ ∞ f Half) (hb : BoundedJets f) :
    HasFTaylorSeriesUpTo ∞ (reflectExtend f) (extensionJets f) := by
  have hh : HasFTaylorSeriesUpToOn ∞ (reflectExtend f) (extensionJets f) Half :=
    ((hf.ftaylorSeriesWithin uniqueDiffOn_half).congr
      (fun _ hp => reflectExtend_eq f hp)).congr_series
        (fun j _ _ hp => congrFun (extensionJets_half f hp).symm j)
  have hl : HasFTaylorSeriesUpToOn ∞ (reflectExtend f) (extensionJets f) Lower :=
    (reflectedJets_taylor hf hb).congr_series
      (fun j _ _ hp => congrFun (extensionJets_lower hf hb hp).symm j)
  have hd (j : ℕ) (p : ℝ × ℝ) : HasFDerivAt (fun q => extensionJets f q j)
      (extensionJets f p (j+1)).curryLeft p := by
    have hj : (j : WithTop ℕ∞) < ∞ := WithTop.coe_lt_coe.mpr (ENat.coe_lt_top j)
    exact union_hasFDerivAt (hh.fderivWithin j hj p) (hl.fderivWithin j hj p)
  refine ⟨?_,fun j _ p => hd j p, fun j _ => continuous_iff_continuousAt.mpr
    (fun p => (hd j p).continuousAt)⟩
  intro p
  exact (le_total 0 p.1).elim (hh.zero_eq p) (hl.zero_eq p)

theorem reflectExtend_contDiff (hf : ContDiffOn ℝ ∞ f Half) (hb : BoundedJets f) :
    ContDiff ℝ ∞ (reflectExtend f) :=
  (reflectExtend_taylor hf hb).contDiff

theorem reflectExtend_iteratedFDeriv (hf : ContDiffOn ℝ ∞ f Half) (hb : BoundedJets f)
    (j : ℕ) {p : ℝ × ℝ} (hp : p ∈ Half) :
    iteratedFDeriv ℝ j (reflectExtend f) p = iteratedFDerivWithin ℝ j f Half p := by
  rw [← (reflectExtend_taylor hf hb).eq_iteratedFDeriv (m := j)
    (WithTop.coe_le_coe.mpr le_top) p, extensionJets_half f hp]
  rfl

theorem reflectExtend_iteratedFDeriv_lower (hf : ContDiffOn ℝ ∞ f Half) (hb : BoundedJets f)
    (j : ℕ) {p : ℝ × ℝ} (hp : p ∈ Lower) :
    iteratedFDeriv ℝ j (reflectExtend f) p = reflectedJets f p j := by
  rw [← (reflectExtend_taylor hf hb).eq_iteratedFDeriv (m := j)
    (WithTop.coe_le_coe.mpr le_top) p, extensionJets_lower hf hb hp]

/-- One bound simultaneously for all derivative orders up to k. -/
def reflectConst (k : ℕ) : ℝ := max 1 (∑' n, |a n| * ((2:ℝ)^n)^k)

theorem reflectConst_pos (k : ℕ) : 0 < reflectConst k := lt_of_lt_of_le zero_lt_one (le_max_left ..)

theorem reflectExtend_bound (hf : ContDiffOn ℝ ∞ f Half) (hb : BoundedJets f)
    {j k : ℕ} (hj : j ≤ k) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ p ∈ Half, ‖iteratedFDerivWithin ℝ j f Half p‖ ≤ M) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ j (reflectExtend f) p‖ ≤ reflectConst k * M := by
  rcases le_total 0 p.1 with h | h
  · have hp : p ∈ Half := h
    rw [reflectExtend_iteratedFDeriv hf hb j hp]
    exact (hm p hp).trans (le_mul_of_one_le_left hM (le_max_left ..))
  · have hp : p ∈ Lower := h
    rw [reflectExtend_iteratedFDeriv_lower hf hb j hp]
    refine (reflectedJets_bound hf j hm hp).trans (mul_le_mul_of_nonneg_right ?_ hM)
    refine le_trans ?_ (le_max_right ..)
    exact (summable_abs j).tsum_le_tsum
      (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hj)
        (abs_nonneg _)) (summable_abs k)

/-- In particular, the derivatives on the lower side of the seam, computed
directly from the reflected sum, agree with those from the upper side. -/
theorem reflectedSeries_boundary (hf : ContDiffOn ℝ ∞ f Half) (hb : BoundedJets f)
    (j : ℕ) {p : ℝ × ℝ} (hp : p.1 = 0) :
    iteratedFDerivWithin ℝ j (fun q => ∑' n, a n • f (-(2:ℝ)^n * q.1,q.2)) Lower p =
      iteratedFDerivWithin ℝ j f Half p := by
  have ht := (reflectedJets_taylor hf hb).congr (f₁ := fun q => ∑' n, term f n q)
    (fun _ h => (reflectExtend_eq_series f h).symm)
  exact (ht.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := j)
    (WithTop.coe_le_coe.mpr le_top) uniqueDiffOn_lower (show p ∈ Lower from hp.le)).symm.trans
      (reflectedJets_boundary hf hb j hp)

end Manuscript.Seeley
