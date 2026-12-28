import HyperbolicSpace.Definitions
import HyperbolicSpace.Blocks

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Section 11. Concatenate changes of winding, twice in each horizontal
coordinate. At the end of the strip of height log 9, the ambient motion
is a translation and the horizontal coordinates keep their original order. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace HyperbolicSpace.Blocks

variable {r : ℕ}

/-- Align two collars by a translation of the second piece. Both formulas
agree on a neighbourhood of each point of the joining level. -/
theorem Piece.join {a b c d : ℝ} {k l m : Levels r} (hbc : b < c) (hcd : c < d)
    (h₁ : Piece a b c k l) (h₂ : Piece a c d l m) : Piece a b d k m := by
  obtain ⟨J, u, v, hs, hi, hp, hlo, hmid⟩ := h₁
  obtain ⟨U, v', w, hs', hi', hp', hmid', hhi⟩ := h₂
  let t := v - v'
  let F : Point r → Space r := fun q => if q.1 ≤ c then J q else U q + t
  have left (p : Point r) (h : p.1 ≤ c) : F =ᶠ[𝓝 p] J := by
    rcases h.eq_or_lt with he | ht
    · filter_upwards [hmid p he, hmid' p he] with q hq hq'
      dsimp [F, t]
      split
      · rfl
      · rw [hq, hq']
        abel
    · have hn : ∀ᶠ q : Point r in 𝓝 p, q.1 < c :=
        continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds ht)
      filter_upwards [hn] with q hq
      exact if_pos hq.le
  have right (p : Point r) (h : c < p.1) : F =ᶠ[𝓝 p] (fun q => U q + t) := by
    have hn : ∀ᶠ q : Point r in 𝓝 p, c < q.1 :=
      continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h)
    filter_upwards [hn] with q hq
    exact if_neg hq.not_ge
  refine ⟨F, u, w + t, ?_, ?_, ?_, ?_, ?_⟩
  · intro p h
    rcases le_or_gt p.1 c with hl | hr
    · exact (hs p ⟨h.1, hl⟩).congr_of_eventuallyEq (left p hl)
    · exact ((hs' p ⟨hr.le, h.2⟩).add contDiffAt_const).congr_of_eventuallyEq (right p hr)
  · intro p h x y
    rcases le_or_gt p.1 c with hl | hr
    · rw [(left p hl).fderiv_eq]
      exact hi p ⟨h.1, hl⟩ x y
    · have hd := ((hs' p ⟨hr.le, h.2⟩).differentiableAt (by simp)).hasFDerivAt
      rw [((hd.add_const t).congr_of_eventuallyEq (right p hr)).fderiv]
      exact hi' p ⟨hr.le, h.2⟩ x y
  · intro z p h
    have ht : Tendsto (shiftX a z) (𝓝 p) (𝓝 (shiftX a z p)) := by
      apply Continuous.continuousAt
      exact continuous_fst.prodMk (continuous_snd.add continuous_const)
    rcases le_or_gt p.1 c with hl | hr
    · filter_upwards [ht.eventually (left _ hl), left p hl, hp z p ⟨h.1, hl⟩]
        with q hq hq' hper
      exact hq.trans (hper.trans hq'.symm)
    · filter_upwards [ht.eventually (right _ hr), right p hr, hp' z p ⟨hr.le, h.2⟩]
        with q hq hq' hper
      exact hq.trans ((congrArg (· + t) hper).trans hq'.symm)
  · intro p h
    exact (left p (h.trans_le hbc.le)).trans (hlo p h)
  · intro p h
    filter_upwards [right p (h ▸ hcd), hhi p h] with q hq hq'
    exact hq.trans ((congrArg (· + t) hq').trans (add_assoc _ _ _))

/-- For a fixed target level vector, build the required strip by removing
one increment at a time. All intervals are fixed before the radius is chosen. -/
theorem CanChange.to_levels (h : CanChange r) (l : Levels r)
    (hl : 0 < ∑ i, l i) (b c : ℝ) (hbc : b < c) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), Piece a b c 0 l := by
  induction l using (measure (fun k : Levels r => ∑ i, k i)).wf.induction
      generalizing b c with
  | h l ih =>
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl.ne'
    let k := Function.update l i (l i - 1)
    have he : increment k i = l := by
      simp [increment, k, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)]
    have hsum : (∑ j, k j) < ∑ j, l j := by
      have hm := Finset.mem_univ i
      calc
        _ = l i - 1 + ∑ j ∈ Finset.univ \ {i}, l j :=
          Finset.sum_update_of_mem hm l _
        _ < l i + ∑ j ∈ Finset.univ \ {i}, l j := by omega
        _ = ∑ j, l j := by
          rw [← Finset.sum_update_of_mem hm l, Function.update_eq_self]
    rw [← he]
    by_cases hk : (∑ j, k j) = 0
    · have hz : k = 0 := funext fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hk j (Finset.mem_univ j)
      rw [hz]
      exact h b c hbc 0 i
    · obtain ⟨d, hbd, hdc⟩ := exists_between hbc
      filter_upwards [ih k hsum (Nat.pos_of_ne_zero hk) b d hbd, h d c hdc k i]
        with a h₁ h₂
      exact h₁.join hbd hdc h₂

/-- Each winding has been tripled twice, so the sum of squares is divided by 81. -/
theorem radialSum_two (a : ℝ) :
    radialSum a (fun _ : Fin r => 2) = radialSum a (0 : Levels r) / 81 := by
  unfold radialSum
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  norm_num [radius]
  ring

/-- Translation of the integration variable aligns the axial increments.
The equality of integrands holds on the whole line. -/
theorem axial_shift (R t : ℝ) :
    axial (R / 81) (t + Real.log 9) = axial R t + axial (R / 81) (Real.log 9) := by
  let F (u : ℝ) := Real.sqrt (1 - R / 81 * Real.exp (2*u))
  have hf : Continuous F := by unfold F; fun_prop
  have he : axial R t = ∫ u in Real.log 9..t + Real.log 9, F u := by
    have hc := intervalIntegral.integral_comp_add_right (a := 0) (b := t) F (Real.log 9)
    rw [zero_add] at hc
    rw [← hc]
    apply intervalIntegral.integral_congr
    intro u _
    have hexp : Real.exp (2*(u + Real.log 9)) = Real.exp (2*u) * 81 := by
      rw [mul_add, Real.exp_add, two_mul (Real.log 9), Real.exp_add,
        Real.exp_log (by norm_num : (0:ℝ) < 9)]
      ring
    dsimp [F]
    rw [hexp]
    congr 1
    ring
  rw [he, add_comm (∫ u in Real.log 9..t + Real.log 9, F u)]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 (Real.log 9))
    (hf.intervalIntegrable (Real.log 9) (t + Real.log 9))).symm

theorem circle_shift (a t x : ℝ) :
    circle a 2 (t + Real.log 9) (Real.exp (-Real.log 9) * x) = circle a 0 t x := by
  have harg : (9:ℝ)⁻¹ * x / (a / 9) = x / a := by
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  have he := Real.exp_log (by norm_num : (0:ℝ) < 9)
  funext i
  fin_cases i <;> norm_num [circle, radius, Real.exp_neg, Real.exp_add, he, harg] <;> ring_nf

/-- The translation accumulated by the axial coordinate of the final collar. -/
def endTranslation (a : ℝ) : Space r
  | none => ![0, axial (radialSum a (0 : Levels r) / 81) (Real.log 9)]
  | some _ => 0

theorem collar_shift (a : ℝ) (p : Point r) :
    collar a (fun _ => 2) (deck (Real.log 9) p) =
      collar a 0 p + endTranslation a := by
  funext j
  cases j with
  | none =>
    funext i
    fin_cases i <;> simp [collar, deck, endTranslation, radialSum_two, axial_shift]
  | some i =>
    rw [Pi.add_apply, endTranslation, add_zero]
    exact circle_shift a p.1 (p.2 i)

/-- The deck transformation identifies the two collars up to one constant
target translation. The coordinate change to Euclidean space preserves
all pairings of derivatives. -/
theorem Piece.hasStrip {a : ℝ} (ha : 0 < a)
    (h : Piece a 0 (Real.log 9) (0 : Levels r) (fun _ => 2)) : HasStrip r := by
  obtain ⟨J, v, w, hs, hi, hp, hlo, hhi⟩ := h
  refine ⟨Real.log 9, 2*Real.pi*a, blockMap r ∘ J, blockMap r (endTranslation a + w - v),
    Real.log_pos (by norm_num), by positivity, ?_, ?_, ?_, ?_⟩
  · intro p h
    exact (blockMap r).contDiff.contDiffAt.comp p (hs p h)
  · intro p h i j
    have hd := (blockMap r).hasFDerivAt.comp p
      ((hs p h).differentiableAt (by simp)).hasFDerivAt
    unfold velocity
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      blockMap_inner, hi p h, metric_basisVector]
  · intro p h
    have ht : Tendsto (deck (Real.log 9)) (𝓝 p) (𝓝 (deck (Real.log 9) p)) :=
      (contDiff_deck _).continuous.continuousAt
    have he : (deck (Real.log 9) p).1 = Real.log 9 := by simp [deck, h]
    filter_upwards [hlo _ h, ht.eventually (hhi _ he)] with q hq hq'
    rw [Function.comp_apply, Function.comp_apply, ← map_add]
    apply congrArg (blockMap r)
    rw [hq, hq', collar_shift]
    abel
  · intro z p h
    filter_upwards [hp z p ⟨h.1, h.2.le⟩] with q hq
    exact congrArg (blockMap r) hq

/-- A one-coordinate change on every fixed interval suffices for the
global strip, with a common period in all horizontal coordinates. -/
theorem hasStrip_of_change {r : ℕ} (hr : 1 ≤ r) (h : CanChange r) : HasStrip r := by
  have hn : 0 < ∑ _ : Fin r, (2 : ℕ) := by
    simp
    omega
  have he := h.to_levels (fun _ => 2) hn 0 (Real.log 9) (Real.log_pos (by norm_num))
  have hpos : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  obtain ⟨a, ha, hp⟩ := (hpos.and he).exists
  exact hp.hasStrip ha

end HyperbolicSpace.Blocks
