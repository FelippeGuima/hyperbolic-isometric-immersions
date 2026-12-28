import Manuscript.Seeley.HalfSpace

/-! # Derivatives of the reflected series

Use the linearity of the dilations to control the j-th derivative by
the j-th derivative alone. At the seam, expand a multilinear form into
its normal and tangential terms and apply one moment identity to each term. -/

noncomputable section
open Set
open scoped ContDiff

namespace Manuscript.Seeley

variable {f : ℝ × ℝ → ℝ}

theorem term_contDiffOn (hf : ContDiffOn ℝ ∞ f Half) (n : ℕ) :
    ContDiffOn ℝ ∞ (term f n) Lower :=
  (hf.comp (dilation n).contDiff.contDiffOn (dilation_mapsTo n)).const_smul (a n)

theorem term_jet (hf : ContDiffOn ℝ ∞ f Half) (j n : ℕ) {p : ℝ × ℝ} (hp : p ∈ Lower) :
    iteratedFDerivWithin ℝ j (term f n) Lower p =
      a n • (iteratedFDerivWithin ℝ j f Half (dilation n p)).compContinuousLinearMap
        (fun _ => dilation n) := by
  have h := hf.comp (dilation n).contDiff.contDiffOn (dilation_mapsTo n)
  rw [term, iteratedFDerivWithin_const_smul_apply ((h p hp).of_le (WithTop.coe_le_coe.mpr le_top)) uniqueDiffOn_lower hp]
  have hd := (dilation n).iteratedFDerivWithin_comp_right hf uniqueDiffOn_half
    (by rw [dilation_preimage]; exact uniqueDiffOn_lower)
    (dilation_mapsTo n hp) (i := j) (WithTop.coe_le_coe.mpr le_top)
  rw [dilation_preimage] at hd
  rw [hd]

theorem term_jet_bound (hf : ContDiffOn ℝ ∞ f Half) (j : ℕ) {M : ℝ}
    (hm : ∀ p ∈ Half, ‖iteratedFDerivWithin ℝ j f Half p‖ ≤ M)
    (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ Lower) :
    ‖iteratedFDerivWithin ℝ j (term f n) Lower p‖ ≤ |a n| * ((2:ℝ)^n)^j * M := by
  rw [term_jet hf j n hp, norm_smul, Real.norm_eq_abs, mul_assoc, mul_comm _ M]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h := hm _ (dilation_mapsTo n hp)
  exact mul_le_mul h (pow_le_pow_left₀ (norm_nonneg _) (dilation_norm n) j)
    (by positivity) ((norm_nonneg _).trans h)

def reflectedJets (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ :=
  fun j => ∑' n, iteratedFDerivWithin ℝ j (term f n) Lower p

theorem term_jet_summable (hf : ContDiffOn ℝ ∞ f Half) (hb : BoundedJets f)
    (j : ℕ) {p : ℝ × ℝ} (hp : p ∈ Lower) :
    Summable (fun n => iteratedFDerivWithin ℝ j (term f n) Lower p) := by
  obtain ⟨M,_,hm⟩ := hb j
  exact Summable.of_norm_bounded ((summable_abs j).mul_right M)
    (fun n => term_jet_bound hf j hm n p hp)

theorem reflectedJets_continuousOn (hf : ContDiffOn ℝ ∞ f Half) (hb : BoundedJets f)
    (j : ℕ) : ContinuousOn (fun p => reflectedJets f p j) Lower := by
  obtain ⟨M,_,hm⟩ := hb j
  exact continuousOn_tsum (fun n => (term_contDiffOn hf n).continuousOn_iteratedFDerivWithin
    (m := j) (WithTop.coe_le_coe.mpr le_top) uniqueDiffOn_lower) ((summable_abs j).mul_right M)
    (term_jet_bound hf j hm)

theorem reflectedJets_bound (hf : ContDiffOn ℝ ∞ f Half) (j : ℕ) {M : ℝ}
    (hm : ∀ p ∈ Half, ‖iteratedFDerivWithin ℝ j f Half p‖ ≤ M)
    {p : ℝ × ℝ} (hp : p ∈ Lower) :
    ‖reflectedJets f p j‖ ≤ (∑' n, |a n| * ((2:ℝ)^n)^j) * M := by
  have h := (summable_abs j).mul_right M
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => term_jet_bound hf j hm n p hp) h
  rw [← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hs).trans
    (hs.tsum_le_tsum (fun n => term_jet_bound hf j hm n p hp) h)

private theorem expanded {j : ℕ} (L : (ℝ × ℝ)[×j]→L[ℝ] ℝ)
    (u v : Fin j → ℝ × ℝ) (r : ℝ) :
    L ((fun i => r • u i) + v) =
      ∑ S : Finset (Fin j), r^S.card • L (S.piecewise u v) := by
  rw [L.map_add_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  have he : S.piecewise (fun i => r • u i) v =
      S.piecewise (fun i => r • S.piecewise u v i) (S.piecewise u v) := by
    funext i
    by_cases hi : i ∈ S <;> simp [hi]
  rw [he, L.map_piecewise_smul (fun _ => r), Finset.prod_const]

theorem dilation_moment {j : ℕ} (L : (ℝ × ℝ)[×j]→L[ℝ] ℝ) (v : Fin j → ℝ × ℝ) :
    HasSum (fun n => a n • L (fun i => dilation n (v i))) (L v) := by
  let u := fun i => ((v i).1,(0:ℝ))
  let w := fun i => ((0:ℝ),(v i).2)
  have he (n : ℕ) : (fun i => dilation n (v i)) = (fun i => (-(2:ℝ)^n) • u i) + w := by
    funext i
    simp [dilation_apply,u,w, Prod.mk_add_mk, Prod.smul_mk]
  have hv : L v = ∑ S : Finset (Fin j), L (S.piecewise u w) := by
    have h : u + w = v := by funext i; simp [u,w,Prod.mk_add_mk]
    exact (congrArg L h.symm).trans (L.map_add_univ u w)
  simp_rw [he, expanded, Finset.smul_sum]
  rw [hv]
  exact hasSum_sum fun S _ => moment_smul S.card (L (S.piecewise u w))

theorem reflectedJets_boundary (hf : ContDiffOn ℝ ∞ f Half) (hb : BoundedJets f)
    (j : ℕ) {p : ℝ × ℝ} (hp : p.1 = 0) :
    reflectedJets f p j = iteratedFDerivWithin ℝ j f Half p := by
  have hl : p ∈ Lower := hp.le
  have he (n : ℕ) : dilation n p = p := by
    rw [dilation_apply, hp, mul_zero]
    exact Prod.ext hp.symm rfl
  ext v
  have hs := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => ℝ × ℝ) ℝ v).hasSum
    (term_jet_summable hf hb j hl).hasSum
  change HasSum _ (reflectedJets f p j v) at hs
  simp only [ContinuousMultilinearMap.apply_apply, term_jet hf j _ hl, he,
    ContinuousMultilinearMap.smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply] at hs
  exact hs.unique (dilation_moment _ v)

end Manuscript.Seeley
