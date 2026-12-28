import Review.CompareEightGeometry

/-! Transport the flatness, tensor and smallness conditions of Lemma 8.3.
A linear map L on the target scales the seminorm at each order by at most
its operator norm. Shrinking the common radius by 2 + ‖L‖ handles the
change of norm and converts closed bounds to strict ones. -/

noncomputable section

open Set IndependentEight
open scoped ContDiff

namespace Manuscript.Relative.EightComparison

variable {a b ε : ℝ} {J Z : Plane → Ambient} {D : Plane → Tensor} {k : ℕ}
variable {Y W : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem flat_iff {f : Plane → Y} : Annulus.flat a b f ↔ flat a b f :=
  ⟨fun h u hu θ n => h n (u,θ) hu,fun h n p hp => h p.1 hp p.2 n⟩

theorem flat_euclid_iff (hab : a < b) (hJ : smoothCylinder a b J) :
    Annulus.flat a b (euclid ∘ J) ↔ flat a b J := by
  rw [flat_iff]
  unfold flat
  apply forall_congr'
  intro u
  apply forall_congr'
  intro hu
  apply forall_congr'
  intro θ
  have hp : (u,θ) ∈ strip a b := by
    change u ∈ Icc a b
    rcases hu with rfl | rfl <;> exact ⟨by linarith,by linarith⟩
  apply forall_congr'
  intro n
  constructor
  · intro h
    ext v : 1
    apply euclid.injective
    rw [← jet hab hJ hp, h]
    exact (map_zero euclid).symm
  · intro h
    ext v : 1
    rw [jet hab hJ hp, h]
    exact map_zero euclid

theorem tensor_iff :
    Annulus.admissibleTensor a b D ↔
      smoothCylinder a b D ∧ invariantSymmetric a b D ∧ flat a b D := by
  have he (i j : Fin 2) (x : ℝ) : sign i * sign j * x = if i = j then x else -x := by
    fin_cases i <;> fin_cases j <;> norm_num [sign]
  rw [Annulus.admissibleTensor,flat_iff, show (invariantSymmetric a b D ∧ flat a b D) ↔ (flat a b D ∧ invariantSymmetric a b D) from and_comm]
  simp only [invariantSymmetric,he]
  rfl

theorem jets_sub (hab : a < b) {f g : Plane → Y}
    (hf : ContDiffOn ℝ ∞ f (strip a b)) (hg : ContDiffOn ℝ ∞ g (strip a b))
    {p : Plane} (hp : p ∈ strip a b) (n : ℕ) :
    iteratedFDerivWithin ℝ n (f - g) (strip a b) p =
      iteratedFDerivWithin ℝ n f (strip a b) p - iteratedFDerivWithin ℝ n g (strip a b) p := by
  have hneg : ContDiffOn ℝ ∞ ((-1 : ℝ) • g) (strip a b) := hg.const_smul (-1 : ℝ)
  rw [show f - g = f + (-1 : ℝ) • g by rw [neg_one_smul, sub_eq_add_neg],
    iteratedFDerivWithin_add_apply (contDiffOn_infty.mp hf n p hp)
      (contDiffOn_infty.mp hneg n p hp) (strip_unique hab) hp,
    iteratedFDerivWithin_const_smul_apply (contDiffOn_infty.mp hg n p hp) (strip_unique hab) hp,
    neg_one_smul, ← sub_eq_add_neg]

def radius (L : Y →L[ℝ] W) (ε : ℝ) : ℝ := ε / (‖L‖ + 2)

theorem radius_pos (L : Y →L[ℝ] W) (hε : 0 < ε) : 0 < radius L ε := by
  unfold radius
  positivity

theorem radius_mul (L : Y →L[ℝ] W) (ε : ℝ) : (‖L‖ + 2) * radius L ε = ε := by
  exact mul_div_cancel₀ ε (by positivity : ‖L‖ + 2 ≠ 0)

theorem radius_lt (L : Y →L[ℝ] W) (hε : 0 < ε) : radius L ε < ε :=
  calc
    radius L ε < (‖L‖ + 2) * radius L ε :=
      lt_mul_of_one_lt_left (radius_pos L hε) (by linarith [norm_nonneg L])
    _ = ε := radius_mul _ _

theorem image_bound (hab : a < b) (L : Y →L[ℝ] W) {f : Plane → Y}
    (hf : ContDiffOn ℝ ∞ f (strip a b)) (hε : 0 < ε)
    (h : Annulus.boundedJets (strip a b) f k (radius L ε)) :
    ∀ n ≤ k, ∀ p ∈ strip a b, ‖iteratedFDerivWithin ℝ n (L ∘ f) (strip a b) p‖ < ε := by
  intro n hn p hp
  rw [L.iteratedFDerivWithin_comp_left (contDiffOn_infty.mp hf n p hp) (strip_unique hab) hp le_rfl]
  refine lt_of_le_of_lt (L.norm_compContinuousMultilinearMap_le _) ?_
  calc
    _ ≤ ‖L‖ * radius L ε := mul_le_mul_of_nonneg_left (h n hn p hp) (norm_nonneg _)
    _ < (‖L‖ + 2) * radius L ε :=
      mul_lt_mul_of_pos_right (lt_add_of_pos_right _ (by norm_num : (0:ℝ) < 2)) (radius_pos L hε)
    _ = ε := radius_mul _ _

theorem near_to_jets (hab : a < b) (hJ : smoothCylinder a b J) (hZ : smoothCylinder a b Z)
    (hε : 0 < ε) (h : near a b k (radius euclid.toContinuousLinearMap ε) J Z) :
    Annulus.boundedJets (strip a b) (euclid ∘ J - euclid ∘ Z) k ε := by
  have hb : Annulus.boundedJets (strip a b) (J - Z) k (radius euclid.toContinuousLinearMap ε) := by
    intro n hn p hp
    rw [jets_sub hab hJ.1 hZ.1 hp]
    exact (h n hn p hp).le
  have he : euclid ∘ J - euclid ∘ Z = euclid.toContinuousLinearMap ∘ (J - Z) :=
    funext fun p => (map_sub euclid (J p) (Z p)).symm
  rw [he]
  exact fun n hn p hp =>
    (image_bound hab _ (show ContDiffOn ℝ ∞ (J - Z) _ from hJ.1.sub hZ.1) hε hb n hn p hp).le

theorem jets_to_near (hab : a < b) (hJ : smoothCylinder a b J) (hZ : smoothCylinder a b Z)
    (hε : 0 < ε) (h : Annulus.boundedJets (strip a b) (euclid ∘ J - euclid ∘ Z) k
      (radius euclid.symm.toContinuousLinearMap ε)) :
    near a b k ε J Z := by
  have hs : ContDiffOn ℝ ∞ (euclid ∘ J - euclid ∘ Z) (strip a b) :=
    (smooth_iff.mpr hJ).1.sub (smooth_iff.mpr hZ).1
  have hb := image_bound hab _ hs hε h
  have he : euclid.symm.toContinuousLinearMap ∘ (euclid ∘ J - euclid ∘ Z) = J - Z := by
    funext p
    change euclid.symm (euclid (J p) - euclid (Z p)) = J p - Z p
    rw [map_sub, euclid.symm_apply_apply, euclid.symm_apply_apply]
  rw [he] at hb
  intro n hn p hp
  rw [← jets_sub hab hJ.1 hZ.1 hp]
  exact hb n hn p hp

theorem tensor_near_iff :
    near a b k ε D 0 ↔
      ∀ n ≤ k, ∀ p ∈ strip a b, ‖iteratedFDerivWithin ℝ n D (strip a b) p‖ < ε := by
  simp only [near, show (0 : Plane → Tensor) = fun _ => (0 : Tensor) by rfl,
    iteratedFDerivWithin_zero_fun, Pi.zero_apply, sub_zero]

theorem tensor_to_jets (L : Y →L[ℝ] W) (hε : 0 < ε) (h : near a b k (radius L ε) D 0) :
    Annulus.boundedJets (strip a b) D k ε :=
  fun n hn p hp => (tensor_near_iff.mp h n hn p hp).le.trans (radius_lt L hε).le

theorem tensor_to_near (L : Y →L[ℝ] W) (hε : 0 < ε)
    (h : Annulus.boundedJets (strip a b) D k (radius L ε)) :
    near a b k ε D 0 := by
  apply tensor_near_iff.mpr
  intro n hn p hp
  exact (h n hn p hp).trans_lt (radius_lt L hε)

end Manuscript.Relative.EightComparison
