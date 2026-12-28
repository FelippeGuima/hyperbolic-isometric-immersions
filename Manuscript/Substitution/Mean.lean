import Manuscript.Substitution.Mixed

/-! Mean value estimate for substitution along line segments of smooth fields. -/
noncomputable section
namespace Manuscript.Relative
open Set
open scoped ContDiff
variable {a b : ℝ} {ψ : ℝ → ℝ} {p : Plane}

theorem scalar_extension (hab : a < b) (f : scalars a b) :
    ∃ F : Plane → ℝ, ContDiff ℝ ∞ F ∧ EqOn f.val F (strip a b) := by
  obtain ⟨he,hd⟩ := (Seeley.extend_spec hab).1 f.val (scalar_seeley f)
  exact ⟨_,hd.1,by rw [strip_eq_band]; exact he.symm⟩

theorem scalar_deriv (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (deriv ψ) :=
  ContDiff.deriv' (n := ∞) (by simpa using hψ)

theorem liftScalar_jet_deriv (hab : a < b) (hψ : ContDiff ℝ ∞ ψ)
    (n : ℕ) (hp : p ∈ strip a b) (v : Fin n → Plane) (f g : scalars a b) (s : ℝ) :
    HasDerivAt (fun t : ℝ => jetAt hab n hp (liftScalar hψ (f + t • g)) v)
      (jetAt hab n hp (product (liftScalar (scalar_deriv hψ) (f + s • g)) g) v) s := by
  obtain ⟨F,hF,ef⟩ := scalar_extension hab f
  obtain ⟨G,hG,eg⟩ := scalar_extension hab g
  let H : Family := fun x => ψ (F x.2 + x.1 * G x.2)
  have hH : ContDiff ℝ ∞ H :=
    hψ.comp ((hF.comp contDiff_snd).add (contDiff_fst.mul (hG.comp contDiff_snd)))
  have h₁ (t : ℝ) : jetAt hab n hp (liftScalar hψ (f + t • g)) =
      iteratedFDeriv ℝ n (fun q => H (t,q)) p := by
    refine jetAt_eq hab n hp _ (hH.comp (contDiff_const.prodMk contDiff_id)) ?_
    intro q hq
    rw [liftScalar_apply _ _ hq]
    change ψ (f.val q + t * g.val q) = ψ (F q + t*G q)
    rw [ef hq,eg hq]
  have h₂ : jetAt hab n hp (product (liftScalar (scalar_deriv hψ) (f + s • g)) g) =
      iteratedFDeriv ℝ n (fun q => direction H (1,0) (s,q)) p := by
    refine jetAt_eq hab n hp _ ((direction_smooth hH _).comp
      (contDiff_const.prodMk contDiff_id)) ?_
    intro q hq
    change (liftScalar _ _).val q * g.val q = _
    rw [liftScalar_apply _ _ hq]
    change deriv ψ (f.val q + s*g.val q) * g.val q = direction H (1,0) (s,q)
    rw [ef hq,eg hq]
    have h₃ : HasDerivAt (fun t : ℝ => H (t,q)) (deriv ψ (F q + s*G q) * G q) s := by
      have ht : HasDerivAt (fun t : ℝ => F q + t*G q) (G q) s := by
        simpa using (((hasDerivAt_id' s).mul_const (G q)).const_add (F q))
      exact (hψ.differentiable (by simp) _).hasDerivAt.comp s ht
    exact h₃.unique (time_dir hH s q)
  simp only [h₁,h₂]
  exact slice_deriv hH n p v s

theorem substitution_mean (hab : a < b) (hψ : ContDiff ℝ ∞ ψ)
    (n : ℕ) (f g w : scalars a b) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t ∈ Icc (0:ℝ) 1, (scalarGrading hab).norm n
      (product (liftScalar (scalar_deriv hψ) (f + t • g)) g - w) ≤ C) :
    (scalarGrading hab).norm n (liftScalar hψ (f + g) - liftScalar hψ f - w) ≤ C := by
  refine Grading.upper.le ⟨hC,fun i hi p hp => ?_⟩
  let L := jetAt hab i hp
  let d := fun t : ℝ => product (liftScalar (scalar_deriv hψ) (f + t • g)) g
  change ‖L _‖ ≤ C
  apply ContinuousMultilinearMap.opNorm_le_bound hC
  intro v
  have hd (t : ℝ) : HasDerivAt
      (fun s : ℝ => L (liftScalar hψ (f + s • g)) v - s * L w v) (L (d t - w) v) t := by
    rw [map_sub,ContinuousMultilinearMap.sub_apply]
    exact (liftScalar_jet_deriv hab hψ i hp v f g t).sub
      (by simpa using (hasDerivAt_id' t).mul_const (L w v))
  have hb (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : ‖L (d t - w) v‖ ≤ C * ∏ j, ‖v j‖ := by
    have hb' : ‖L (d t - w)‖ ≤ C :=
      (((scalarGrading hab).bound n (d t - w)).2 i hi p hp).trans (h t (Ico_subset_Icc_self ht))
    exact ((L (d t - w)).le_opNorm v).trans (mul_le_mul_of_nonneg_right hb' (by positivity))
  have ht := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hd t).hasDerivWithinAt) hb
  simp only [one_smul,zero_smul,add_zero,one_mul,zero_mul,sub_zero] at ht
  rw [sub_right_comm, map_sub, map_sub,ContinuousMultilinearMap.sub_apply,
    ContinuousMultilinearMap.sub_apply]
  exact ht

end Manuscript.Relative
