import Manuscript.Planar.Cofactor

/-! §5. Exact Euclidean distance to the span of the first three columns
of a nonsingular frame, including an explicit closest vector. -/

noncomputable section
open scoped Matrix RealInnerProductSpace
namespace HyperbolicPlane.Profiles.Planar
open private dot_toLp from Manuscript.Planar.Cofactor

def firstSpan (q : CramerInput) : Submodule ℝ Ambient :=
  Submodule.span ℝ {WithLp.toLp 2 q.1.1.1, WithLp.toLp 2 q.1.2.1, WithLp.toLp 2 q.1.1.2}

def frameDistance (q : CramerInput) : ℝ :=
  Metric.infDist (WithLp.toLp 2 q.1.2.2) (firstSpan q : Set Ambient)

def cofactorNormal (q : CramerInput) : Ambient := WithLp.toLp 2 (cofactor q)

private theorem cofactor_inner (q : CramerInput) (i : Fin 4) :
    ⟪cofactorNormal q,WithLp.toLp 2 (![q.1.1.1,q.1.1.2,q.1.2.1,q.1.2.2] i)⟫ =
      if i=3 then (observationFrame q).det else 0 := by
  rw [cofactorNormal,← dot_toLp]
  change ((observationFrame q).adjugate * observationFrame q) 3 i = _
  rw [Matrix.adjugate_mul]
  simp [Matrix.one_apply,eq_comm]

theorem cofactor_last (q : CramerInput) :
    ⟪cofactorNormal q,WithLp.toLp 2 q.1.2.2⟫ = (observationFrame q).det :=
  cofactor_inner q 3

theorem cofactor_ne_zero {q : CramerInput} (hd : (observationFrame q).det ≠ 0) :
    cofactorNormal q ≠ 0 := by
  intro hz
  apply hd
  rw [← cofactor_last,hz,inner_zero_left]

theorem mem_firstSpan {q : CramerInput} (hd : (observationFrame q).det ≠ 0) (w : Ambient) :
    w ∈ firstSpan q ↔ ⟪cofactorNormal q,w⟫ = 0 := by
  constructor
  · intro hw
    unfold firstSpan at hw
    induction hw using Submodule.span_induction with
    | mem v hv =>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
      rcases hv with rfl|rfl|rfl
      · exact cofactor_inner q 0
      · exact cofactor_inner q 2
      · exact cofactor_inner q 1
    | zero => exact inner_zero_right _
    | add u v _ _ hu hv => rw [inner_add_right,hu,hv,zero_add]
    | smul r v _ hv => rw [real_inner_smul_right,hv,mul_zero]
  · intro hw
    let M := observationFrame q
    let v := M.adjugate *ᵥ w.ofLp
    have hv : v 3 = 0 := by
      change dot (cofactor q) w.ofLp = 0
      rw [dot_toLp]
      exact hw
    have he : M *ᵥ v = M.det • w.ofLp := by
      change M *ᵥ (M.adjugate *ᵥ w.ofLp) = _
      rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec]
    have he' : v 0 • WithLp.toLp 2 q.1.1.1 + v 1 • WithLp.toLp 2 q.1.1.2 +
        v 2 • WithLp.toLp 2 q.1.2.1 = M.det • w := by
      ext i
      have h := congrFun he i
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_four, observationFrame, hv] at h
      simpa [M,observationFrame, mul_comm] using h
    have hz : M.det • w ∈ firstSpan q := by
      rw [← he']
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
        (Submodule.smul_mem _ _ ?_)) (Submodule.smul_mem _ _ ?_)
      all_goals exact Submodule.subset_span (by simp)
    exact (firstSpan q).smul_mem_iff hd |>.mp hz

theorem frameDistance_eq {q : CramerInput} (hd : (observationFrame q).det ≠ 0) :
    frameDistance q = |(observationFrame q).det| / ‖cofactorNormal q‖ := by
  let w : Ambient := WithLp.toLp 2 q.1.2.2
  let v := cofactorNormal q
  let d := (observationFrame q).det
  have h : 0 < ‖v‖ := norm_pos_iff.mpr (cofactor_ne_zero hd)
  have hp : ⟪v,w⟫ = d := cofactor_last q
  change Metric.infDist w (firstSpan q : Set Ambient) = |d| / ‖v‖
  apply le_antisymm
  · let z := (d / ‖v‖^2) • v
    have hz : w-z ∈ firstSpan q := by
      rw [mem_firstSpan hd]
      change ⟪v, w - (d / ‖v‖^2) • v⟫ = 0
      rw [inner_sub_right,hp,real_inner_smul_right,real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 h.ne'),sub_self]
    refine (Metric.infDist_le_dist_of_mem (show w-z ∈ (firstSpan q : Set Ambient) from hz)).trans ?_
    rw [dist_eq_norm,sub_sub_cancel,show z = (d / ‖v‖^2) • v by rfl,norm_smul,
      Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg ‖v‖)]
    exact le_of_eq (by field_simp)
  · apply (Metric.le_infDist ⟨0,Submodule.zero_mem _⟩).mpr
    intro y hy
    have hy' : ⟪v,y⟫ = 0 := (mem_firstSpan hd y).mp hy
    rw [dist_eq_norm,div_le_iff₀ h,mul_comm]
    have hb := abs_real_inner_le_norm v (w-y)
    rwa [inner_sub_right,hp,hy',sub_zero] at hb

end HyperbolicPlane.Profiles.Planar
