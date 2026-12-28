import Manuscript.Relative.Statement
import Review.ExtraEight

/-! The two formulations use the same coordinates on the strip. Their
target spaces carry different norms. The continuous linear equivalence
below changes only the ambient norm, preserving the Euclidean metric
and carrying each of the three normal Hessian entries to its projection. -/

noncomputable section

open Set IndependentEight
open scoped RealInnerProductSpace ContDiff

namespace Manuscript.Relative.EightComparison

variable {a b : ℝ} {p : Plane} {J V : Plane → Ambient}

/-- Identity on coordinates, with Euclidean norm on the target. -/
def euclid : Ambient ≃L[ℝ] Annulus.Ambient :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm

theorem strip_unique (hab : a < b) : UniqueDiffOn ℝ (strip a b) := by
  have he : strip a b = Icc a b ×ˢ (univ : Set ℝ) := by ext; simp [strip]
  rw [he]
  exact (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ

theorem euclid_onto (F : Plane → Annulus.Ambient) :
    ∃ J : Plane → Ambient, euclid ∘ J = F :=
  ⟨euclid.symm ∘ F, funext fun _ => euclid.apply_symm_apply _⟩

theorem euclid_add (J V : Plane → Ambient) :
    euclid ∘ J + euclid ∘ V = euclid ∘ (J + V) :=
  funext fun p => (map_add euclid (J p) (V p)).symm

theorem smooth_iff :
    Annulus.smoothPeriodic a b (euclid ∘ J) ↔ smoothCylinder a b J := by
  constructor
  · intro h
    have hc := euclid.symm.toContinuousLinearMap.contDiff.comp_contDiffOn h.1
    have he : euclid.symm.toContinuousLinearMap ∘ (euclid ∘ J) = J :=
      funext fun _ => euclid.symm_apply_apply _
    rw [he] at hc
    exact ⟨hc,fun p hp => euclid.injective (h.2 p hp)⟩
  · intro h
    exact ⟨euclid.toContinuousLinearMap.contDiff.comp_contDiffOn h.1,
      fun p hp => congrArg euclid (h.2 p hp)⟩

theorem smooth_add (hJ : smoothCylinder a b J) (hV : smoothCylinder a b V) :
    smoothCylinder a b (J + V) := by
  refine ⟨hJ.1.add hV.1, ?_⟩
  intro p hp
  simp only [Pi.add_apply, hJ.2 p hp, hV.2 p hp]

theorem equivariant_iff :
    Annulus.equivariant a b (euclid ∘ J) ↔ equivariant a b J :=
  ⟨fun h p hp => euclid.injective (h p hp), fun h p hp => congrArg euclid (h p hp)⟩

theorem differential (hab : a < b) (hp : p ∈ strip a b) (v : Plane) :
    fderivWithin ℝ (euclid ∘ J) (strip a b) p v =
      euclid (fderivWithin ℝ J (strip a b) p v) := by
  rw [euclid.comp_fderivWithin (strip_unique hab p hp)]
  rfl

theorem jet (hab : a < b) (hJ : smoothCylinder a b J)
    (hp : p ∈ strip a b) (n : ℕ) (v : Fin n → Plane) :
    iteratedFDerivWithin ℝ n (euclid ∘ J) (strip a b) p v =
      euclid (iteratedFDerivWithin ℝ n J (strip a b) p v) := by
  have he := euclid.toContinuousLinearMap.iteratedFDerivWithin_comp_left
    (contDiffOn_infty.mp hJ.1 n p hp) (strip_unique hab) hp le_rfl
  exact congrArg (fun L => L v) he

theorem immersion_iff (hab : a < b) :
    Annulus.immersion a b (euclid ∘ J) ↔ smoothCylinder a b J ∧ immersion a b J := by
  rw [Annulus.immersion, smooth_iff]
  apply and_congr_right
  intro _
  unfold immersion
  constructor
  · intro h q hq v w hvw
    apply h q hq
    exact (differential hab hq v).trans
      ((congrArg euclid hvw).trans (differential hab hq w).symm)
  · intro h q hq v w hvw
    apply h q hq
    apply euclid.injective
    exact (differential hab hq v).symm.trans (hvw.trans (differential hab hq w))

theorem axis_eq (i : Fin 2) : Annulus.basis i = axis i := by
  fin_cases i <;> rfl

theorem inner_euclid (z w : Ambient) : ⟪euclid z, euclid w⟫ = dotProduct z w := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

theorem metric_eq (hab : a < b) (J : Plane → Ambient) (hp : p ∈ strip a b) :
    Annulus.metric a b (euclid ∘ J) p = metric a b J p := by
  funext i j
  change ⟪fderivWithin ℝ (euclid ∘ J) (strip a b) p (Annulus.basis i),
    fderivWithin ℝ (euclid ∘ J) (strip a b) p (Annulus.basis j)⟫ = _
  rw [differential hab hp, differential hab hp, axis_eq, axis_eq, inner_euclid]
  rfl

/-- Decomposition as tangent plus orthogonal is equivalent to being the
projection onto the orthogonal complement. -/
theorem normalPart_iff (hab : a < b) (hp : p ∈ strip a b) (z w : Ambient) :
    normalPart J (strip a b) p z w ↔
      euclid w = (LinearMap.range (fderivWithin ℝ (euclid ∘ J) (strip a b) p))ᗮ.starProjection
        (euclid z) := by
  let L := fderivWithin ℝ J (strip a b) p
  let T := fderivWithin ℝ (euclid ∘ J) (strip a b) p
  let U := LinearMap.range T
  have ht (v : Plane) : T v = euclid (L v) := differential hab hp v
  have ho : euclid w ∈ Uᗮ ↔ ∀ v, dotProduct w (L v) = 0 := by
    rw [Submodule.mem_orthogonal']
    constructor
    · intro h v
      rw [← inner_euclid, ← ht]
      exact h (T v) ⟨v,rfl⟩
    · rintro h _ ⟨v,rfl⟩
      change ⟪euclid w, T v⟫ = 0
      rw [ht, inner_euclid, h]
  change ((∃ v, z = L v + w) ∧ ∀ v, dotProduct w (L v) = 0) ↔
    euclid w = Uᗮ.starProjection (euclid z)
  constructor
  · rintro ⟨⟨v, hv⟩, hw⟩
    have hm : T v ∈ U := ⟨v,rfl⟩
    rw [hv, map_add, ← ht, Submodule.starProjection_orthogonal,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, map_add,
      Submodule.starProjection_eq_self_iff.mpr hm,
      U.starProjection_apply_eq_zero_iff.mpr (ho.mpr hw), add_zero, add_sub_cancel_left]
  · intro hw
    refine ⟨?_,ho.mp (hw.symm ▸ Uᗮ.starProjection_apply_mem (euclid z))⟩
    obtain ⟨v,hv⟩ := U.starProjection_apply_mem (euclid z)
    change T v = U.starProjection (euclid z) at hv
    refine ⟨v, euclid.injective ?_⟩
    rw [map_add, ← ht, hv, hw, Submodule.starProjection_orthogonal,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, add_sub_cancel]

theorem projected_hessian (hab : a < b) (hJ : smoothCylinder a b J)
    (hp : p ∈ strip a b) (i j : Fin 2) (w : Ambient) :
    normalPart J (strip a b) p
      (iteratedFDerivWithin ℝ 2 J (strip a b) p ![axis i,axis j]) w ↔
      euclid w = Annulus.alpha a b (euclid ∘ J) p i j := by
  rw [normalPart_iff hab hp]
  unfold Annulus.alpha Annulus.strip
  change _ ↔ euclid w = (LinearMap.range (fderivWithin ℝ (euclid ∘ J)
    (strip a b) p))ᗮ.starProjection (iteratedFDerivWithin ℝ 2
    (euclid ∘ J) (strip a b) p ![Annulus.basis i,Annulus.basis j])
  rw [axis_eq, axis_eq, jet hab hJ hp]

theorem euclid_zero (z : Ambient) : euclid z = 0 ↔ z = 0 :=
  ⟨fun h => euclid.injective (h.trans (map_zero euclid).symm), fun h => by rw [h, map_zero]⟩

theorem nondegeneracy_iff (A B C : Ambient) :
    (LinearIndependent ℝ ![euclid A,euclid C] ∧
      ∃ r t : ℝ, r • euclid A + (2 : ℝ) • euclid B + t • euclid C = 0 ∧ r*t - 1 ≠ 0) ↔
    (∀ x y : ℝ, x • A + y • C = 0 → x = 0 ∧ y = 0) ∧
      ∃ r t : ℝ, r • A + (2 : ℝ) • B + t • C = 0 ∧ r*t - 1 ≠ 0 := by
  simp only [LinearIndependent.pair_iff, ← map_smul, ← map_add, euclid_zero]

theorem regular_iff (hab : a < b) (hJ : smoothCylinder a b J) :
    Annulus.nondegenerate a b (euclid ∘ J) ↔ regular a b J := by
  unfold Annulus.nondegenerate regular
  apply forall_congr'
  intro q
  apply forall_congr'
  intro hq
  dsimp only
  constructor
  · intro h
    let S := Annulus.alpha a b (euclid ∘ J) q
    obtain ⟨A,hA⟩ := euclid.surjective (S 0 0)
    obtain ⟨B,hB⟩ := euclid.surjective (S 0 1)
    obtain ⟨C,hC⟩ := euclid.surjective (S 1 1)
    refine ⟨A,B,C,(projected_hessian hab hJ hq 0 0 _).mpr hA,
      (projected_hessian hab hJ hq 0 1 _).mpr hB,
      (projected_hessian hab hJ hq 1 1 _).mpr hC,(nondegeneracy_iff A B C).mp ?_⟩
    rw [hA,hB,hC]
    exact h
  · rintro ⟨A,B,C,hA,hB,hC,h⟩
    rw [← (projected_hessian hab hJ hq 0 0 _).mp hA,
      ← (projected_hessian hab hJ hq 0 1 _).mp hB,
      ← (projected_hessian hab hJ hq 1 1 _).mp hC]
    exact (nondegeneracy_iff A B C).mpr h

end Manuscript.Relative.EightComparison
