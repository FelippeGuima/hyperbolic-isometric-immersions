import Manuscript.Relative.Symmetry

/-! Coordinates for the annulus problem and comparisons of the Cᵏ neighborhoods.
All jets in this file are derivatives within the closed strip. -/
noncomputable section
open Set
open scoped ContDiff Matrix
namespace Manuscript.Relative

variable {a b ε : ℝ} {k : ℕ} {p : Plane} {J Z : Plane → Ambient} {D : Plane → Tensor}

def embedFlat (a b : ℝ) : flatEquivariant a b →ₗ[ℝ] equivariantFields a b where
  toFun V := ⟨flatEquivariantInclusion a b V,V.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fieldValue (V : flatEquivariant a b) : Plane → Ambient := fun p i => (V.val i).val p

theorem fieldValue_smooth (V : flatEquivariant a b) :
    smoothCylinder a b (fieldValue V) :=
  ⟨contDiffOn_pi.mpr fun i => (scalar_smooth (flatInclusion a b (V.val i))).1,
    fun p hp => funext fun i => (scalar_smooth (flatInclusion a b (V.val i))).2 p hp⟩

theorem fieldValue_equivariant (V : flatEquivariant a b) :
    equivariant a b (fieldValue V) :=
  fun p hp => funext fun i => V.property i p hp

private theorem endpoint_mem_strip (h : a < b) {u : ℝ} (hu : u = a ∨ u = b) (θ : ℝ) :
    (u,θ) ∈ strip a b := by
  change u ∈ Icc a b
  rcases hu with rfl | rfl <;> exact ⟨by linarith,by linarith⟩

theorem fieldValue_flat (h : a < b) (V : flatEquivariant a b) :
    flat a b (fieldValue V) := by
  intro u hu θ n
  have hp := endpoint_mem_strip h hu θ
  ext v i
  have he := (ContinuousLinearMap.proj i : Ambient →L[ℝ] ℝ).iteratedFDerivWithin_comp_left
    (contDiffOn_infty.mp (fieldValue_smooth V).1 n _ hp) (strip_uniqueDiff h) hp le_rfl
  have hz : iteratedFDerivWithin ℝ n ((ContinuousLinearMap.proj i : Ambient →L[ℝ] ℝ) ∘
      fieldValue V) (strip a b) (u,θ) = 0 := (mem_flatFields.mp (V.val i).property).2 u hu θ n
  exact congrArg (fun L => L v) (he.symm.trans hz)

/-- Actual mixed entry in position 1. -/
def tensorEntry (i : Fin 3) : Tensor →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (![0,1,1] i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj (![0,0,1] i : Fin 2))

section Coordinate
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Plane → Y}

def scalarCoordinate (hf : smoothCylinder a b f) (L : Y →L[ℝ] ℝ) : scalars a b :=
  ⟨zeroExtend a b (L ∘ f),zeroExtend_scalar
    ⟨L.contDiff.comp_contDiffOn hf.1,fun p hp => congrArg L (hf.2 p hp)⟩⟩

theorem scalarCoordinate_eq (hf : smoothCylinder a b f) (L : Y →L[ℝ] ℝ) (hp : p ∈ strip a b) :
    (scalarCoordinate hf L).val p = L (f p) := zeroExtend_eq _ hp

theorem scalarCoordinate_flat (h : a < b) (hf : smoothCylinder a b f) (hz : flat a b f)
    (L : Y →L[ℝ] ℝ) : flat a b (scalarCoordinate hf L).val := by
  intro u hu θ n
  have hp := endpoint_mem_strip h hu θ
  have he : EqOn (scalarCoordinate hf L).val (L ∘ f) (strip a b) :=
    fun _ ht => scalarCoordinate_eq hf L ht
  rw [iteratedFDerivWithin_congr he hp n,L.iteratedFDerivWithin_comp_left
    (contDiffOn_infty.mp hf.1 n _ hp) (strip_uniqueDiff h) hp le_rfl, hz u hu θ n]
  ext v
  simp

private theorem coordinate_bound (h : a < b) (L : Y →L[ℝ] ℝ) (hl : ∀ y, ‖L y‖ ≤ ‖y‖)
    (hf : ContDiffOn ℝ ∞ f (strip a b)) (hp : p ∈ strip a b) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (L ∘ f) (strip a b) p‖ ≤
    ‖iteratedFDerivWithin ℝ n f (strip a b) p‖ := by
  have hl' : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one (by simpa using hl)
  rw [L.iteratedFDerivWithin_comp_left
    (contDiffOn_infty.mp hf n _ hp) (strip_uniqueDiff h) hp le_rfl]
  exact (L.norm_compContinuousMultilinearMap_le _).trans (mul_le_of_le_one_left (norm_nonneg _) hl')

private theorem jets_sub (h : a < b) {g : Plane → Y}
    (hf : ContDiffOn ℝ ∞ f (strip a b)) (hg : ContDiffOn ℝ ∞ g (strip a b))
    (hp : p ∈ strip a b) (n : ℕ) :
    iteratedFDerivWithin ℝ n (f + (-1 : ℝ) • g) (strip a b) p =
    iteratedFDerivWithin ℝ n f (strip a b) p - iteratedFDerivWithin ℝ n g (strip a b) p := by
  have hneg : ContDiffOn ℝ ∞ ((-1 : ℝ) • g) (strip a b) := hg.const_smul (-1 : ℝ)
  rw [iteratedFDerivWithin_add_apply (contDiffOn_infty.mp hf n p hp)
    (contDiffOn_infty.mp hneg n p hp) (strip_uniqueDiff h) hp,
    iteratedFDerivWithin_const_smul_apply (contDiffOn_infty.mp hg n p hp) (strip_uniqueDiff h) hp,
    neg_one_smul, ← sub_eq_add_neg]

end Coordinate

def packField (_h : a < b) (hj : smoothCylinder a b J) (he : equivariant a b J) :
    equivariantFields a b :=
  ⟨fun i => scalarCoordinate hj (ContinuousLinearMap.proj i), by
    intro i p hp
    rw [scalarCoordinate_eq hj _ (show reflect p ∈ strip a b from hp),scalarCoordinate_eq hj _ hp]
    exact congrFun (he p hp) i⟩

theorem packField_eq (h : a < b) (hj : smoothCylinder a b J) (he : equivariant a b J)
    (i : Fin 4) (hp : p ∈ strip a b) :
    ((packField h hj he).val i).val p = J p i := scalarCoordinate_eq hj _ hp

def packTensor (h : a < b) (hd : smoothCylinder a b D) (hi : invariantSymmetric a b D)
    (hz : flat a b D) : flatTensors a b :=
  ⟨fun i => ⟨(scalarCoordinate hd (tensorEntry i)).val,
    mem_flatFields.mpr ⟨(scalarCoordinate hd (tensorEntry i)).property,
      scalarCoordinate_flat h hd hz (tensorEntry i)⟩⟩,by
    intro i p hp
    change (scalarCoordinate hd (tensorEntry i)).val (reflect p) =
      if i = 1 then -(scalarCoordinate hd (tensorEntry i)).val p
      else (scalarCoordinate hd (tensorEntry i)).val p
    rw [scalarCoordinate_eq hd _ (show reflect p ∈ strip a b from hp),scalarCoordinate_eq hd _ hp]
    change D (reflect p) (![0,0,1] i) (![0,1,1] i) = _
    rw [(hi p hp _ _).2]
    fin_cases i <;> norm_num [sign,tensorEntry]⟩

theorem packTensor_eq (h : a < b) (hd : smoothCylinder a b D) (hi : invariantSymmetric a b D)
    (hz : flat a b D) (i : Fin 3) (hp : p ∈ strip a b) :
    ((packTensor h hd hi hz).val i).val p = tensorEntry i (D p) := scalarCoordinate_eq hd _ hp

private theorem scalar_sub_bound (h : a < b) (hj : smoothCylinder a b J)
    (hz : smoothCylinder a b Z) (hε : 0 < ε) (hn : near a b k ε J Z)
    (i : Fin 4) (X Y : scalars a b)
    (hx : ∀ {p}, p ∈ strip a b → X.val p = J p i)
    (hy : ∀ {p}, p ∈ strip a b → Y.val p = Z p i) :
    (scalarGrading h).norm k (X - Y) ≤ ε := by
  let L : Ambient →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hL : ∀ y, ‖L y‖ ≤ ‖y‖ := fun y => norm_le_pi_norm y i
  have heq : EqOn (X - Y).val
      (L ∘ (J + (-1 : ℝ) • Z)) (strip a b) := by
    intro p hp
    change (X).val p - (Y).val p = _
    rw [hx hp,hy hp]
    simp [L,sub_eq_add_neg]
  refine Grading.upper.le ⟨hε.le,fun n hn' p hp => ?_⟩
  rw [iteratedFDerivWithin_congr heq hp n]
  have hc : ContDiffOn ℝ ∞ (J + (-1 : ℝ) • Z) (strip a b) :=
    hj.1.add (hz.1.const_smul (-1 : ℝ))
  refine (coordinate_bound h L hL hc hp n).trans ?_
  rw [jets_sub h hj.1 hz.1 hp n]
  exact (hn n hn' p hp).le

private theorem equivariantFields_bound (h : a < b) (hj : smoothCylinder a b J)
    (hz : smoothCylinder a b Z) (hε : 0 < ε) (hn : near a b k ε J Z)
    (X Y : equivariantFields a b)
    (hx : ∀ i, ∀ {p}, p ∈ strip a b → (X.val i).val p = J p i)
    (hy : ∀ i, ∀ {p}, p ∈ strip a b → (Y.val i).val p = Z p i) :
    equivariantFieldsGrade h k (X - Y) ≤ 4 * ε := by
  rw [equivariantFieldsInclusion_norm,Hamilton.piGrade_apply]
  refine (Finset.sum_le_sum (g := fun _ => ε) ?_).trans_eq (by simp)
  intro i _
  exact scalar_sub_bound h hj hz hε hn i (X.val i) (Y.val i) (hx i) (hy i)

theorem packField_bound (h : a < b) (hj : smoothCylinder a b J) (he : equivariant a b J)
    (hz : smoothCylinder a b Z) (hez : equivariant a b Z) (hε : 0 < ε)
    (hn : near a b k ε J Z) :
    equivariantFieldsGrade h k (packField h hj he - packField h hz hez) ≤ 4 * ε := by
  exact equivariantFields_bound h hj hz hε hn _ _
    (fun i _ => packField_eq h hj he i) (fun i _ => packField_eq h hz hez i)

theorem packTensor_bound (h : a < b) (hd : smoothCylinder a b D)
    (hi : invariantSymmetric a b D) (hz : flat a b D) (hε : 0 < ε)
    (hn : near a b k ε D 0) : flatTensorsGrade h k (packTensor h hd hi hz) ≤ 3 * ε := by
  rw [flatTensorsInclusion_norm,Hamilton.piGrade_apply]
  refine (Finset.sum_le_sum (g := fun _ => ε) ?_).trans_eq (by simp)
  intro i _
  have hL : ∀ y, ‖tensorEntry i y‖ ≤ ‖y‖ := fun y =>
    (norm_le_pi_norm (y (![0,0,1] i)) (![0,1,1] i)).trans (norm_le_pi_norm y _)
  have heq : EqOn (flatTensorsInclusion a b (packTensor h hd hi hz) i).val
      (tensorEntry i ∘ D) (strip a b) := fun _ hp => packTensor_eq h hd hi hz i hp
  refine Grading.upper.le ⟨hε.le,fun n hn' p hp => ?_⟩
  rw [iteratedFDerivWithin_congr heq hp n]
  refine (coordinate_bound h _ hL hd.1 hp n).trans ?_
  have hb := (hn n hn' p hp).le
  rw [show (0 : Plane → Tensor) = (fun _ => (0 : Tensor)) by rfl, iteratedFDerivWithin_zero_fun, Pi.zero_apply, sub_zero] at hb
  exact hb

end Manuscript.Relative
