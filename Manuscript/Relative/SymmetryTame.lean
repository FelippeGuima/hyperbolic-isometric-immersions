import Manuscript.Relative.Symmetry

/-! Reflection preserves each Cᵏ seminorm and each endpoint jet condition.
Averaging with the signed reflection gives tame linear projections. -/

noncomputable section
open Set
open scoped ContDiff
namespace Manuscript.Relative
open Hamilton

variable {a b : ℝ}

def reflectIsometry : Plane ≃ₗᵢ[ℝ] Plane where
  toFun := reflect
  invFun := reflect
  left_inv p := by simp [reflect]
  right_inv p := by simp [reflect]
  map_add' p q := by ext <;> simp [reflect, add_comm]
  map_smul' t p := by ext <;> simp [reflect]
  norm_map' p := by simp [reflect, Prod.norm_def]

theorem reflect_jet_norm (h : a < b) (f : Plane → ℝ) {p : Plane} (hp : p ∈ strip a b)
    (k : ℕ) : ‖iteratedFDerivWithin ℝ k (f ∘ reflect) (strip a b) p‖ =
    ‖iteratedFDerivWithin ℝ k f (strip a b) (reflect p)‖ :=
  reflectIsometry.norm_iteratedFDerivWithin_comp_right f (strip_uniqueDiff h)
    (show reflectIsometry p ∈ strip a b from hp) k

theorem scalar_reflect (f : scalars a b) : f.val ∘ reflect ∈ scalars a b := by
  refine mem_scalars.mpr ⟨⟨(scalar_smooth f).1.comp
    (show ContDiffOn ℝ ∞ reflect (strip a b) by unfold reflect; fun_prop)
    (fun _ h => h),?_⟩,fun p hp => scalar_zero f (reflect p) hp⟩
  intro p hp
  have ht := (scalar_smooth f).2 (p.1,-(p.2 + 2 * Real.pi)) hp
  dsimp only at ht
  rw [show -(p.2 + 2 * Real.pi) + 2 * Real.pi = -p.2 by ring] at ht
  exact ht.symm

theorem flat_reflect (h : a < b) (f : flatFields a b) :
    f.val ∘ reflect ∈ flatFields a b := by
  refine mem_flatFields.mpr ⟨scalar_reflect (flatInclusion a b f),?_⟩
  intro u hu θ k
  have hp : (u,θ) ∈ strip a b := by
    change u ∈ Icc a b
    rcases hu with rfl | rfl <;> exact ⟨by linarith,by linarith⟩
  apply norm_eq_zero.mp
  rw [reflect_jet_norm h _ hp]
  exact norm_eq_zero.mpr ((mem_flatFields.mp f.property).2 u hu (-θ) k)

section Projection
variable {S : Submodule ℝ (Plane → ℝ)} {n : ℕ} [NeZero n]
  (hs : ∀ f : S, f.val ∘ reflect ∈ S)

def pullReflection : S →ₗ[ℝ] S where
  toFun f := ⟨f.val ∘ reflect, hs f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pullReflection_bound (h : a < b) (g : Grading.OnSpace (strip a b) S) (k : ℕ) (f : S) :
    g.norm k (pullReflection hs f) ≤ g.norm k f := by
  obtain ⟨h₀,hb⟩ := g.bound k f
  refine Grading.upper.le ⟨h₀,fun i hi p hp => ?_⟩
  exact (reflect_jet_norm h f.val hp i).trans_le (hb i hi (reflect p) hp)

def parityAverage (i : Fin n) : S →ₗ[ℝ] S :=
  (1 / 2 : ℝ) • (LinearMap.id + (if i = 1 then -(pullReflection hs) else pullReflection hs))

theorem parityAverage_apply (i : Fin n) (f : S) (p : Plane) :
    (parityAverage hs i f).val p =
      (1/2) * (f.val p + if i = 1 then -f.val (reflect p) else f.val (reflect p)) := by
  unfold parityAverage
  split <;> rfl

def parityProject (a b : ℝ) (n : ℕ) [NeZero n] :
    (Fin n → S) →ₗ[ℝ] paritySpace a b S n where
  toFun f := ⟨fun i => parityAverage hs i (f i), by
    intro i p _
    rw [parityAverage_apply,parityAverage_apply,show reflect (reflect p) = p by simp [reflect]]
    split <;> ring⟩
  map_add' f g := Subtype.ext (funext fun i => map_add (parityAverage hs i) (f i) (g i))
  map_smul' t f := Subtype.ext (funext fun i => map_smul (parityAverage hs i) t (f i))

theorem parityProject_leftInverse (hz : ∀ (f : S) (p : Plane), p ∉ strip a b → f.val p = 0) :
    Function.LeftInverse (parityProject hs a b n) (paritySpace a b S n).subtype := by
  intro f
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext p
  change (parityAverage hs i (f.val i)).val p = _
  rw [parityAverage_apply]
  by_cases hp : p ∈ strip a b
  · rw [f.property i p hp]
    split <;> ring
  · rw [hz _ _ hp, hz _ (reflect p) hp]
    split <;> ring

theorem parityAverage_bound (h : a < b) (g : Grading.OnSpace (strip a b) S)
    (k : ℕ) (i : Fin n) (f : S) :
    g.norm k (parityAverage hs i f) ≤ g.norm k f := by
  have hb := pullReflection_bound hs h g k f
  have h₁ (v : S) (hv : g.norm k v ≤ g.norm k f) :
      g.norm k ((1 / 2 : ℝ) • (f + v)) ≤ g.norm k f := by
    rw [map_smul_eq_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith [map_add_le_add (g.norm k) f v]
  unfold parityAverage
  split
  · exact h₁ (-(pullReflection hs f)) (by rwa [map_neg_eq_map])
  · exact h₁ _ hb

include hs in
theorem parity_bare (h : a < b) (g : Grading.OnSpace (strip a b) S)
    (hz : ∀ (f : S) (p : Plane), p ∉ strip a b → f.val p = 0)
    (ht : BareTame.{0,0} g.norm) :
    BareTame.{0,0} (E := ↥(paritySpace a b S n)) (fun k => (piGrade (Fin n) g.norm k).comp (paritySpace a b S n).subtype) := by
  have hh := ht.pi (Fin n)
  refine hh.summand (fun f => hh.1 f.val) (paritySpace a b S n).subtype
    (parityProject hs a b n) (parityProject_leftInverse hs hz)
    ⟨0,0,fun _ _ => ⟨1,zero_lt_one,fun _ => by rw [one_mul]; exact le_rfl⟩⟩
    ⟨0,0,fun k _ => ⟨1,zero_lt_one,fun f => ?_⟩⟩
  rw [one_mul]
  exact Finset.sum_le_sum (s := Finset.univ) fun i _ => parityAverage_bound hs h g k i (f i)

end Projection

variable (h : a < b)
  (hT : ∀ L : ℝ, ∀ hL : 0 < L, BareTame.{0,0} (Torus.grading hL).norm)
include hT

theorem equivariantFields_bare : BareTame.{0,0} (E := ↥(equivariantFields a b)) (equivariantFieldsGrade h) :=
  parity_bare (n := 4) (S := scalars a b) scalar_reflect h (scalarGrading h) scalar_zero (scalar_bare h hT)

theorem flatEquivariant_bare : BareTame.{0,0} (E := ↥(flatEquivariant a b)) (flatEquivariantGrade h) :=
  parity_bare (n := 4) (S := flatFields a b) (flat_reflect h) h (flatGrading h)
    (fun f => scalar_zero (flatInclusion a b f)) (flat_bare h hT)

theorem flatTensors_bare : BareTame.{0,0} (E := ↥(flatTensors a b)) (flatTensorsGrade h) :=
  parity_bare (n := 3) (S := flatFields a b) (flat_reflect h) h (flatGrading h)
    (fun f => scalar_zero (flatInclusion a b f)) (flat_bare h hT)

end Manuscript.Relative
