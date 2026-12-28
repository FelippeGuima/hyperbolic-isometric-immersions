import Manuscript.Hamilton.Data
import Review.ExtraEight

/-!
Comparison of the two Hamilton statements. The public formulation allows
each Banach witness to live in an arbitrary universe. The independent
formulation uses the universe of its corresponding Fréchet space.
The equivalence below specializes only these two witness levels.
-/

noncomputable section
open Set Filter Topology

namespace Manuscript.Hamilton
universe u v

namespace EightComparison

section Spaces

variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {E : Type u} [AddCommGroup E] [Module ℝ E]

theorem fast_iff {x : ℕ → B} : fast x ↔ x ∈ IndependentEight.Hamilton.rapidSequences B :=
  Iff.rfl

theorem weight_eq (n : ℕ) (x : IndependentEight.Hamilton.rapidSequences B) :
    weight n x.val = IndependentEight.Hamilton.rapidGrade n x := rfl

/-- A map linear on fast sequences restricts to a genuine linear map. -/
def restrict (r : (ℕ → B) → E)
    (h : ∀ x y, fast x → fast y → ∀ c : ℝ, r (c • x + y) = c • r x + r y) :
    IndependentEight.Hamilton.rapidSequences B →ₗ[ℝ] E where
  toFun x := r x.val
  map_add' x y := by
    simpa using h _ _ (fast_iff.mpr x.property) (fast_iff.mpr y.property) 1
  map_smul' c x := by
    have h0 : fast (0 : ℕ → B) := fast_iff.mpr (Submodule.zero_mem _)
    have hr : r 0 = 0 := by
      simpa using (h 0 0 h0 h0 1).symm
    simpa [hr] using h _ 0 (fast_iff.mpr x.property) h0 c

open Classical in
def totalize (r : IndependentEight.Hamilton.rapidSequences B →ₗ[ℝ] E) (x : ℕ → B) : E :=
  if h : fast x then r ⟨x,fast_iff.mp h⟩ else 0

theorem totalize_apply (r : IndependentEight.Hamilton.rapidSequences B →ₗ[ℝ] E)
    {x : ℕ → B} (hx : fast x) : totalize r x = r ⟨x,fast_iff.mp hx⟩ :=
  dif_pos hx

/-- Both maps and all constants of the tame linear retraction are
preserved. Values on non-fast sequences play no role. -/
theorem tameSpace_iff [UniformSpace E] {p : ℕ → Seminorm ℝ E} :
    tameSpace.{u,u} p ↔ T2Space E ∧ IsUniformAddGroup E ∧ CompleteSpace E ∧
      ContinuousSMul ℝ E ∧ IndependentEight.Hamilton.tameFrechet p := by
  constructor
  · rintro ⟨ht,hu,hc,hs,hp,hm,B,_,_,_,i,r,hf,hl,hr,hi,⟨d,b,hb⟩⟩
    let j := LinearMap.codRestrict (IndependentEight.Hamilton.rapidSequences B) i
      (fun x => fast_iff.mp (hf x))
    refine ⟨ht,hu,hc,hs,hp,?_,B,inferInstance,inferInstance,inferInstance,j,restrict r hr,
      fun x => hl x,hi,d,b,?_⟩
    · exact fun _ _ h => Seminorm.le_def.mpr (fun x => hm x h)
    · intro n hn
      obtain ⟨C,hC,h⟩ := hb n hn
      exact ⟨C,hC,fun x => h x.val (fast_iff.mpr x.property)⟩
  · rintro ⟨ht,hu,hc,hs,hp,hm,B,_,_,_,i,r,hl,hi,⟨d,b,hb⟩⟩
    let j := (IndependentEight.Hamilton.rapidSequences B).subtype.comp i
    refine ⟨ht,hu,hc,hs,hp,?_,B,inferInstance,inferInstance,inferInstance,j,totalize r,
      fun x => fast_iff.mpr (i x).property,?_,?_,hi,d,b,?_⟩
    · exact fun x _ _ h => Seminorm.le_def.mp (hm h) x
    · intro x
      rw [totalize_apply r (show fast (j x) from fast_iff.mpr (i x).property)]
      exact hl x
    · intro x y hx hy c
      let X : IndependentEight.Hamilton.rapidSequences B := ⟨x,fast_iff.mp hx⟩
      let Y : IndependentEight.Hamilton.rapidSequences B := ⟨y,fast_iff.mp hy⟩
      have hz : fast (c • x + y) := fast_iff.mpr (c • X + Y).property
      rw [totalize_apply r hz,totalize_apply r hx,totalize_apply r hy]
      change r (c • X + Y) = c • r X + r Y
      rw [map_add,map_smul]
    · intro n hn
      obtain ⟨C,hC,h⟩ := hb n hn
      refine ⟨C,hC,?_⟩
      intro x hx
      rw [totalize_apply r hx]
      exact h ⟨x,fast_iff.mp hx⟩

end Spaces

section Calculus

variable {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  {p : ℕ → E → ℝ} {q : ℕ → F → ℝ} {U : Set E} {f g : E → F}

omit [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] in
theorem prod_eq (S : Set E) (Y : Type v) :
    S ×ˢ (univ : Set Y) = {z : E × Y | z.1 ∈ S} := by
  ext z
  simp

/-- Repackage the same derivative family using product arguments.
Off-domain values of f and g may differ. -/
theorem smooth_iff (ho : IsOpen U) (he : EqOn f g U) :
    smoothTameOn p q U f ↔ IndependentEight.Hamilton.smoothTameOn p q U g := by
  constructor
  · rintro ⟨_,D,h0,hd,ht⟩
    refine ⟨fun m => Function.uncurry (D m),fun x hx v => (h0 x hx v).trans (he hx),?_,?_⟩
    · intro m x hx v
      have h := hd m x hx (Fin.tail v) (v 0)
      rw [Fin.cons_self_tail] at h
      exact h
    · intro m
      have h := ht m
      rw [prod_eq] at h
      exact h
  · rintro ⟨D,h0,hd,ht⟩
    refine ⟨ho,fun m x v => D m (x,v),fun x hx v => (h0 x hx v).trans (he hx).symm,?_,?_⟩
    · intro m x hx v w
      have h := hd m x hx (Fin.cons w v)
      simpa only [Fin.cons_zero, Fin.cons_succ] using h
    · intro m
      rw [prod_eq]
      exact ht m

/-- The unbundled family is linear on W. Bundle each fiber there and
choose the zero linear map elsewhere. Smoothness only uses values on W. -/
theorem inverse_iff {x : E} :
    (∃ (W : Set E) (R : E × F → E), IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      smoothTameOn (fun n t => p n t.1 + q n t.2) p (W ×ˢ univ) R ∧
      ∀ y ∈ W, IsLinearMap ℝ (fun d => R (y,d)) ∧ ∀ d, hasVariation f y (R (y,d)) d) ↔
    IndependentEight.Hamilton.localRightInverse p q U f x := by
  classical
  constructor
  · rintro ⟨W,R,ho,hx,hs,ht,hr⟩
    let L : E → F →ₗ[ℝ] E := fun y =>
      if hy : y ∈ W then IsLinearMap.mk' (fun d => R (y,d)) (hr y hy).1 else 0
    have he (y : E) (hy : y ∈ W) (d : F) : L y d = R (y,d) := by
      dsimp only [L]
      rw [dif_pos hy]
      rfl
    refine ⟨W,ho,hx,hs,L,?_,?_⟩
    · rw [← prod_eq W F]
      exact (smooth_iff (ho.prod isOpen_univ)
        (show EqOn R (fun z => L z.1 z.2) (W ×ˢ univ) from
          fun _ hz => (he _ hz.1 _).symm)).mp ht
    · intro y hy d
      rw [he y hy]
      exact (hr y hy).2 d
  · rintro ⟨W,ho,hx,hs,L,ht,hr⟩
    refine ⟨W,fun z => L z.1 z.2,ho,hx,hs,?_,fun y hy => ⟨(L y).isLinear,hr y hy⟩⟩
    rw [← prod_eq W F] at ht
    exact (smooth_iff (ho.prod isOpen_univ) (fun _ _ => rfl)).mpr ht

end Calculus

end EightComparison

open EightComparison

theorem theorem81_agrees :
    metricSubmersion.{u,v,u,v} ↔ IndependentEight.Hamilton.theorem81.{u,v} := by
  constructor
  · intro H E F _ _ _ _ _ _ _ _ _ _ _ _ _ _ p q hp hq U Φ x ho hx ht hr
    exact H E F p q
      (tameSpace_iff.mpr ⟨inferInstance,inferInstance,inferInstance,inferInstance,hp⟩)
      (tameSpace_iff.mpr ⟨inferInstance,inferInstance,inferInstance,inferInstance,hq⟩)
      U Φ x ho hx ((smooth_iff ho (fun _ _ => rfl)).mpr ht) (inverse_iff.mpr hr)
  · intro H E _ _ _ F _ _ _ p q hp hq U Φ x ho hx ht hr
    obtain ⟨tE,uE,cE,sE,hE⟩ := tameSpace_iff.mp hp
    obtain ⟨tF,uF,cF,sF,hF⟩ := tameSpace_iff.mp hq
    exact H E F p q hE hF U Φ x ho hx ((smooth_iff ho (fun _ _ => rfl)).mp ht) (inverse_iff.mp hr)

end Manuscript.Hamilton
