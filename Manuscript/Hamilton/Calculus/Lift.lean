import Manuscript.Hamilton.Calculus.Pi

/-!
Smoothness with values in closed linear subspaces. When both gradings
are tame and the inclusion preserves the seminorms, completeness already
gives closedness of the image.
-/

noncomputable section
open Set Filter Topology
namespace Manuscript.Hamilton

universe u v w a b c

variable {E : Type u} [AddCommGroup E] [Module ℝ E]
  {F : Type v} [AddCommGroup F] [Module ℝ F]
  {G : Type w} [AddCommGroup G] [Module ℝ G]

section General
variable [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
  {p : ℕ → E → ℝ} {q : ℕ → F → ℝ} {r : ℕ → G → ℝ}
  {U : Set E} {f : E → F} {N : ℕ}

omit [AddCommGroup E] [Module ℝ E] in
theorem tameOn.lift (i : F →ₗ[ℝ] G) (hi : IsInducing i) (he : ∀ n y, q n y = r n (i y))
    (h : tameOn p r U (fun x => i (f x))) : tameOn p q U f := by
  refine ⟨hi.continuousOn_iff.mpr h.1, fun x hx => ?_⟩
  obtain ⟨W,hw,hs,d,b,hb⟩ := h.2 x hx
  refine ⟨W,hw,hs,d,b,fun n hn => ?_⟩
  obtain ⟨C,hC,hb'⟩ := hb n hn
  exact ⟨C,hC,fun y hy => by rw [he]; exact hb' y hy⟩

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

theorem SmoothTo.lift_closed (i : F →ₗ[ℝ] G) (hi : IsInducing i) (hc : IsClosed (range i))
    (he : ∀ n y, q n y = r n (i y))
    (h : SmoothTo N p r U (fun x => i (f x))) : SmoothTo N p q U f := by
  induction N generalizing E with
  | zero => exact smoothTo_zero.mpr (tameOn.lift i hi he h.tame)
  | succ n ih =>
    obtain ⟨ht,D,hd,hD⟩ := smoothTo_succ.mp h
    let d := fun z => Function.invFun i (D z)
    have hval (z : E × E) (hz : z.1 ∈ U) : i (d z) = D z := by
      apply Function.invFun_eq
      apply hc.mem_of_tendsto (hd z.1 hz z.2)
      filter_upwards with t
      exact ⟨t⁻¹ • (f (z.1 + t • z.2) - f z.1), by rw [map_smul, map_sub]⟩
    refine smoothTo_succ.mpr ⟨tameOn.lift i hi he ht,d,?_,ih (f := d)
      (hD.congr (fun z hz => hval z hz.1))⟩
    intro x hx v
    rw [hasVariation, hi.tendsto_nhds_iff, hval _ hx]
    simpa only [Function.comp_def, map_smul, map_sub] using hd x hx v

/-- A version for ordinary submodules with their induced topology. -/
theorem SmoothTo.submodule {S : Submodule ℝ F} (hc : IsClosed (S : Set F))
    {φ : E → S} (h : SmoothTo N p q U (fun x => (φ x : F))) :
    SmoothTo N p (fun n (y : S) => q n (y : F)) U φ := by
  apply SmoothTo.lift_closed S.subtype (IsInducing.subtypeVal (t := (S : Set F))) _ (fun _ _ => rfl) h
  change IsClosed (LinearMap.range S.subtype : Set F)
  rwa [Submodule.range_subtype]

end General

section Graded
variable [UniformSpace E] [UniformSpace F] [UniformSpace G]
  {p : ℕ → Seminorm ℝ E} {q : ℕ → Seminorm ℝ F} {r : ℕ → Seminorm ℝ G}
  {U : Set E} {f : E → F} {N : ℕ}

theorem tameSpace.uniformInducing (hf : tameSpace.{v,b} q) (hg : tameSpace.{w,c} r)
    (i : F →ₗ[ℝ] G) (he : ∀ n y, q n y = r n (i y)) : IsUniformInducing i := by
  letI := hf.2.1
  letI := hg.2.1
  have hq : q = SeminormFamily.comp r i := by
    ext n x
    exact he n x
  have hi : IsInducing i := by
    constructor
    rw [hf.2.2.2.2.1.topology_eq_withSeminorms, hq]
    obtain ⟨ht⟩ := i.withSeminorms_induced hg.2.2.2.2.1
    exact ht.symm
  constructor
  rw [uniformity_eq_comap_nhds_zero G, uniformity_eq_comap_nhds_zero F,
    hi.nhds_eq_comap, map_zero, Filter.comap_comap, Filter.comap_comap]
  simp only [Function.comp_def, map_sub]

theorem tameSpace.closed_range (hf : tameSpace.{v,b} q) (hg : tameSpace.{w,c} r)
    (i : F →ₗ[ℝ] G) (he : ∀ n y, q n y = r n (i y)) : IsClosed (range i) := by
  letI := hf.2.2.1
  letI := hg.1
  exact (hf.uniformInducing hg i he).isComplete_range.isClosed

/-- This form also applies to spaces realized with separate uniform structures. -/
theorem SmoothTo.lift (he : tameSpace.{u,a} p) (hf : tameSpace.{v,b} q)
    (hg : tameSpace.{w,c} r) (i : F →ₗ[ℝ] G) (hi : ∀ n y, q n y = r n (i y))
    (h : SmoothTo N (fun n x => p n x) (fun n y => r n y) U (fun x => i (f x))) :
    SmoothTo N (fun n x => p n x) (fun n y => q n y) U f := by
  letI := he.2.1
  letI := he.2.2.2.1
  exact SmoothTo.lift_closed i (hf.uniformInducing hg i hi).isInducing
    (hf.closed_range hg i hi) hi h

end Graded
end Manuscript.Hamilton
