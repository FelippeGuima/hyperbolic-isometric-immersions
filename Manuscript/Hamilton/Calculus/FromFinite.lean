import Manuscript.Hamilton.Calculus.Operations

/-!
Pass from all finite orders to Hamilton's specified joint derivatives.
Freeze the old directions and differentiate only the base point. Uniqueness
makes the chosen derivative independent of the finite order used to get it.
-/

noncomputable section
open Set Filter Topology
namespace Manuscript.Hamilton

universe u v a b

variable {E : Type u} [AddCommGroup E] [Module ℝ E]
  {F : Type v} [AddCommGroup F] [Module ℝ F]

section Choice
variable [TopologicalSpace F]

def variationValue (f : E → F) (z : E × E) : F :=
  Classical.epsilon (fun y => hasVariation f z.1 z.2 y)

theorem hasVariation.value [T2Space F] {f : E → F} {x h : E} {v : F}
    (hv : hasVariation f x h v) : variationValue f (x,h) = v :=
  (Classical.epsilon_spec (show ∃ y, hasVariation f x h y from ⟨v,hv⟩)).unique hv

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [T2Space F] {p : ℕ → E → ℝ} {q : ℕ → F → ℝ} {U : Set E} {f : E → F} {N : ℕ}

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
theorem SmoothTo.deriv (hf : SmoothTo (N+1) p q U f) :
    ∀ x ∈ U, ∀ h, hasVariation f x h (variationValue f (x,h)) := by
  obtain ⟨_,D,hd,_⟩ := smoothTo_succ.mp hf
  intro x hx h
  rw [(hd x hx h).value]
  exact hd x hx h

theorem SmoothTo.derivative (hf : SmoothTo (N+1) p q U f) :
    SmoothTo N (pairGrade p p) q (U ×ˢ univ) (variationValue f) := by
  obtain ⟨_,D,hd,hD⟩ := smoothTo_succ.mp hf
  exact hD.congr fun z hz => (hd z.1 hz.1 z.2).value

end Choice

private abbrev Jets (E : Type u) (m : ℕ) := E × (Fin m → E)

private def insertBase (E : Type u) [AddCommGroup E] [Module ℝ E] (m : ℕ) :
    Jets E (m+1) →ₗ[ℝ] Jets E m × Jets E m where
  toFun z := ((z.1, fun j => z.2 j.succ), (z.2 0, 0))
  map_add' := by intros; simp; rfl
  map_smul' := by intros; simp; rfl

private def tower [TopologicalSpace F] (f : E → F) : (m : ℕ) → Jets E m → F
  | 0 => fun z => f z.1
  | m+1 => fun z => variationValue (tower f m) (insertBase E m z)

section Tower
variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [TopologicalSpace F] [T2Space F]
    {p : ℕ → Seminorm ℝ E} {q : ℕ → F → ℝ} {U : Set E} {f : E → F}

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
private theorem insertBase_bound (p : ℕ → Seminorm ℝ E) (m n : ℕ) (z : Jets E (m+1)) :
    pairGrade (jetGrade (fun i x => p i x) m) (jetGrade (fun i x => p i x) m) n
      (insertBase E m z) = jetGrade (fun i x => p i x) (m+1) n z := by
  simp only [insertBase, LinearMap.coe_mk, AddHom.coe_mk, pairGrade, jetGrade,
    Pi.zero_apply, map_zero, Finset.sum_const_zero, add_zero]
  rw [Fin.sum_univ_succ]
  abel

private theorem tower_smooth (hp : IsGrading (fun n x => p n x))
    (hf : ∀ N, SmoothTo N (fun n x => p n x) q U f) (m N : ℕ) :
    SmoothTo N (jetGrade (fun n x => p n x) m) q (U ×ˢ univ) (tower f m) := by
  have ho := (hf 0).tame.isOpen
  induction m generalizing N with
  | zero =>
    refine (hf N).precomp_linear (hp.jet 0) (LinearMap.fst ℝ E (Fin 0 → E))
      continuous_fst ⟨0, 0, fun n _ => ⟨1, one_pos, fun z => ?_⟩⟩
      (ho.prod isOpen_univ) (fun _ hz => hz.1)
    simp [jetGrade]
  | succ m ih =>
    refine (ih (N+1)).derivative.precomp_linear (hp.jet (m+1)) (insertBase E m)
      ?_ ⟨0,0,fun n _ => ⟨1,one_pos, fun z => ?_⟩⟩ (ho.prod isOpen_univ)
      (fun _ hz => ⟨⟨hz.1,trivial⟩,trivial⟩)
    · change Continuous (fun z : Jets E (m+1) => ((z.1, fun j : Fin m => z.2 j.succ),
        (z.2 0, (0 : Fin m → E))))
      fun_prop
    · rw [insertBase_bound, one_mul]; exact le_rfl

theorem smoothTameOn_of_all_orders (hp : IsGrading (fun n x => p n x))
    (hf : ∀ N, SmoothTo N (fun n x => p n x) q U f) :
    smoothTameOn (fun n x => p n x) q U f := by
  refine ⟨(hf 0).tame.isOpen, fun m x v => tower f m (x,v), fun _ _ _ => rfl, ?_,
    fun m => (tower_smooth hp hf m 0).tame⟩
  intro m x hx v h
  have hd := (tower_smooth hp hf m 1).deriv (x,v) ⟨hx,trivial⟩ (h,0)
  have he : insertBase E m (x, Fin.cons h v) = ((x,v),(h,0)) := by
    simp [insertBase]
  change hasVariation (fun y => tower f m (y,v)) x h (tower f (m+1) (x, Fin.cons h v))
  simp only [tower, he]
  unfold hasVariation at hd ⊢
  simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero] using hd

end Tower

theorem smoothTameOn_of_smoothTo [UniformSpace E] [UniformSpace F]
    {p : ℕ → Seminorm ℝ E} {q : ℕ → Seminorm ℝ F} {U : Set E} {f : E → F}
    (he : tameSpace.{u,a} p) (hf : tameSpace.{v,b} q)
    (h : ∀ N, SmoothTo N (fun n x => p n x) (fun n x => q n x) U f) :
    smoothTameOn (fun n x => p n x) (fun n x => q n x) U f := by
  letI := he.2.1
  letI := he.2.2.2.1
  letI := hf.1
  exact smoothTameOn_of_all_orders he.grading h

end Manuscript.Hamilton
