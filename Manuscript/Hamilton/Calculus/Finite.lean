import Manuscript.Hamilton.Calculus.Chain

/-! Finite recursive smoothness with joint tameness at every derivative. -/

noncomputable section
open Set Filter Topology
namespace Manuscript.Hamilton

universe u v w

def SmoothTo (N : ℕ) {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {F : Type v} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (p : ℕ → E → ℝ) (q : ℕ → F → ℝ) (U : Set E) (φ : E → F) : Prop :=
  match N with
  | 0 => tameOn p q U φ
  | n+1 => tameOn p q U φ ∧ ∃ D : E × E → F,
      (∀ x ∈ U, ∀ h, hasVariation φ x h (D (x,h))) ∧
      SmoothTo n (pairGrade p p) q (U ×ˢ univ) D

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {F : Type v} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  {G : Type w} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
  {p : ℕ → E → ℝ} {q : ℕ → F → ℝ} {r : ℕ → G → ℝ}
  {U W : Set E} {V : Set F} {f f' : E → F} {g : E → G} {N : ℕ}

theorem smoothTo_zero : SmoothTo 0 p q U f ↔ tameOn p q U f := by rw [SmoothTo]

theorem smoothTo_succ : SmoothTo (N+1) p q U f ↔ tameOn p q U f ∧ ∃ D : E × E → F,
    (∀ x ∈ U, ∀ h, hasVariation f x h (D (x,h))) ∧
    SmoothTo N (pairGrade p p) q (U ×ˢ univ) D := by rw [SmoothTo]

theorem SmoothTo.tame (hf : SmoothTo N p q U f) : tameOn p q U f := by
  cases N with
  | zero => exact smoothTo_zero.mp hf
  | succ n => exact (smoothTo_succ.mp hf).1

theorem SmoothTo.down (hf : SmoothTo (N+1) p q U f) : SmoothTo N p q U f := by
  induction N generalizing E with
  | zero => exact smoothTo_zero.mpr hf.tame
  | succ n ih =>
    obtain ⟨ht,D,hd,hD⟩ := smoothTo_succ.mp hf
    exact smoothTo_succ.mpr ⟨ht,D,hd,ih hD⟩

theorem SmoothTo.mono (hf : SmoothTo N p q U f) (ho : IsOpen W) (hs : W ⊆ U) :
    SmoothTo N p q W f := by
  induction N generalizing E with
  | zero => exact smoothTo_zero.mpr (hf.tame.mono ho hs)
  | succ n ih =>
    obtain ⟨ht,D,hd,hD⟩ := smoothTo_succ.mp hf
    exact smoothTo_succ.mpr ⟨ht.mono ho hs, D, fun x hx => hd x (hs hx),
      ih hD (ho.prod isOpen_univ) (Set.prod_mono hs Subset.rfl)⟩

theorem SmoothTo.congr [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (hf : SmoothTo N p q U f) (he : EqOn f' f U) : SmoothTo N p q U f' := by
  cases N with
  | zero => exact smoothTo_zero.mpr (hf.tame.congr he)
  | succ n =>
    obtain ⟨ht,D,hd,hD⟩ := smoothTo_succ.mp hf
    exact smoothTo_succ.mpr ⟨ht.congr he, D, fun x hx v =>
      (hd x hx v).congr (eventually_of_mem (ht.isOpen.mem_nhds hx) (fun _ hy => he hy)), hD⟩

theorem SmoothTo.prodMk (hf : SmoothTo N p q U f) (hg : SmoothTo N p r U g)
    (hp : IsGrading p) : SmoothTo N p (pairGrade q r) U (fun x => (f x,g x)) := by
  induction N generalizing E with
  | zero => exact smoothTo_zero.mpr (hf.tame.prodMk hg.tame hp)
  | succ n ih =>
    obtain ⟨ht,D,hd,hD⟩ := smoothTo_succ.mp hf
    obtain ⟨ht',D',hd',hD'⟩ := smoothTo_succ.mp hg
    exact smoothTo_succ.mpr ⟨ht.prodMk ht' hp, fun z => (D z,D' z),
      fun x hx v => (hd x hx v).prodMk (hd' x hx v), ih hD hD' (hp.pair hp)⟩

theorem SmoothTo.const (n : ℕ) (hp : IsGrading p) (ho : IsOpen U) (a : F) :
    SmoothTo n p q U (fun _ => a) := by
  induction n generalizing E a with
  | zero => exact smoothTo_zero.mpr (tameOn_const hp ho a)
  | succ n ih =>
    exact smoothTo_succ.mpr ⟨tameOn_const hp ho a, fun _ => 0,
      fun x _ h => hasVariation_const x h a, ih (hp.pair hp) (ho.prod isOpen_univ) 0⟩

/-- Linear maps with the tame bound only need continuity at order zero. -/
theorem SmoothTo.of_linear (n : ℕ) (hp : IsGrading p) (L : E →ₗ[ℝ] F)
    (hc : Continuous L) (hb : ∃ d b : ℕ, ∀ n ≥ b, ∃ C > (0:ℝ), ∀ x,
      q n (L x) ≤ C * p (n+d) x) (ho : IsOpen U) :
    SmoothTo n p q U L := by
  induction n generalizing E with
  | zero => exact smoothTo_zero.mpr (tameOn_bound ho hc hb)
  | succ n ih =>
    refine smoothTo_succ.mpr ⟨tameOn_bound ho hc hb, L.comp (LinearMap.snd ℝ E E),
      fun x _ h => hasVariation_linear L x h, ih (hp.pair hp) _ (hc.comp continuous_snd)
        ?_ (ho.prod isOpen_univ)⟩
    obtain ⟨d,b,hb⟩ := hb
    refine ⟨d,b,fun k hk => ?_⟩
    obtain ⟨C,hc,hC⟩ := hb k hk
    exact ⟨C,hc,fun x => (hC x.2).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (hp.nonneg _ _)) hc.le)⟩

theorem SmoothTo.precomp_linear {g : F → G} (hg : SmoothTo N q r V g)
    (hp : IsGrading p) (L : E →ₗ[ℝ] F) (hc : Continuous L)
    (hb : ∃ d b : ℕ, ∀ n ≥ b, ∃ C > (0:ℝ), ∀ x, q n (L x) ≤ C * p (n+d) x)
    (ho : IsOpen U) (hm : MapsTo L U V) :
    SmoothTo N p r U (fun x => g (L x)) := by
  induction N generalizing E F with
  | zero => exact smoothTo_zero.mpr (hg.tame.comp (tameOn_bound ho hc hb) hp hm)
  | succ n ih =>
    obtain ⟨ht,D,hd,hD⟩ := smoothTo_succ.mp hg
    refine smoothTo_succ.mpr ⟨ht.comp (tameOn_bound ho hc hb) hp hm,
      fun z => D (L z.1, L z.2), ?_, ?_⟩
    · intro x hx h
      unfold hasVariation
      simp only [map_add, map_smul]
      exact hd _ (hm hx) _
    · apply ih hD (hp.pair hp) (L.prodMap L)
        ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd)) _ (ho.prod isOpen_univ)
        (fun _ hx => ⟨hm hx.1,trivial⟩)
      obtain ⟨d,b,hb⟩ := hb
      refine ⟨d,b,fun k hk => ?_⟩
      obtain ⟨C,hc,hC⟩ := hb k hk
      refine ⟨C,hc,fun x => ?_⟩
      rw [pairGrade, pairGrade, mul_add]
      exact add_le_add (hC _) (hC _)

theorem SmoothTo.fst (hf : SmoothTo N p q U f) (hp : IsGrading p) :
    SmoothTo N (pairGrade p p) q (U ×ˢ univ) (fun x => f x.1) :=
  hf.precomp_linear (hp.pair hp) (LinearMap.fst ℝ E E) continuous_fst
    ⟨0,0,fun n _ => ⟨1,one_pos, fun x => by
      rw [one_mul, Nat.add_zero]
      exact le_add_of_nonneg_right (hp.nonneg n x.2)⟩⟩
    (hf.tame.isOpen.prod isOpen_univ) (fun _ hx => hx.1)

end Manuscript.Hamilton
