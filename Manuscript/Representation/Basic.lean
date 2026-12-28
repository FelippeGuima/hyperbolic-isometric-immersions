import Manuscript.Substitution.Smooth
import Manuscript.Relative.Primitive

/-! A representation agrees with the given scalar formula on the strip
for parameters in the chosen set. It is smooth tame on the entire source
space. We carry a flag when we also require vanishing boundary jets. -/
noncomputable section
namespace Manuscript.Relative
open Set Hamilton
open scoped ContDiff
attribute [local instance high] scalar_top

variable {a b : ℝ} [UniformSpace ↥(scalars a b)]
  {E : Type} [AddCommGroup E] [Module ℝ E] [UniformSpace E]

structure Chart (a b : ℝ) (E : Type) [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [UniformSpace ↥(scalars a b)] where
  lt : a < b
  grade : ℕ → Seminorm ℝ E
  source : tameSpace.{0,0} grade
  target : tameSpace.{0,0} (scale lt)
  region : Set E

def Rep (C : Chart a b E) (f : E → Plane → ℝ) (P : Prop := False) : Prop :=
  ∃ L : E → scalars a b,
    (∀ n, SmoothTo n (fun k x => C.grade k x) (SGrade C.lt) univ L) ∧
    ∀ x ∈ C.region, EqOn (L x).val (f x) (strip a b) ∧ (P → flat a b (L x).val)

variable {C : Chart a b E} {f g : E → Plane → ℝ} {P : Prop}
namespace Rep

theorem simple {L : E → scalars a b}
    (hL : ∀ n, SmoothTo n (fun k x => C.grade k x) (SGrade C.lt) univ L)
    (he : ∀ x ∈ C.region, EqOn (L x).val (f x) (strip a b)) : Rep C f :=
  ⟨L,hL,fun x hx => ⟨he x hx,False.elim⟩⟩

theorem congr (h : Rep C f P) (he : ∀ x ∈ C.region, EqOn (f x) (g x) (strip a b)) :
    Rep C g P := by
  obtain ⟨L,hL,hl⟩ := h
  exact ⟨L,hL,fun x hx => ⟨(hl x hx).1.trans (he x hx),(hl x hx).2⟩⟩

theorem forget (h : Rep C f P) : Rep C f := by
  obtain ⟨L,hL,hl⟩ := h
  exact simple hL fun x hx => (hl x hx).1

theorem restrict (h : Rep C f P) {V : Set E} (hv : V ⊆ C.region) :
    Rep {C with region := V} f P := by
  obtain ⟨L,hL,hl⟩ := h
  exact ⟨L,hL,fun x hx => hl x (hv hx)⟩

theorem const (C : Chart a b E) (t : ℝ) : Rep C (fun _ _ => t) := by
  let z : scalars a b := ⟨zeroExtend a b (fun _ => t),
    zeroExtend_scalar ⟨contDiffOn_const,fun _ _ => rfl⟩⟩
  exact simple (L := fun _ => z) (fun n => SmoothTo.const n C.source.grading isOpen_univ z)
    fun _ _ _ hp => zeroExtend_eq (fun _ => t) hp

theorem zero (C : Chart a b E) (P : Prop) : Rep C (fun _ _ => 0) P :=
  ⟨fun _ => 0,fun n => SmoothTo.const n C.source.grading isOpen_univ 0,
    fun _ _ => ⟨fun _ _ => rfl,fun _ => (mem_flatFields.mp (flatFields a b).zero_mem).2⟩⟩

theorem add (hf : Rep C f P) (hg : Rep C g P) :
    Rep C (fun x p => f x p + g x p) P := by
  obtain ⟨L,hL,hl⟩ := hf
  obtain ⟨K,hK,hk⟩ := hg
  refine ⟨fun x => L x + K x,fun n => (hL n).add (hK n) C.source C.target,fun x hx =>
    ⟨fun _ hp => congrArg₂ (·+·) ((hl x hx).1 hp) ((hk x hx).1 hp),fun h => ?_⟩⟩
  exact (mem_flatFields.mp ((flatFields a b).add_mem
    (mem_flatFields.mpr ⟨(L x).property,(hl x hx).2 h⟩)
    (mem_flatFields.mpr ⟨(K x).property,(hk x hx).2 h⟩))).2

theorem sub (hf : Rep C f P) (hg : Rep C g P) :
    Rep C (fun x p => f x p - g x p) P := by
  obtain ⟨L,hL,hl⟩ := hf
  obtain ⟨K,hK,hk⟩ := hg
  refine ⟨fun x => L x - K x,fun n => (hL n).sub (hK n) C.source C.target,fun x hx =>
    ⟨fun _ hp => congrArg₂ (·-·) ((hl x hx).1 hp) ((hk x hx).1 hp),fun h => ?_⟩⟩
  exact (mem_flatFields.mp ((flatFields a b).sub_mem
    (mem_flatFields.mpr ⟨(L x).property,(hl x hx).2 h⟩)
    (mem_flatFields.mpr ⟨(K x).property,(hk x hx).2 h⟩))).2

theorem mul (hf : Rep C f P) (hg : Rep C g) :
    Rep C (fun x p => f x p * g x p) P := by
  obtain ⟨L,hL,hl⟩ := hf
  obtain ⟨K,hK,hk⟩ := hg
  refine ⟨fun x => product (L x) (K x),fun n =>
    via_square C.target (liftScalar_smoothTo C.target n square_smooth) C.source
      (hL n) (hK n),fun x hx =>
    ⟨fun _ hp => congrArg₂ (·*·) ((hl x hx).1 hp) ((hk x hx).1 hp),fun h => ?_⟩⟩
  exact flat_mul C.lt (scalar_smooth _) (scalar_smooth _) ((hl x hx).2 h)

theorem mulRight (hf : Rep C f) (hg : Rep C g P) :
    Rep C (fun x p => f x p * g x p) P :=
  (hg.mul hf).congr fun _ _ _ _ => mul_comm _ _

theorem comp (hf : Rep C f) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    Rep C (fun x p => ψ (f x p)) := by
  obtain ⟨L,hL,hl⟩ := hf
  refine simple (L := fun x => liftScalar hψ (L x)) (fun n =>
    (liftScalar_smoothTo C.target n hψ).comp (hL n) C.source C.target C.target
      (fun _ _ => trivial)) ?_
  intro x hx p hp
  rw [liftScalar_apply _ _ hp,(hl x hx).1 hp]

end Rep
end Manuscript.Relative
