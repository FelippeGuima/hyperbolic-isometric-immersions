import Manuscript.Representation.Basic

/-! The two differential operations in the inverse formula. -/
noncomputable section
namespace Manuscript.Relative
open Set Hamilton
open scoped ContDiff
attribute [local instance high] scalar_top

variable {a b : ℝ} [UniformSpace ↥(scalars a b)]
  {E : Type} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
variable {C : Chart a b E} {f g : E → Plane → ℝ} {P : Prop}
namespace Rep

theorem diff (hf : Rep C f P) (v : Plane)
    (hd : ∀ x ∈ C.region, ∀ p ∈ strip a b, DifferentiableAt ℝ (f x) p) :
    Rep C (fun x p => fderiv ℝ (f x) p v) P := by
  obtain ⟨L,hL,hl⟩ := hf
  have h (n : ℕ) := SmoothTo.linear n C.target C.target («partial» C.lt v)
    ⟨1,0,fun k _ => ⟨‖v‖+1,by positivity,fun F => (partial_bound C.lt v k F).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (apply_nonneg _ _))⟩⟩ isOpen_univ
  refine ⟨fun x => «partial» C.lt v (L x),fun n => (h n).comp (hL n) C.source C.target C.target
      (fun _ _ => trivial),fun x hx => ⟨?_,fun h =>
      (mem_flatFields.mp (partial_flat C.lt v _ ((hl x hx).2 h))).2⟩⟩
  intro p hp
  rw [partial_apply _ _ _ hp, fderivWithin_congr (hl x hx).1 ((hl x hx).1 hp),
    (hd x hx p hp).fderivWithin (strip_uniqueDiff C.lt p hp)]

theorem prim (hf : Rep C f P)
    (ho : ∀ x ∈ C.region, ∀ p ∈ strip a b, f x (reflect p) = -f x p) :
    Rep C (fun x => HyperbolicSpace.Annulus.angularPrimitive (f x)) P := by
  obtain ⟨L,hL,hl⟩ := hf
  have h (n : ℕ) := SmoothTo.linear n C.target C.target (primitive C.lt)
    ⟨0,0,fun k _ => ⟨2*Real.pi+k,by positivity,primitive_bound C.lt k⟩⟩ isOpen_univ
  refine ⟨fun x => primitive C.lt (L x),fun n => (h n).comp (hL n) C.source C.target C.target
      (fun _ _ => trivial),fun x hx => ⟨?_,fun h =>
      (mem_flatFields.mp (primitive_flat C.lt _ ((hl x hx).2 h))).2⟩⟩
  intro p hp
  have hodd (q : Plane) (hq : q ∈ strip a b) : (L x).val (reflect q) = -(L x).val q := by
    rw [(hl x hx).1 (show reflect q ∈ strip a b from hq),(hl x hx).1 hq,ho x hx q hq]
  rw [primitive_apply C.lt (L x) hodd hp]
  exact intervalIntegral.integral_congr fun t _ => (hl x hx).1 (show (p.1,t) ∈ strip a b from hp)

theorem exp (hf : Rep C f) : Rep C (fun x p => Real.exp (f x p)) :=
  hf.comp Real.contDiff_exp

theorem angular (hf : Rep C f P) (hg : Rep C g)
    (ho : ∀ x ∈ C.region, ∀ p ∈ strip a b, f x (reflect p) = -f x p)
    (ho' : ∀ x ∈ C.region, ∀ p ∈ strip a b, g x (reflect p) = -g x p) :
    Rep C (fun x => HyperbolicSpace.Annulus.angularSolve (g x) (f x)) P := by
  have hI := hg.prim ho'
  have he (x : E) (hx : x ∈ C.region) (p : Plane) (hp : p ∈ strip a b) :
      HyperbolicSpace.Annulus.angularPrimitive (g x) (reflect p) =
      HyperbolicSpace.Annulus.angularPrimitive (g x) p := by
    obtain ⟨L,_,hl⟩ := hg
    have hodd (q : Plane) (hq : q ∈ strip a b) : (L x).val (reflect q) = -(L x).val q := by
      rw [(hl x hx).1 (show reflect q ∈ strip a b from hq),(hl x hx).1 hq,ho' x hx q hq]
    have eq (q : Plane) (hq : q ∈ strip a b) :
        HyperbolicSpace.Annulus.angularPrimitive (g x) q = (primitive C.lt (L x)).val q := by
      rw [primitive_apply C.lt (L x) hodd hq,HyperbolicSpace.Annulus.angularPrimitive]
      exact intervalIntegral.integral_congr fun t _ => ((hl x hx).1
        (show (q.1,t) ∈ strip a b from hq)).symm
    rw [eq _ (show reflect p ∈ strip a b from hp),eq p hp,primitive_even C.lt _ hp]
  exact (hI.comp (Real.contDiff_exp.comp contDiff_id.neg)).mulRight
    ((hI.exp.mulRight hf).prim (fun x hx p hp => by rw [he x hx p hp,ho x hx p hp,mul_neg]))

end Rep
end Manuscript.Relative
