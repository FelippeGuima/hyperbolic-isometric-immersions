import Manuscript.Substitution.Variation
import Manuscript.Hamilton.Calculus.FromFinite

/-! The usual pointwise substitution maps are smooth tame. Polarization
at the preceding differentiability order handles the product in the
differential, without assuming any calculus on spaces of functions. -/
noncomputable section
namespace Manuscript.Relative
open Set Hamilton
open scoped ContDiff
attribute [local instance high] scalar_top

variable {a b : ℝ} {hab : a < b}
  [UniformSpace ↥(scalars a b)] {N : ℕ}

abbrev SGrade (h : a < b) (n : ℕ) (f : scalars a b) := scale h n f

theorem square_smooth : ContDiff ℝ ∞ (fun t : ℝ => t * t) := contDiff_id.mul contDiff_id

theorem via_square (he : tameSpace.{0,0} (scale hab))
    (hs : SmoothTo N (SGrade hab) (SGrade hab) univ (liftScalar square_smooth))
    {E : Type} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    {p : ℕ → Seminorm ℝ E} {U : Set E} {f g : E → scalars a b}
    (hp : tameSpace.{0,0} p)
    (hf : SmoothTo N (fun n x => p n x) (SGrade hab) U f)
    (hg : SmoothTo N (fun n x => p n x) (SGrade hab) U g) :
    SmoothTo N (fun n x => p n x) (SGrade hab) U (fun x => product (f x) (g x)) := by
  haveI := hp.2.1
  haveI := hp.2.2.2.1
  have h₁ := hs.comp (hf.add hg hp he) hp he he (fun _ _ => trivial)
  have h₂ := hs.comp (hf.sub hg hp he) hp he he (fun _ _ => trivial)
  refine ((h₁.sub h₂ hp he).const_smul hp he (1/4)).congr ?_
  intro x _
  apply scalar_ext
  intro z hz
  change (f x).val z * (g x).val z = (1/4:ℝ) *
    ((liftScalar square_smooth (f x + g x)).val z - (liftScalar square_smooth (f x - g x)).val z)
  rw [liftScalar_apply _ _ hz,liftScalar_apply _ _ hz]
  change (f x).val z * (g x).val z = 1/4 *
    (((f x).val z + (g x).val z)*((f x).val z + (g x).val z) -
     ((f x).val z - (g x).val z)*((f x).val z - (g x).val z))
  ring

theorem liftScalar_smoothTo (he : tameSpace.{0,0} (scale hab)) (n : ℕ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    SmoothTo n (SGrade hab) (SGrade hab) univ (liftScalar hψ) := by
  induction n generalizing ψ with
  | zero => exact smoothTo_zero.mpr (liftScalar_tame he hψ)
  | succ n ih =>
    refine smoothTo_succ.mpr ⟨liftScalar_tame he hψ,
      fun x => product (liftScalar (scalar_deriv hψ) x.1) x.2,
      fun x _ h => liftScalar_variation he hψ x h,?_⟩
    apply via_square he (ih square_smooth) (he.prod he)
    · exact (ih (scalar_deriv hψ)).fst he.grading
    · exact SmoothTo.linear n (he.prod he) he (LinearMap.snd ℝ _ _)
        ⟨0,0,fun k _ => ⟨1,one_pos, fun x => by
          rw [one_mul,Nat.add_zero]
          exact le_add_of_nonneg_left (apply_nonneg _ _)⟩⟩ (isOpen_univ.prod isOpen_univ)

theorem liftScalar_smooth (he : tameSpace.{0,0} (scale hab))
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    smoothTameOn (SGrade hab) (SGrade hab) univ (liftScalar hψ) :=
  smoothTameOn_of_smoothTo he he fun n => liftScalar_smoothTo he n hψ

end Manuscript.Relative
