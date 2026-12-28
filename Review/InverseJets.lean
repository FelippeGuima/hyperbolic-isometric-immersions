import HyperbolicPlane.JetAlgebra
import HyperbolicPlane.JetRealization

/-! A right inverse on globally smooth fields is a right inverse on smooth
germs. Only finite jets are realized, so the argument needs no extension
assumption for functions smooth to each order at a single point. -/

noncomputable section
open scoped ContDiff
open HyperbolicPlane HyperbolicPlane.JetAlgebra HyperbolicPlane.JetRealization
namespace Manuscript.InverseReview

variable {q j : ℕ} {f : Surface} {h : Tensor} {p : Plane}

def regular (R : RationalOperator q j) (f : Surface) (p : Plane) : Prop :=
  ∀ s k i, value (R.den s k i) f p ≠ 0

def entry (R : RationalOperator q j) (i : Fin 4) (s : Multi q) (k : Fin 3) : Term q j :=
  ⟨s,k,⟨R.num s k i,R.den s k i⟩⟩

/-- Each partial of the output uses multidegrees at most q+1 and j+1. -/
theorem partial_run (R : RationalOperator q j) (hf : ContDiffAt ℝ ∞ f p)
    (hh : ContDiffAt ℝ ∞ h p) (hd : regular R f p) (d : Fin 2) (i : Fin 4) :
    partialD d (R.run f h) p i =
      ∑ s : Multi q, ∑ k : Fin 3,
        (((entry R i s k).differentiate d).1.run f h p +
        ((entry R i s k).differentiate d).2.run f h p) := by
  let T := fun l s k => (entry R l s k).run f h
  let A := fun l s x => ∑ k : Fin 3, T l s k x
  let B := fun l x => ∑ s : Multi q, A l s x
  have ht (l s k) : DifferentiableAt ℝ (T l s k) p := by
    exact (((entry R l s k).coeff.smooth_run hf (hd s k l)).mul
      (smooth_mixed (contDiffAt_pi.mp hh k) s.val.1.val s.val.2.val)).differentiableAt (by simp)
  have ha (l s) : DifferentiableAt ℝ (A l s) p :=
    DifferentiableAt.fun_sum fun k _ => ht l s k
  have hb (l) : DifferentiableAt ℝ (B l) p :=
    DifferentiableAt.fun_sum fun s _ => ha l s
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
  change partialD d (e ∘ (fun x l => B l x)) p i = _
  unfold partialD
  rw [e.comp_fderiv, fderiv_pi hb]
  change fderiv ℝ (B i) p _ = _
  dsimp only [B]
  rw [fderiv_fun_sum (fun s _ => ha i s), ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro s _
  dsimp only [A]
  rw [fderiv_fun_sum (fun k _ => ht i s k), ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  exact (entry R i s k).partial_run d hf hh (hd s k i)

def sameJets {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) (f g : Plane → E) (p r : Plane) : Prop :=
  ∀ a b : ℕ, a+b ≤ j → mixedD a b f p = mixedD a b g r

theorem realize {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) (f : Plane → E) (p : Plane) :
    ∃ g : Plane → E, ContDiff ℝ ∞ g ∧ sameJets j f g p 0 := by
  let c := fun s : Multi j => mixedD s.val.1.val s.val.2.val f p
  refine ⟨series j c 0 0,series_smooth ..,fun a b hab => ?_⟩
  let s : Multi j := ⟨(⟨a,by omega⟩,⟨b,by omega⟩),hab⟩
  exact (series_jet j c s).symm

theorem realizeTensor (q : ℕ) (h : Tensor) (p : Plane) :
    ∃ u : Tensor, ContDiff ℝ ∞ u ∧
      ∀ k, sameJets q (fun x => h x k) (fun x => u x k) p 0 := by
  choose u hu he using fun k => realize q (fun x => h x k) p
  exact ⟨fun x k => u k x,contDiff_pi.mpr hu,he⟩

theorem jet_eq {f' : Surface} {p' : Plane} (hs : sameJets j f f' p p') :
    jet j f p = jet j f' p' := by
  funext v
  exact congrArg (fun x : Ambient => x v.2) (hs _ _ v.1.val.property)

theorem term_eq {f' : Surface} {h' : Tensor} {p' : Plane}
    (hs : sameJets j f f' p p')
    (ht : ∀ k, sameJets q (fun x => h x k) (fun x => h' x k) p p')
    (t : Term q j) : t.run f h p = t.run f' h' p' := by
  simp only [Term.run, Fraction.run, value, jet_eq hs, inputJet, ht _ _ _ t.order.property]

/-- Testing all globally smooth maps suffices, with the original
pointwise condition on every stored denominator. -/
theorem rightInverse_of_global (R : RationalOperator q j)
    (H : ∀ (f : Surface) (h : Tensor), ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
      ∀ p : Plane, regular R f p → metricVariation f (R.run f h) p = h p) :
    R.RightInverse := by
  intro f h p hf hh hd
  obtain ⟨g,hg,hf'⟩ := realize (j+1) f p
  obtain ⟨u,hu,hh'⟩ := realizeTensor (q+1) h p
  have he : jet j f p = jet j g 0 := jet_eq (fun a b hab => hf' a b (Nat.le_step hab))
  have hr : regular R g 0 := by
    intro s k i
    unfold value
    rw [← he]
    exact hd s k i
  have H' := H g u hg hu 0 hr
  have hpartial (d : Fin 2) : partialD d (R.run f h) p = partialD d (R.run g u) 0 := by
    ext i
    rw [partial_run R hf hh hd, partial_run R hg.contDiffAt hu.contDiffAt hr]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg₂ (· + ·) (term_eq hf' hh' _) (term_eq hf' hh' _)
  have ht : partialD 0 f p = partialD 0 g 0 := hf' 1 0 (by omega)
  have hx : partialD 1 f p = partialD 1 g 0 := hf' 0 1 (by omega)
  have h₀ : h p = u 0 := funext fun k => hh' k 0 0 (by omega)
  simp only [metricVariation, ht, hx, hpartial, h₀]
  exact H'

end Manuscript.InverseReview
