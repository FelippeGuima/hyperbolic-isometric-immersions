import HyperbolicSpace.Uniform
import HyperbolicSpace.LinearSymmetry

noncomputable section
open Filter
open scoped ContDiff Matrix

namespace HyperbolicSpace.Annulus

variable {ι : Type} {L : Filter ι} {a : ι → ℝ}

theorem UniformOne.congr {f g : ι → Scalar} (hf : UniformOne L a f) (e : f =ᶠ[L] g) :
    UniformOne L a g :=
  ⟨hf.val.congr e, fun i => (hf.deriv i).congr (e.mono fun _ h => congrArg (diff i) h)⟩

section Matrices

variable {N : Type} [Fintype N] [DecidableEq N]
    {M : ι → Plane → Matrix N N ℝ}

theorem uniform_det (ha : Tendsto a L atTop)
    (hm : ∀ i j, UniformOne L a (fun t p => M t p i j)) :
    UniformOne L a (fun t p => (M t p).det) := by
  simp only [Matrix.det_apply']
  apply uniformOne_sum
  intro σ _
  exact (uniformOne_const _ _ _).mul (uniformOne_prod _ ha fun i _ => hm _ _) ha

theorem uniform_inv_matrix (ha : Tendsto a L atTop)
    (hm : ∀ i j, UniformOne L a (fun t p => M t p i j))
    (hdet : Guarded L (fun t p => (M t p).det)) (i j : N) :
    UniformOne L a (fun t p => ((M t p)⁻¹) i j) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((uniform_det ha hm).inv ha hdet).mul ?_ ha
  apply uniform_det ha
  intro x y
  by_cases h : x = j
  · subst x
    simp only [Matrix.updateRow_self]
    exact uniformOne_const _ _ _
  · simp only [Matrix.updateRow_ne h]
    exact hm x y

end Matrices

variable {J : ι → Surface}

structure RegularFamily (L : Filter ι) (a : ι → ℝ) (J : ι → Surface) : Prop where
  large : Tendsto a L atTop
  smooth : ∀ᶠ t in L, ContDiff ℝ ∞ (J t)
  jets : ∀ (i : Fin 4) (l : List Bool), l.length ≤ 3 →
    Uniform L a (fun t => pd l (fun p => J t p i))
  frame_det : Guarded L (fun t p => (frame (J t) p).det)
  denom : Guarded L (fun t => denominator (J t))

theorem RegularFamily.jetOne (h : RegularFamily L a J) (i : Fin 4)
    (l : List Bool) (hl : l.length ≤ 2) :
    UniformOne L a (fun t => pd l (fun p => J t p i)) := by
  refine ⟨h.jets _ _ (by omega), fun k => ?_⟩
  simpa only [pd_append, pd_cons, pd_nil] using h.jets i (l ++ [k]) (by simp; omega)

namespace RegularFamily

theorem row (h : RegularFamily L a J) (i j : Fin 4) :
    UniformOne L a (fun t p => frame (J t) p i j) := by
  fin_cases i
  · apply (h.jetOne j [false] (by decide)).congr
    filter_upwards [h.smooth] with t ht
    exact funext fun p => (du_apply ht p j).symm
  · apply (h.jetOne j [true] (by decide)).congr
    filter_upwards [h.smooth] with t ht
    exact funext fun p => (da_apply ht p j).symm
  · apply (h.jetOne j [false,false] (by decide)).congr
    filter_upwards [h.smooth] with t ht
    funext p
    change _ = du (du (J t)) p j
    rw [du_apply (du_smooth ht)]
    simp only [du_apply ht]
    rfl
  · apply (h.jetOne j [true,true] (by decide)).congr
    filter_upwards [h.smooth] with t ht
    funext p
    change _ = da (da (J t)) p j
    rw [da_apply (da_smooth ht)]
    simp only [da_apply ht]
    rfl

theorem mixed (h : RegularFamily L a J) (i : Fin 4) :
    UniformOne L a (fun t p => du (da (J t)) p i) := by
  apply (h.jetOne i [true,false] (by decide)).congr
  filter_upwards [h.smooth] with t ht
  funext p
  rw [du_apply (da_smooth ht)]
  simp only [da_apply ht]
  rfl

theorem invFrame (h : RegularFamily L a J) (i j : Fin 4) :
    UniformOne L a (fun t p => (frame (J t) p)⁻¹ i j) :=
  uniform_inv_matrix (M := fun t => frame (J t)) h.large h.row h.frame_det i j

theorem coeff (h : RegularFamily L a J) (i : Fin 4) :
    UniformOne L a (fun t => coefficient (J t) i) :=
  uniformOne_sum (F := fun j t p => du (da (J t)) p j * (frame (J t) p)⁻¹ j i)
    Finset.univ fun j _ => (h.mixed j).mul (h.invFrame j i) h.large

theorem weight (h : RegularFamily L a J) :
    UniformOne L a (fun t => scalarWeight (J t)) :=
  (uniformOne_const L a 2).mul (h.coeff 2) h.large

theorem denom_bound (h : RegularFamily L a J) :
    Uniform L a (fun t => denominator (J t)) :=
  (uniform_const L a 1).sub
    (((uniform_const L a 4).mul (h.coeff 2).val h.large).mul (h.coeff 3).val h.large)

theorem q (h : RegularFamily L a J) : Uniform L a (fun t => scalarQ (J t)) := by
  have hc := ((h.coeff 0).val.add ((h.coeff 1).val.mul h.weight.val h.large)).add
    ((h.coeff 3).val.mul (h.weight.deriv true) h.large)
  exact ((h.weight.deriv false).sub ((uniform_const L a 2).mul hc h.large)).div
    h.denom_bound h.large h.denom

theorem rhs (h : RegularFamily L a J) {H : ι → Tensor} (hh : ∀ i, Uniform L a (fun t => H t i)) :
    Uniform L a (fun t => scalarF (J t) (H t)) :=
  (((hh 1).sub ((h.coeff 2).val.mul (hh 0) h.large)).sub
    ((h.coeff 3).val.mul (hh 2) h.large)).div h.denom_bound h.large h.denom

end RegularFamily
end HyperbolicSpace.Annulus
