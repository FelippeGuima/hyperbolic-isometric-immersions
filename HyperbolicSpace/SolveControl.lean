import HyperbolicSpace.MatrixControl
import HyperbolicSpace.Composition
import HyperbolicSpace.PrimitiveControl

noncomputable section
open Filter
open scoped ContDiff Matrix
namespace HyperbolicSpace.Annulus

variable {ι : Type} {L : Filter ι} {a : ι → ℝ} {f g : ι → Scalar}

theorem Uniform.exp (hf : Uniform L a f) (ha : Tendsto a L atTop) :
    Uniform L a (fun t p => Real.exp (f t p)) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨(1+2*C)*Real.exp C, by positivity, ?_⟩
  filter_upwards [h, ha.eventually (eventually_ge_atTop 1),
    ha.eventually (eventually_ge_atTop (2*C))] with t ht ht₁ ht₂
  exact ht.exp ht₁ ht₂

def OddPeriodic (f : Scalar) : Prop :=
  (∀ u, Function.Odd (fun θ => f (u,θ))) ∧ IsPeriodic f

theorem Uniform.primitive (hf : Uniform L a f) (ha : Tendsto a L atTop)
    (hs : ∀ᶠ t in L, OddPeriodic (f t)) : Uniform L a (fun t => angularPrimitive (f t)) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C*(2*Real.pi), by positivity, ?_⟩
  filter_upwards [h, ha.eventually (eventually_ge_atTop 0), hs] with t ht ht₁ ht₂
  exact ht.angularPrimitive ht₁ ht₂.1 ht₂.2

theorem Uniform.solve (hf : Uniform L a f) (hg : Uniform L a g) (ha : Tendsto a L atTop)
    (hs : ∀ᶠ t in L, OddPeriodic (f t)) (ht : ∀ᶠ t in L, OddPeriodic (g t)) :
    Uniform L a (fun t => angularSolve (f t) (g t)) := by
  have hp := hf.primitive ha hs
  refine (hp.neg.exp ha).mul (((hp.exp ha).mul hg ha).primitive ha ?_) ha
  filter_upwards [hf.smooth,hs,ht] with t hsm hq hr
  constructor
  · intro u θ
    dsimp
    rw [show angularPrimitive (f t) (u,-θ) = angularPrimitive (f t) (u,θ)
      from angularPrimitive_even hq.1 u θ, show g t (u,-θ) = -g t (u,θ) from hr.1 u θ, mul_neg]
  · intro u θ
    exact congrArg₂ (· * ·) (congrArg Real.exp
      (angularPrimitive_periodic hsm.continuous hq.1 hq.2 u θ)) (hr.2 u θ)

variable {J : ι → Surface} {H : ι → Tensor}

theorem RegularFamily.v (h : RegularFamily L a J)
    (hh : ∀ i, Uniform L a (fun t => H t i))
    (hs : ∀ᶠ t in L, IsEquivariant (J t) ∧ IsPeriodic (J t) ∧
      IsInvariant (H t) ∧ ∀ i, IsPeriodic (H t i)) :
    Uniform L a (fun t => scalarV (J t) (H t)) := by
  apply h.q.solve (h.rhs hh) h.large
  · filter_upwards [h.smooth, h.frame_det.ne, hs] with t ht hd he
    exact ⟨scalarQ_odd ht he.1 hd, scalarQ_periodic he.2.1⟩
  · filter_upwards [h.smooth, h.frame_det.ne, hs] with t ht hd he
    exact ⟨scalarF_odd ht he.1 he.2.2.1 hd, scalarF_periodic he.2.1 he.2.2.2⟩

/-- A bound paid for by increasing the scale once. -/
def OneLoss (L : Filter ι) (a : ι → ℝ) (f : ι → Scalar) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in L, ∀ s : ℝ, 0 < s →
    Control (a t+s) (C * Real.exp (a t + (a t)^2/s)) (f t)

theorem Uniform.loss (hf : Uniform L a f) (ha : Tendsto a L atTop) :
    OneLoss L a f := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [h,ha.eventually (eventually_ge_atTop 0)] with t ht ht' s hs
  exact (ht.raise (le_add_of_nonneg_right hs.le)).mono
    (le_mul_of_one_le_right hC (Real.one_le_exp_iff.mpr (by
      exact add_nonneg ht' (div_nonneg (sq_nonneg _) hs.le))))

theorem Uniform.diff_loss (hf : Uniform L a f) (i : Bool) :
    OneLoss L a (fun t => diff i (f t)) := by
  obtain ⟨C,hC,h⟩ := hf
  exact ⟨C,hC,h.mono fun _ ht _ hs => ht.partialD i hs⟩

theorem OneLoss.add (hf : OneLoss L a f) (hg : OneLoss L a g) :
    OneLoss L a (fun t p => f t p + g t p) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hg
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  filter_upwards [h,k] with t ht kt s hs
  rw [add_mul]
  exact (ht s hs).add (kt s hs)

theorem OneLoss.mul_left (hg : OneLoss L a g) (hf : Uniform L a f)
    (ha : Tendsto a L atTop) : OneLoss L a (fun t p => f t p * g t p) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hg
  refine ⟨3*C*D,by positivity,?_⟩
  filter_upwards [h,k,ha.eventually (eventually_ge_atTop 1)] with t ht kt h₁ s hs
  rw [mul_assoc (3*C)]
  exact (ht.raise (le_add_of_nonneg_right hs.le)).mul (kt s hs) (by linarith)

theorem oneLoss_sum {α : Type} (s : Finset α) {F : α → ι → Scalar}
    (ha : Tendsto a L atTop) (h : ∀ i ∈ s, OneLoss L a (F i)) :
    OneLoss L a (fun t p => ∑ i ∈ s, F i t p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (uniform_const L a 0).loss ha
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem RegularFamily.inverse_bound (h : RegularFamily L a J)
    (hh : ∀ i, Uniform L a (fun t => H t i))
    (hs : ∀ᶠ t in L, IsEquivariant (J t) ∧ IsPeriodic (J t) ∧
      IsInvariant (H t) ∧ ∀ i, IsPeriodic (H t i)) (i : Fin 4) :
    OneLoss L a (fun t p => linearInverse (J t) (H t) p i) := by
  have hv := h.v hh hs
  have hw := h.weight.val.mul hv h.large
  have he (j : Fin 3) : OneLoss L a (fun t p => -(H t j p / 2)) := by
    simp only [div_eq_mul_inv]
    exact ((hh j).mul (uniform_const L a 2⁻¹) h.large).neg.loss h.large
  have hd (j : Fin 4) : OneLoss L a (fun t p => frameData (J t) (H t) p j) := by
    fin_cases j
    · exact hv.loss h.large
    · exact hw.loss h.large
    · exact (hv.diff_loss false).add (he 0)
    · exact (hw.diff_loss true).add (he 2)
  exact oneLoss_sum (F := fun j t p => (frame (J t) p)⁻¹ i j * frameData (J t) (H t) p j)
    Finset.univ h.large fun j _ => (hd j).mul_left (h.invFrame i j).val h.large

end HyperbolicSpace.Annulus
