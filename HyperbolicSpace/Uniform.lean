import HyperbolicSpace.Reciprocal

/-! Families with a common bound at a variable scale. A filter records the
parameters of the family. In the right inverse estimate we let A tend to
infinity, so that a finite number of restrictions on A can all be met. -/

noncomputable section
open Filter
open scoped ContDiff

namespace HyperbolicSpace.Annulus

variable {ι : Type} {L : Filter ι} {a : ι → ℝ} {f g : ι → Scalar}

def Uniform (L : Filter ι) (a : ι → ℝ) (f : ι → Scalar) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in L, Control (a t) C (f t)

def Guarded (L : Filter ι) (f : ι → Scalar) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ t in L, ∀ p, 1 ≤ D * |f t p|

theorem Guarded.ne (hf : Guarded L f) :
    ∀ᶠ t in L, ∀ p, f t p ≠ 0 := by
  obtain ⟨D, _, hD⟩ := hf
  filter_upwards [hD] with t ht p hp
  have h := ht p
  norm_num [hp] at h

theorem Uniform.congr (hf : Uniform L a f) (e : f =ᶠ[L] g) :
    Uniform L a g := by
  obtain ⟨C,hC,h⟩ := hf
  exact ⟨C,hC,(h.and e).mono fun t ht => ht.2 ▸ ht.1⟩

theorem Uniform.smooth (hf : Uniform L a f) :
    ∀ᶠ t in L, ContDiff ℝ ∞ (f t) := by
  obtain ⟨_,_,h⟩ := hf
  exact h.mono fun _ h' => h'.smooth

theorem uniform_const (L : Filter ι) (a : ι → ℝ) (c : ℝ) :
    Uniform L a (fun _ _ => c) :=
  ⟨|c|, abs_nonneg _, .of_forall fun _ => control_const _ c⟩

theorem Uniform.add (hf : Uniform L a f) (hg : Uniform L a g) :
    Uniform L a (fun t p => f t p + g t p) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hg
  exact ⟨_, add_nonneg hC hD, (h.and k).mono fun _ ht => ht.1.add ht.2⟩

theorem Uniform.neg (hf : Uniform L a f) :
    Uniform L a (fun t p => -f t p) := by
  obtain ⟨C,hC,h⟩ := hf
  exact ⟨_,hC,h.mono fun _ ht => ht.neg⟩

theorem Uniform.sub (hf : Uniform L a f) (hg : Uniform L a g) :
    Uniform L a (fun t p => f t p - g t p) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Uniform.mul (hf : Uniform L a f) (hg : Uniform L a g) (ha : Tendsto a L atTop) :
    Uniform L a (fun t p => f t p * g t p) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hg
  refine ⟨3*C*D, by positivity, ?_⟩
  filter_upwards [h,k,ha.eventually (eventually_ge_atTop 1)] with t ht kt at'
  exact ht.mul kt at'

theorem Uniform.inv (hf : Uniform L a f) (ha : Tendsto a L atTop) (hfd : Guarded L f) :
    Uniform L a (fun t p => (f t p)⁻¹) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hfd
  refine ⟨D + 2*C*D^2, by positivity, ?_⟩
  filter_upwards [h,k,ha.eventually (eventually_ge_atTop 1),
    ha.eventually (eventually_ge_atTop (2*C*D))] with t ht kt at' ht'
  exact ht.inv at' hD kt ht'

theorem Uniform.div (hf : Uniform L a f) (hg : Uniform L a g)
    (ha : Tendsto a L atTop) (hgd : Guarded L g) :
    Uniform L a (fun t p => f t p / g t p) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv ha hgd) ha

theorem uniform_sum {α : Type} (s : Finset α) {F : α → ι → Scalar}
    (h : ∀ i ∈ s, Uniform L a (F i)) :
    Uniform L a (fun t p => ∑ i ∈ s, F i t p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using uniform_const L a 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

structure UniformOne (L : Filter ι) (a : ι → ℝ) (f : ι → Scalar) : Prop where
  val : Uniform L a f
  deriv : ∀ i, Uniform L a (fun t => diff i (f t))

theorem uniformOne_const (L : Filter ι) (a : ι → ℝ) (c : ℝ) :
    UniformOne L a (fun _ _ => c) := by
  refine ⟨uniform_const L a c, fun i => ?_⟩
  apply (uniform_const L a 0).congr
  exact .of_forall fun _ => by ext; simp [diff]

theorem UniformOne.add (hf : UniformOne L a f) (hg : UniformOne L a g) :
    UniformOne L a (fun t p => f t p + g t p) := by
  refine ⟨hf.val.add hg.val, fun i => ((hf.deriv i).add (hg.deriv i)).congr ?_⟩
  filter_upwards [hf.val.smooth, hg.val.smooth] with t ht kt
  exact (diff_add ht kt i).symm

theorem UniformOne.mul (hf : UniformOne L a f) (hg : UniformOne L a g)
    (ha : Tendsto a L atTop) : UniformOne L a (fun t p => f t p * g t p) := by
  refine ⟨hf.val.mul hg.val ha, fun i =>
    (((hf.deriv i).mul hg.val ha).add (hf.val.mul (hg.deriv i) ha)).congr ?_⟩
  filter_upwards [hf.val.smooth, hg.val.smooth] with t ht kt
  exact (diff_mul ht kt i).symm

theorem UniformOne.inv (hf : UniformOne L a f) (ha : Tendsto a L atTop)
    (hfd : Guarded L f) : UniformOne L a (fun t p => (f t p)⁻¹) := by
  have h := hf.val.inv ha hfd
  refine ⟨h, fun i => ((((hf.deriv i).mul h ha).mul h ha).neg).congr ?_⟩
  filter_upwards [hf.val.smooth, hfd.ne] with t ht hn
  funext p
  have d := (hasFDerivAt_inv (hn p)).comp p (ht.differentiable (by simp) p).hasFDerivAt
  unfold diff
  rw [show (fun p => (f t p)⁻¹) = Inv.inv ∘ f t from rfl, d.fderiv]
  simp [pow_two, mul_assoc, mul_comm]

theorem uniformOne_sum {α : Type} (s : Finset α) {F : α → ι → Scalar}
    (h : ∀ i ∈ s, UniformOne L a (F i)) :
    UniformOne L a (fun t p => ∑ i ∈ s, F i t p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using uniformOne_const L a 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem uniformOne_prod {α : Type} (s : Finset α) {F : α → ι → Scalar}
    (ha : Tendsto a L atTop) (h : ∀ i ∈ s, UniformOne L a (F i)) :
    UniformOne L a (fun t p => ∏ i ∈ s, F i t p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using uniformOne_const L a 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj])) ha

end HyperbolicSpace.Annulus
