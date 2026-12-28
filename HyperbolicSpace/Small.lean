import HyperbolicSpace.Families
import HyperbolicSpace.Interpolation
import HyperbolicSpace.Newton

/-! A family is small if it is bounded in one scale and converges uniformly
to zero. Interpolation then makes all the derivatives small simultaneously
in a slightly larger scale. -/

noncomputable section
open Filter
open scoped ContDiff Matrix

namespace HyperbolicSpace.Annulus

variable {ι : Type} {L : Filter ι} {f g : ι → Scalar}

structure SmallFamily (L : Filter ι) (f : ι → Scalar) : Prop where
  controlled : Controlled L f
  small : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in L, ∀ p, |f t p| ≤ ε

theorem SmallFamily.congr (hf : SmallFamily L f) (he : f =ᶠ[L] g) : SmallFamily L g :=
  ⟨hf.controlled.congr he, fun ε heps => ((hf.small ε heps).and he).mono fun _ h => h.2 ▸ h.1⟩

theorem SmallFamily.add (hf : SmallFamily L f) (hg : SmallFamily L g) :
    SmallFamily L (fun t p => f t p + g t p) := by
  refine ⟨hf.controlled.add hg.controlled, fun ε he => ?_⟩
  filter_upwards [hf.small (ε/2) (by positivity),hg.small (ε/2) (by positivity)] with t ht kt p
  exact (abs_add_le _ _).trans (by linarith [ht p,kt p])

theorem SmallFamily.neg (hf : SmallFamily L f) : SmallFamily L (fun t p => -f t p) :=
  ⟨hf.controlled.neg, fun ε he => (hf.small ε he).mono fun t ht p => by simpa using ht p⟩

theorem SmallFamily.sub (hf : SmallFamily L f) (hg : SmallFamily L g) :
    SmallFamily L (fun t p => f t p - g t p) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem SmallFamily.mul (hf : SmallFamily L f) (hg : Controlled L g) :
    SmallFamily L (fun t p => f t p * g t p) := by
  refine ⟨hf.controlled.mul hg, fun ε he => ?_⟩
  obtain ⟨A,C,_,hc,h⟩ := hg
  have h₁ : 0 < C+1 := by linarith
  filter_upwards [hf.small (ε/(C+1)) (by positivity),h] with t ht kt p
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left ((kt.val p).trans (le_add_of_nonneg_right zero_le_one))
    (abs_nonneg _)).trans ((le_div_iff₀ h₁).mp (ht p))

theorem SmallFamily.mul_left (hg : SmallFamily L g) (hf : Controlled L f) :
    SmallFamily L (fun t p => f t p * g t p) :=
  (hg.mul hf).congr (.of_forall fun _ => funext fun _ => mul_comm _ _)

theorem SmallFamily.diff (hf : SmallFamily L f) (i : Bool) :
    SmallFamily L (fun t => diff i (f t)) := by
  obtain ⟨A,C,h⟩ := hf.controlled.at_scale
  exact ⟨hf.controlled.diff i, pd_small h hf.small [i]⟩

theorem SmallFamily.pd (hf : SmallFamily L f) (l : List Bool) :
    SmallFamily L (fun t => pd l (f t)) := by
  induction l generalizing f with
  | nil => exact hf
  | cons i l ih => exact ih (hf.diff i)

theorem Controlled.pd (hf : Controlled L f) (l : List Bool) :
    Controlled L (fun t => pd l (f t)) := by
  induction l generalizing f with
  | nil => exact hf
  | cons i l ih => exact ih (hf.diff i)

theorem SmallFamily.at_scale (hf : SmallFamily L f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ t in L, Control A ε (f t) := by
  obtain ⟨A,C,hA,_,h⟩ := hf.controlled
  exact ⟨A+1,by positivity,control_small h hf.small⟩

theorem small_zero (L : Filter ι) : SmallFamily L (fun _ _ => 0) :=
  ⟨controlled_const _ _, fun ε h => .of_forall fun _ _ => by simpa using h.le⟩

variable {α : Type} [Finite α]

theorem controlled_common {F : α → ι → Scalar} (h : ∀ i, Controlled L (F i)) :
    ∃ A C : ℝ, ∀ᶠ t in L, ∀ i, Control A C (F i t) := by
  choose a c he using fun i => (h i).at_scale
  obtain ⟨A,hA⟩ := (Set.finite_range a).bddAbove
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨A,C,eventually_all.mpr fun i => ?_⟩
  exact (he i).mono fun _ ht =>
    (ht.raise (hA (Set.mem_range_self i))).mono (hC (Set.mem_range_self i))

theorem small_common {F : α → ι → Scalar} (h : ∀ i, SmallFamily L (F i)) :
    ∃ A : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in L, ∀ i, Control A ε (F i t) := by
  choose a _ he using fun i => (h i).at_scale
  obtain ⟨A,hA⟩ := (Set.finite_range a).bddAbove
  refine ⟨A,fun ε hε => eventually_all.mpr fun i => ?_⟩
  exact (he i ε hε).mono fun _ ht => ht.raise (hA (Set.mem_range_self i))

variable {J V : ι → Surface} {H : ι → Tensor}

def ControlledSurface (L : Filter ι) (J : ι → Surface) : Prop :=
  ∀ i, Controlled L (fun t p => J t p i)

def SmallSurface (L : Filter ι) (J : ι → Surface) : Prop :=
  ∀ i, SmallFamily L (fun t p => J t p i)

def SmallTensor (L : Filter ι) (H : ι → Tensor) : Prop :=
  ∀ i, SmallFamily L (fun t => H t i)

theorem ControlledSurface.bounds (hJ : ControlledSurface L J) :
    ∃ A C : ℝ, ∀ᶠ t in L, SurfaceControl A C (J t) := by
  let S := {l : List Bool | l.length ≤ 3}
  letI : Finite S := (List.finite_length_le Bool 3).to_subtype
  obtain ⟨A,C,h⟩ := controlled_common (α := Fin 4 × S)
    (F := fun z t => pd z.2.val (fun p => J t p z.1))
    (fun z => (hJ z.1).pd z.2.val)
  exact ⟨A,C,h.mono fun _ ht i l hl => ht (i,⟨l,hl⟩)⟩

theorem SmallSurface.bounds (hJ : SmallSurface L J) :
    ∃ A : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in L, SurfaceControl A ε (J t) := by
  let S := {l : List Bool | l.length ≤ 3}
  letI : Finite S := (List.finite_length_le Bool 3).to_subtype
  obtain ⟨A,h⟩ := small_common (α := Fin 4 × S)
    (F := fun z t => pd z.2.val (fun p => J t p z.1))
    (fun z => (hJ z.1).pd z.2.val)
  exact ⟨A,fun ε hε => (h ε hε).mono fun _ ht i l hl => ht (i,⟨l,hl⟩)⟩

theorem SmallTensor.bounds (h : SmallTensor L H) :
    ∃ A : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in L, TensorControl A ε (H t) :=
  small_common (F := fun i t => H t i) h

theorem ControlledSurface.smooth (hJ : ControlledSurface L J) : ∀ᶠ t in L, ContDiff ℝ ∞ (J t) :=
  (eventually_all.mpr (fun i => (hJ i).smooth)).mono fun _ ht => contDiff_pi.mpr ht

theorem SmallSurface.controlled (hv : SmallSurface L V) : ControlledSurface L V :=
  fun i => (hv i).controlled

theorem SmallSurface.metric_error (hv : SmallSurface L V) (hj : ControlledSurface L J) :
    SmallTensor L (fun t => metric (J t + V t) - metric (J t)) := by
  obtain ⟨A,C,hJ⟩ := hj.bounds
  obtain ⟨B,hV⟩ := hv.bounds
  have hc : ∀ᶠ t in L, 0 ≤ C := hJ.mono fun _ ht => (ht 0 [] (by simp)).nonneg
  have hu : ControlledSurface L (fun t => J t + V t) :=
    fun i => (hj i).add (hv i).controlled
  obtain ⟨D,E,hU⟩ := hu.bounds
  intro i
  refine ⟨?_,fun ε he => ?_⟩
  · refine ⟨max (max D A) 1, 36*E^2 + 36*C^2, le_trans zero_le_one (le_max_right _ _),
      by positivity, ?_⟩
    filter_upwards [hJ,hU] with t ht kt
    exact (metric_control (le_max_right _ _) (kt.raise
      ((le_max_left _ A).trans (le_max_left _ _))) i).sub
      (metric_control (le_max_right _ _) (ht.raise
        ((le_max_right D _).trans (le_max_left _ _))) i)
  · let b := min 1 (ε / (8*(|C|+1)))
    have hb : 0 < b := by unfold b; positivity
    have hb₁ : b ≤ 1 := min_le_left _ _
    have hsmall := (le_div_iff₀ (by positivity : (0:ℝ) < 8*(|C|+1))).mp
      (show b ≤ ε / (8*(|C|+1)) from min_le_right _ _)
    filter_upwards [hJ,hV b hb,hc] with t ht kt hc' p
    have hdiff (x y v w : ℝ) (hx : |x| ≤ C) (hy : |y| ≤ C) (hv : |v| ≤ b) (hw : |w| ≤ b) :
        |(x+v)*(y+w)-x*y| ≤ ε/4 := by
      rw [show (x+v)*(y+w)-x*y = x*w+v*y+v*w by ring]
      refine (abs_add_le _ _).trans ?_
      apply (add_le_add_right (abs_add_le _ _) _).trans
      rw [abs_mul, abs_mul, abs_mul]
      rw [abs_of_nonneg hc'] at hsmall
      nlinarith [mul_le_mul hx hw (abs_nonneg _) hc',
        mul_le_mul hv hy (abs_nonneg _) hb.le, mul_le_mul hv hw (abs_nonneg _) hb.le]
    have hd : fderiv ℝ (J t + V t) p = fderiv ℝ (J t) p + fderiv ℝ (V t) p :=
      fderiv_add (ht.smooth.differentiable (by simp) p) (kt.smooth.differentiable (by simp) p)
    have hu (j : Fin 4) : |du (J t) p j| ≤ C := ht.frame_bound p 0 j
    have ha (j : Fin 4) : |da (J t) p j| ≤ C := ht.frame_bound p 1 j
    have hU' (j : Fin 4) : |du (V t) p j| ≤ b := kt.frame_bound p 0 j
    have hA' (j : Fin 4) : |da (V t) p j| ≤ b := kt.frame_bound p 1 j
    have e₁ : du (J t+V t) p = du (J t) p + du (V t) p := by rw [du,hd]; rfl
    have e₂ : da (J t+V t) p = da (J t) p + da (V t) p := by rw [da,hd]; rfl
    have hd' {x y v w : Vec} (hx : ∀ j, |x j| ≤ C) (hy : ∀ j, |y j| ≤ C)
        (hv : ∀ j, |v j| ≤ b) (hw : ∀ j, |w j| ≤ b) :
        |(x+v) ⬝ᵥ (y+w) - x ⬝ᵥ y| ≤ ε := by
      unfold dotProduct
      rw [← Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _j : Fin 4, ε/4 := Finset.sum_le_sum fun j _ => hdiff _ _ _ _ (hx j) (hy j) (hv j) (hw j)
        _ = ε := by simp; ring
    fin_cases i
    · change |du (J t+V t) p ⬝ᵥ du (J t+V t) p - du (J t) p ⬝ᵥ du (J t) p| ≤ ε
      rw [e₁]
      exact hd' hu hu hU' hU'
    · change |du (J t+V t) p ⬝ᵥ da (J t+V t) p - du (J t) p ⬝ᵥ da (J t) p| ≤ ε
      rw [e₁,e₂]
      exact hd' hu ha hU' hA'
    · change |da (J t+V t) p ⬝ᵥ da (J t+V t) p - da (J t) p ⬝ᵥ da (J t) p| ≤ ε
      rw [e₂]
      exact hd' ha ha hA' hA'

theorem Guard.mono {M N : ℝ} {j : Surface} (hg : Guard M j) (h : M ≤ N) : Guard N j :=
  fun p => ⟨(hg p).1.trans (mul_le_mul_of_nonneg_right h (abs_nonneg _)),
    (hg p).2.trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))⟩

theorem family_correction {M : ℝ} {G : ι → Tensor} {O : ι → Set ℝ}
    (hj : ControlledSurface L J) (hv : SmallSurface L V)
    (hg : ∀ᶠ t in L, Guard M (J t))
    (hh : SmallTensor L (fun t => G t - metric (J t)))
    (hc : ∀ᶠ t in L, IsOpen (O t) ∧ IsEquivariant (J t + V t) ∧ IsPeriodic (J t + V t) ∧
      Compatible (O t) (G t - metric (J t+V t))) :
    ∀ᶠ t in L, ∃ F : Surface, ContDiff ℝ ∞ F ∧ IsPeriodic F ∧ metric F = G t ∧
      ∀ u ∈ O t, ∀ θ, F (u,θ) = (J t + V t) (u,θ) := by
  have herr : SmallTensor L (fun t => G t - metric (J t+V t)) := by
    intro i
    apply ((hh i).sub (hv.metric_error hj i)).congr
    exact .of_forall fun _ => funext fun _ => by simp only [Pi.sub_apply]; ring
  obtain ⟨A,C,hJ⟩ := hj.bounds
  obtain ⟨B,hV⟩ := hv.bounds
  obtain ⟨D,hD⟩ := herr.bounds
  let N := max (max C M) 1
  have hn : 1 ≤ N := le_max_right _ _
  have hC : C ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hM : M ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨δ,hδ,hd⟩ := guard_stable N hn
  let a := max A (max B D)
  obtain ⟨ε,hε,h⟩ := relative_correction a (2*N) (by linarith)
  filter_upwards [hc,hJ,hV (min 1 δ) (lt_min zero_lt_one hδ),hD ε hε,hg]
    with t hct hjt hvt hdt hgt
  have hs := hd A B _ _ (hjt.mono hC) (hgt.mono hM) (hvt.mono (min_le_right _ _))
  have h₁ := hjt.raise (show A ≤ a from le_max_left _ _)
  have h₂ := hvt.raise (show B ≤ a from (le_max_left B D).trans (le_max_right _ _))
  have h₃ : TensorControl a ε (G t - metric (J t+V t)) :=
    fun i => (hdt i).raise ((le_max_right B D).trans (le_max_right _ _))
  have h₄ := (h₁.add h₂).mono (show C + min 1 δ ≤ 2*N by linarith [min_le_left 1 δ])
  obtain ⟨W,hw,hw',heq⟩ := h _ _ _ hct.1 h₄ hs hct.2.1 hct.2.2.1 h₃ hct.2.2.2
  exact ⟨_, h₄.smooth.add hw, hct.2.2.1.add hw'.periodic, heq,
    fun u hu θ => by rw [Pi.add_apply, hw'.fixed u hu θ, add_zero]⟩

end HyperbolicSpace.Annulus
