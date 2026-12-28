import Manuscript.Representation.Backward

/-! Exact linearization and the pointwise right inverse identity. -/
noncomputable section
namespace Manuscript.Relative
open Set Hamilton
open scoped ContDiff
open HyperbolicSpace.Annulus (Surface du da du_smooth da_smooth frame denominator
  IsPeriodic IsEquivariant IsInvariant metricVariation linearInverse)

variable {a b : ℝ}

def linearized (h : a < b) (q z : Point a b) : Entries :=
  metricVariation (moved h q) (moved h z) - metricVariation (base h q) (base h z)

theorem difference_taylor (h : a < b) (q z : Point a b) (t : ℝ) :
    difference h (q + t • z) = difference h q + t • linearized h q z + t^2 • difference h z := by
  simp only [difference,linearized,map_add,map_smul,metric_taylor (moved_smooth h q)
    (moved_smooth h z),metric_taylor (base_smooth h q) (base_smooth h z),smul_sub]
  abel

theorem linearized_expand (h : a < b) (q z : Point a b) :
    linearized h q z = metricVariation (moved h q) (displacement h z) +
      metricVariation (displacement h q) (base h z) := by
  have ht := variation_linear (moved h q) (base_smooth h z) (displacement_smooth h z) 1
  simp only [one_smul] at ht
  have hs : metricVariation (moved h q) (base h z) - metricVariation (base h q) (base h z) =
      metricVariation (displacement h q) (base h z) :=
    variation_sub (base_smooth h q) (displacement_smooth h q) _
  rw [linearized,show moved h z = base h z + displacement h z from rfl, ht,← hs]
  abel

theorem variation_congr (h : a < b) (J : Surface) {V K : Surface} {p : Plane}
    (hp : p ∈ strip a b) (hv : DifferentiableAt ℝ V p) (hk : DifferentiableAt ℝ K p)
    (he : EqOn V K (strip a b)) (i : Fin 3) :
    metricVariation J V i p = metricVariation J K i p := by
  have hd : fderiv ℝ V p = fderiv ℝ K p := by
    rw [← hv.fderivWithin (strip_uniqueDiff h p hp),
      fderivWithin_congr he (he hp),hk.fderivWithin (strip_uniqueDiff h p hp)]
  fin_cases i <;> simp [metricVariation,du,da,hd]

theorem flatParity_ext {n : ℕ} [NeZero n] {V K : FlatParity a b n}
    (he : ∀ p ∈ strip a b, ∀ i, (V.val i).val p = (K.val i).val p) : V = K := by
  apply Subtype.ext
  funext i
  have he' : flatInclusion a b (V.val i) = flatInclusion a b (K.val i) :=
    scalar_ext fun _ hp => he _ hp i
  exact Subtype.ext (congrArg (fun y : scalars a b => y.val) he')

variable {h : a < b} {W : Set (Point a b)} {R : Point a b × Data a b → Point a b}
  {δ : ℝ} {q : Point a b}

theorem linear_of_pair {A B : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B]
    [Module ℝ B] {f : A → B} (he : ∀ d e : A, ∀ t : ℝ, f (t • d + e) = t • f d + f e) :
    IsLinearMap ℝ f := by
  have hz : f 0 = 0 := by
    have h₀ := he 0 0 1
    simp only [one_smul,add_zero] at h₀
    exact add_eq_left.mp h₀.symm
  exact ⟨fun x y => by simpa only [one_smul] using he x y 1,
    fun t x => by simpa only [add_zero,hz] using he x 0 t⟩

theorem Backward.linear (hb : Backward h W R) (hq : q ∈ W)
    (hd : 0 < δ) (hm : Margin a b δ (moved h q)) :
    IsLinearMap ℝ (fun d => R (q,d)) := by
  have he (d e : Data a b) (t : ℝ) : R (q,t • d + e) = t • R (q,d) + R (q,e) := by
    apply Prod.ext
    · simp only [Prod.fst_add,Prod.smul_fst,(hb q hq _).1]
    apply flatParity_ext (n := 4)
    intro p hp i
    change ((R (q,t • d + e)).2.val i).val p =
      t * ((R (q,d)).2.val i).val p + ((R (q,e)).2.val i).val p
    rw [(hb q hq _).2 p hp i,(hb q hq _).2 p hp i,(hb q hq _).2 p hp i,
      solution_linear h hd hm d e hp t]
    rfl
  exact linear_of_pair (A := Data a b) (B := Point a b) (f := fun d => R (q,d)) he

theorem Backward.right (hb : Backward h W R) (hq : q ∈ W)
    (hd : 0 < δ) (hm : Margin a b δ (moved h q)) (d : Data a b)
    (i : Fin 3) {p : Plane} (hp : p ∈ strip a b) :
    linearized h q (R (q,d)) i p = tensorExt h d.2 i p := by
  have he : EqOn (displacement h (R (q,d))) (solution h q d) (strip a b) := by
    intro x hx
    exact funext fun j => (fieldExt_eq h (embedFlat a b (R (q,d)).2) j hx).trans
      ((hb q hq d).2 x hx j)
  have hs := moved_smooth h q
  have hper := moved_periodic h q
  have hh := residual_smooth h q d
  have hg := hm.good hd
  have hk : ContDiffAt ℝ ∞ (solution h q d) p :=
    HyperbolicSpace.Annulus.linearInverse_smoothAt hs.contDiffAt
      (fun j => (hh j).contDiffAt) (hg p hp).1 (scalarV_smoothAt_on hs hper hh hg hp)
  have hv := variation_congr h (moved h q) hp
    ((displacement_smooth h _).differentiable (by simp) p) (hk.differentiableAt (by simp)) he i
  have ht : base h (R (q,d)) = fieldExt h d.1 := congrArg (fieldExt h) (hb q hq d).1
  rw [linearized_expand,ht]
  simp only [Pi.add_apply,hv,solution,metricVariation_linearInverse_on hs hper hh hg hp i]
  exact sub_add_cancel _ _

end Manuscript.Relative
