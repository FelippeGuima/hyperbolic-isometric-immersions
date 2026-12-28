import Review.IndependentCorrection
import HyperbolicPlane.ReviewedDefinitions

/-! Coordinate conventions in the two readings of §§5–6. The comparison
of germs uses just the finite number of derivatives required by a jet. -/

noncomputable section
open scoped ContDiff Topology
open HyperbolicPlane
namespace Manuscript.CorrectionReview

section Directions

variable {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
    {n : ℕ} {f : K × K → E} {p : K × K}

private def direction (i : Fin 2) : K × K := if i = 0 then (1,0) else (0,1)

private theorem partial_smooth (hf : ContDiffAt K (n+1 : ℕ) f p) (i : Fin 2) :
    ContDiffAt K n (partialD i f) p :=
  (hf.fderiv_right (m := n) (by simp)).clm_apply contDiffAt_const

private theorem last_direction (hf : ContDiffAt K (n+1 : ℕ) f p)
    (v : Fin (n+1) → K × K) (i : Fin 2) (h : v (Fin.last n) = direction i) :
    iteratedFDeriv K (n + 1) f p v =
      iteratedFDeriv K n (partialD i f) p (Fin.init v) := by
  let L := ContinuousLinearMap.apply K E (direction (K := K) i)
  change _ = iteratedFDeriv K n (L ∘ fderiv K f) p (Fin.init v)
  rw [iteratedFDeriv_succ_apply_right, h,
    L.iteratedFDeriv_comp_left (hf.fderiv_right (m := n) (by simp)) le_rfl]
  rfl

private theorem first_axis {a : ℕ} (hf : ContDiffAt K a f p) :
    iteratedFDeriv K a f p (fun _ => (1,0)) = (partialD 0)^[a] f p := by
  induction a generalizing f with
  | zero => simp
  | succ a ih =>
    rw [last_direction hf _ 0 rfl, Function.iterate_succ_apply]
    exact ih (partial_smooth hf 0)

/-- The array is evaluated first on a copies of the t axis and then
on b copies of the x axis. Iterated partials act in the opposite order. -/
theorem mixed_array (a b : ℕ) (hf : ContDiffAt K (a+b : ℕ) f p) :
    iteratedFDeriv K (a+b) f p (fun i => if i.val < a then (1,0) else (0,1)) =
      mixedD a b f p := by
  induction b generalizing f with
  | zero =>
    rw [Nat.add_zero] at hf
    simpa [mixedD] using first_axis hf
  | succ b ih =>
    have hv : (fun i : Fin (a+b+1) => if i.val < a then ((1,0) : K × K) else (0,1))
        (Fin.last (a+b)) = direction 1 := by simp [direction]
    refine (last_direction (n := a+b) hf (fun i => if i.val < a then (1,0) else (0,1)) 1 hv).trans ?_
    rw [mixedD, Function.iterate_succ_apply (f := partialD 1)]
    exact ih (partial_smooth hf 1)

theorem mixed_component {h : K × K → Fin 3 → K} (a b : ℕ)
    (hh : ContDiffAt K (a+b : ℕ) h p) (k : Fin 3) :
    (iteratedFDeriv K (a+b) h p (fun i => if i.val < a then (1,0) else (0,1))) k =
      mixedD a b (fun y => h y k) p := by
  let L : (Fin 3 → K) →L[K] K := ContinuousLinearMap.proj k
  have hd := L.contDiff.contDiffAt.comp p hh
  change _ = mixedD a b (L ∘ h) p
  rw [← mixed_array a b hd, L.iteratedFDeriv_comp_left hh le_rfl]
  rfl

end Directions

variable {j q : ℕ} {f : Surface} {g : Tensor} {p : Plane}

theorem time_eq (f : Surface) (p : Plane) :
    IndependentCorrection.d 1 0 f p = partialD 0 f p := by
  unfold IndependentCorrection.d
  rw [iteratedFDeriv_one_apply]
  rfl

theorem space_eq (f : Surface) (p : Plane) :
    IndependentCorrection.d 0 1 f p = partialD 1 f p := by
  unfold IndependentCorrection.d
  rw [iteratedFDeriv_one_apply]
  rfl

theorem metric_eq (f : Surface) : IndependentCorrection.metric f = metricEntries f := by
  funext p
  simp only [IndependentCorrection.metric, metricEntries, time_eq, space_eq]

theorem variation_eq (f v : Surface) :
    IndependentCorrection.variation f v = metricVariation f v := by
  funext p
  simp only [IndependentCorrection.variation, metricVariation, time_eq, space_eq]

/-- The same two natural indices and the same output coordinate, with
the positivity and upper-bound proofs packaged in one subtype. -/
def variableEquiv (j : ℕ) : JetVar j ≃ IndependentCorrection.Variable j where
  toFun u := (⟨u.1.val.val, u.1.property, u.1.val.property⟩, u.2)
  invFun u := (⟨⟨u.1.val, u.1.property.2⟩, u.1.property.1⟩, u.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reindex the actual numerator and denominator polynomials and transpose
the tensor and ambient indices. No rational cancellation takes place. -/
def operatorEquiv (q j : ℕ) : RationalOperator q j ≃ IndependentCorrection.Operator j q where
  toFun R := {
    numerator := fun s i k => MvPolynomial.renameEquiv ℝ (variableEquiv j) (R.num s k i)
    denominator := fun s i k => MvPolynomial.renameEquiv ℝ (variableEquiv j) (R.den s k i) }
  invFun R := {
    num := fun s k i => (MvPolynomial.renameEquiv ℝ (variableEquiv j)).symm (R.numerator s i k)
    den := fun s k i => (MvPolynomial.renameEquiv ℝ (variableEquiv j)).symm (R.denominator s i k) }
  left_inv R := by simp
  right_inv R := by simp

theorem eval_eq (hf : ContDiffAt ℝ j f p) (P : MvPolynomial (JetVar j) ℝ) :
    MvPolynomial.eval (IndependentCorrection.jet j f p)
        (MvPolynomial.renameEquiv ℝ (variableEquiv j) P) =
      MvPolynomial.eval (jet j f p) P := by
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename]
  have he : IndependentCorrection.jet j f p ∘ variableEquiv j = jet j f p := by
    funext u
    exact congrArg (fun y : Ambient => y u.2)
      (mixed_array u.1.val.val.1.val u.1.val.val.2.val (hf.of_le (by exact_mod_cast u.1.val.property)))
  rw [he]

theorem denominator_eq (R : RationalOperator q j) (hf : ContDiffAt ℝ j f p)
    (s : Multi q) (i : Fin 4) (k : Fin 3) :
    MvPolynomial.eval (IndependentCorrection.jet j f p)
      ((operatorEquiv q j R).denominator s i k) =
      MvPolynomial.eval (jet j f p) (R.den s k i) := eval_eq hf _

theorem operator_eq (R : RationalOperator q j) (hf : ContDiffAt ℝ j f p)
    (hg : ContDiffAt ℝ q g p) :
    (operatorEquiv q j R).apply f g p = R.run f g p := by
  apply congrArg (WithLp.toLp 2)
  funext i
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro k _
  have he := mixed_component s.val.1.val s.val.2.val
    (hg.of_le (by exact_mod_cast s.property)) k
  exact congrArg₂ (· * ·)
    (congrArg₂ (· / ·) (eval_eq hf (R.num s k i)) (denominator_eq R hf s i k)) he

/-- Finite regularity at nearby points suffices even though smoothness
of the two input germs is assumed just at p. -/
theorem operator_germ (R : RationalOperator q j) (hf : ContDiffAt ℝ ∞ f p)
    (hg : ContDiffAt ℝ ∞ g p) :
    (operatorEquiv q j R).apply f g =ᶠ[𝓝 p] R.run f g := by
  filter_upwards [(contDiffAt_infty.mp hf j).eventually (by simp),
    (contDiffAt_infty.mp hg q).eventually (by simp)]
    with y hfy hgy using operator_eq R hfy hgy

theorem rightInverse_iff (R : RationalOperator q j) :
    (operatorEquiv q j R).isInverse ↔ R.RightInverse := by
  have hvar (f : Surface) (g : Tensor) (p : Plane) (hf : ContDiffAt ℝ ∞ f p)
      (hg : ContDiffAt ℝ ∞ g p) :
      IndependentCorrection.variation f ((operatorEquiv q j R).apply f g) p =
        metricVariation f (R.run f g) p := by
    rw [variation_eq]
    simp only [metricVariation, partialD, (operator_germ R hf hg).fderiv_eq]
  constructor
  · intro h f g p hf hg hd
    rw [← hvar f g p hf hg]
    apply h f g p hf hg
    intro s i k
    rw [denominator_eq R (contDiffAt_infty.mp hf j)]
    exact hd s k i
  · intro h f g p hf hg hd
    rw [hvar f g p hf hg]
    apply h f g p hf hg
    intro s k i
    rw [← denominator_eq R (contDiffAt_infty.mp hf j)]
    exact hd s i k

theorem denominator_iff (R : RationalOperator q j) (D C : ℝ) (N : ℕ) (hf : ContDiff ℝ ∞ f) :
    (∀ (p : Plane) s i k, C * IndependentCorrection.weight N p ^ (-D) ≤
      |MvPolynomial.eval (IndependentCorrection.jet j f p) ((operatorEquiv q j R).denominator s i k)|) ↔
    R.DenominatorBound D C N f := by
  constructor
  · intro h p s k i
    rw [← denominator_eq R (contDiffAt_infty.mp hf.contDiffAt j)]
    exact h p s i k
  · intro h p s i k
    rw [denominator_eq R (contDiffAt_infty.mp hf.contDiffAt j)]
    exact h p s k i

end Manuscript.CorrectionReview
