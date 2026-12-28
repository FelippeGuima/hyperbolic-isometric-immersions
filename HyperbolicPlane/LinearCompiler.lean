import HyperbolicPlane.JetAlgebra

/-! Compiling the linear operators of §5.3 into finite sums of tensor derivatives. -/

noncomputable section
open scoped ContDiff BigOperators Matrix
open MvPolynomial
namespace HyperbolicPlane.JetAlgebra

open DifferentialInverse (Scalar)

abbrev LinearInput := Surface → Tensor → Scalar

private theorem smoothIterate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} {p : Plane} (i : Fin 2) (k n : ℕ)
    (hf : ContDiffAt ℝ ((n+k : ℕ) : WithTop ℕ∞) f p) :
    ContDiffAt ℝ (n : WithTop ℕ∞) ((partialD i)^[k] f) p := by
  induction k generalizing n with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ((ih (n+1) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hf)).fderiv_right
      (m := n) (by simp)).clm_apply contDiffAt_const

private theorem smooth_input {n q : ℕ} (a : Multi q) (k : Fin 3) {h : Tensor} {p : Plane}
    (hh : ContDiffAt ℝ ((n+q : ℕ) : WithTop ℕ∞) h p) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (inputJet a k h) p := by
  apply smoothIterate 0 a.val.1.val n
  apply smoothIterate 1 a.val.2.val (n+a.val.1.val)
  apply (contDiffAt_pi.mp hh k).of_le
  exact_mod_cast (show n + a.val.1.val + a.val.2.val ≤ n + q by have := a.property; omega)

private theorem smoothTerm {n j : ℕ} (t : Term j j) {F : Surface} {h : Tensor} {p : Plane}
    (hF : ContDiffAt ℝ ((n+j : ℕ) : WithTop ℕ∞) F p)
    (hh : ContDiffAt ℝ ((n+j : ℕ) : WithTop ℕ∞) h p) (hn : value t.coeff.den F p ≠ 0) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (t.run F h) p :=
  ((smooth_value_of_order t.coeff.num n hF).div (smooth_value_of_order t.coeff.den n hF) hn).mul
    (smooth_input _ _ hh)

private theorem smoothRow {n j : ℕ} (ts : List (Term j j)) {F : Surface} {h : Tensor} {p : Plane}
    (hF : ContDiffAt ℝ ((n+j : ℕ) : WithTop ℕ∞) F p)
    (hh : ContDiffAt ℝ ((n+j : ℕ) : WithTop ℕ∞) h p)
    (hn : ∀ t ∈ ts, value t.coeff.den F p ≠ 0) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (rowValue ts F h) p := by
  induction ts with
  | nil => exact contDiffAt_const
  | cons t ts ih =>
    exact (smoothTerm t hF hh (hn t (by simp))).add (ih (fun u hu => hn u (by simp [hu])))

private theorem termPartial {j : ℕ} (t : Term j j) (i : Fin 2) {F : Surface} {h : Tensor} {p : Plane}
    (hF : ContDiffAt ℝ ((j+1 : ℕ) : WithTop ℕ∞) F p)
    (hh : ContDiffAt ℝ ((j+1 : ℕ) : WithTop ℕ∞) h p) (hn : value t.coeff.den F p ≠ 0) :
    partialD i (t.run F h) p = (t.differentiate i).1.run F h p + (t.differentiate i).2.run F h p := by
  have hF' : ContDiffAt ℝ ((1+j : ℕ) : WithTop ℕ∞) F p := by simpa [Nat.add_comm] using hF
  have hh' : ContDiffAt ℝ ((1+j : ℕ) : WithTop ℕ∞) h p := by simpa [Nat.add_comm] using hh
  have ha : DifferentiableAt ℝ (t.coeff.run F) p :=
    ((smooth_value_of_order t.coeff.num 1 hF').div (smooth_value_of_order t.coeff.den 1 hF') hn).differentiableAt (by norm_num)
  have hb := (smooth_input t.order t.component hh').differentiableAt (by norm_num)
  have hshift : partialD i (inputJet t.order t.component h) p = inputJet (shiftOrder i t.order) t.component h p := by
    unfold inputJet
    rw [partial_mixed_of_order]
    · fin_cases i <;> simp [shiftOrder]
    · apply (contDiffAt_pi.mp hh t.component).of_le
      exact_mod_cast Nat.add_le_add_right t.order.property 1
  have hprod : partialD i (t.run F h) p = t.coeff.run F p * partialD i (inputJet t.order t.component h) p +
      inputJet t.order t.component h p * partialD i (t.coeff.run F) p := by
    change partialD i (fun x => t.coeff.run F x * inputJet t.order t.component h x) p = _
    simp only [partialD, fderiv_fun_mul ha hb, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [hprod, hshift, t.coeff.partial_run_of_order i hF hn]
  simp only [Term.differentiate, Term.run, Fraction.run_lift]
  change _ = (t.coeff.derivative i).run F p * inputJet t.order t.component h p +
    t.coeff.run F p * inputJet (shiftOrder i t.order) t.component h p
  ring

private theorem rowPartial {j : ℕ} (ts : List (Term j j)) (i : Fin 2) {F : Surface} {h : Tensor} {p : Plane}
    (hF : ContDiffAt ℝ ((j+1 : ℕ) : WithTop ℕ∞) F p)
    (hh : ContDiffAt ℝ ((j+1 : ℕ) : WithTop ℕ∞) h p)
    (hn : ∀ t ∈ ts, value t.coeff.den F p ≠ 0) :
    partialD i (rowValue ts F h) p = rowValue (differentiateRow ts i) F h p := by
  have hF' : ContDiffAt ℝ ((1+j : ℕ) : WithTop ℕ∞) F p := by simpa [Nat.add_comm] using hF
  have hh' : ContDiffAt ℝ ((1+j : ℕ) : WithTop ℕ∞) h p := by simpa [Nat.add_comm] using hh
  induction ts with
  | nil => change fderiv ℝ (fun _ : Plane => (0:ℝ)) p _ = 0; simp
  | cons t ts ih =>
    have ht := hn t (by simp)
    have hts (u) (hu : u ∈ ts) := hn u (by simp [hu])
    have ht' := (smoothTerm t hF' hh' ht).differentiableAt (by norm_num)
    have hts' := (smoothRow ts hF' hh' hts).differentiableAt (by norm_num)
    have he : partialD i (rowValue (t::ts) F h) p = partialD i (t.run F h) p + partialD i (rowValue ts F h) p := by
      change fderiv ℝ (fun x => t.run F h x + rowValue ts F h x) p _ = _
      rw [fderiv_fun_add ht' hts']; rfl
    rw [he, termPartial t i hF hh ht, ih hts]
    change _ = (t.differentiate i).1.run F h p + ((t.differentiate i).2.run F h p + rowValue (differentiateRow ts i) F h p)
    ring

/-- A nonempty, finite linear sum of input jets with rational map-jet coefficients. -/
structure LinearFormula (j : ℕ) (f : LinearInput) where
  terms : List (Term j j)
  nonempty : terms ≠ []
  correct : ∀ (F : Surface) (h : Tensor) (p : Plane), ContDiffAt ℝ (j : WithTop ℕ∞) F p →
    ContDiffAt ℝ (j : WithTop ℕ∞) h p →
    (∀ t ∈ terms, value t.coeff.den F p ≠ 0) → rowValue terms F h p = f F h p

def LinearFormula.input (k : Fin 3) : LinearFormula 0 (fun _ h x => h x k) where
  terms := [⟨⟨(0,0), by decide⟩, k, ⟨1,1⟩⟩]
  nonempty := by simp
  correct F h p _ _ _ := by simp [rowValue, Term.run, Fraction.run, value, inputJet, mixedD]

def LinearFormula.lift {j : ℕ} {f : LinearInput} (a : LinearFormula j f) : LinearFormula (j+1) f where
  terms := a.terms.map fun t => ⟨liftOrder t.order, t.component, t.coeff.lift⟩
  nonempty := by simpa using a.nonempty
  correct F h p hF hh hn := by
    have hg (t) (ht : t ∈ a.terms) : value t.coeff.den F p ≠ 0 := by
      have g := hn _ (List.mem_map_of_mem (f := fun t : Term j j =>
        (⟨liftOrder t.order, t.component, t.coeff.lift⟩ : Term (j+1) (j+1))) ht)
      simpa only [Fraction.lift, value_lift] using g
    rw [← a.correct F h p (hF.of_le (by exact_mod_cast Nat.le_succ j)) (hh.of_le (by exact_mod_cast Nat.le_succ j)) hg]
    simp only [rowValue, List.map_map, Function.comp_def, Term.run, Fraction.run_lift]
    rfl

def LinearFormula.add {j : ℕ} {f g : LinearInput} (a : LinearFormula j f) (b : LinearFormula j g) :
    LinearFormula j (fun F h x => f F h x + g F h x) where
  terms := a.terms ++ b.terms
  nonempty := by simp [a.nonempty]
  correct F h p hF hh hn := by
    simp only [List.mem_append, or_imp, forall_and] at hn
    simp only [rowValue, List.map_append, List.sum_append]
    exact congrArg₂ (·+·) (a.correct F h p hF hh hn.1) (b.correct F h p hF hh hn.2)

def LinearFormula.smul {j : ℕ} {f : Surface → Scalar} {g : LinearInput} (a : Formula j f) (b : LinearFormula j g) :
    LinearFormula j (fun F h x => f F x * g F h x) where
  terms := b.terms.map fun t => { t with coeff := a.fraction.mul t.coeff }
  nonempty := by simpa using b.nonempty
  correct F h p hF hh hn := by
    have hg (t : Term j j) (ht : t ∈ b.terms) : value a.fraction.den F p ≠ 0 ∧ value t.coeff.den F p ≠ 0 := by
      have g := hn _ (List.mem_map_of_mem (f := fun t : Term j j => { t with coeff := a.fraction.mul t.coeff }) ht)
      simpa only [Fraction.mul, value_mul, mul_ne_zero_iff] using g
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil b.terms b.nonempty
    rw [← a.correct F p hF (hg t ht).1, ← b.correct F h p hF hh (fun u hu => (hg u hu).2)]
    simp only [rowValue, List.map_map, Function.comp_def, Term.run, Fraction.run_mul, mul_assoc]
    induction b.terms with
    | nil => simp
    | cons u us ih => simp [mul_add, ih]

def LinearFormula.diff {j : ℕ} {f : LinearInput} (a : LinearFormula j f) (i : Fin 2) :
    LinearFormula (j+1) (fun F h => partialD i (f F h)) where
  terms := differentiateRow a.terms i
  nonempty := by
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil a.terms a.nonempty
    have : (u.differentiate i).2 ∈ differentiateRow a.terms i := List.mem_flatMap.mpr ⟨u,hu,by simp⟩
    intro he; simp [he] at this
  correct F h p hF hh hn := by
    have hF₀ := hF.of_le (by exact_mod_cast Nat.le_succ j : (j : WithTop ℕ∞) ≤ _)
    have hh₀ := hh.of_le (by exact_mod_cast Nat.le_succ j : (j : WithTop ℕ∞) ≤ _)
    have hvalid := (differentiateRow_valid a.terms i F p).mp hn
    have hloc : ∀ᶠ x in nhds p, ∀ t ∈ a.terms, value t.coeff.den F x ≠ 0 := by
      classical
      simp_rw [← List.mem_toFinset (l := a.terms)]
      apply (Filter.eventually_all_finset a.terms.toFinset).mpr
      intro t ht
      have hc := (smooth_value_of_order t.coeff.den 0 (by simpa using hF₀)).continuousAt
      exact hc.eventually_ne (hvalid t (by simpa using ht))
    have heq : rowValue a.terms F h =ᶠ[nhds p] f F h := by
      filter_upwards [hF₀.eventually (by simp), hh₀.eventually (by simp), hloc] with x hx hhx hnx
      exact a.correct F h x hx hhx hnx
    rw [← rowPartial a.terms i hF hh hvalid]
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L (if i = 0 then (1,0) else (0,1))) heq.fderiv_eq
end HyperbolicPlane.JetAlgebra
