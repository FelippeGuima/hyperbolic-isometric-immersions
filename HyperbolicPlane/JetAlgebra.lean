import HyperbolicPlane.DifferentialInverse

/-! Total derivatives of the positive-order jet variables used by Proposition 5.1. -/

noncomputable section
open scoped ContDiff BigOperators
open MvPolynomial
namespace HyperbolicPlane.JetAlgebra

open DifferentialInverse (Scalar SmoothAt)

private theorem smooth_iterate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} {p : Plane} (i : Fin 2) (k n : ℕ)
    (hf : ContDiffAt ℝ ((n + k : ℕ) : WithTop ℕ∞) f p) :
    ContDiffAt ℝ (n : WithTop ℕ∞) ((partialD i)^[k] f) p := by
  induction k generalizing n with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h := ih (n + 1) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hf)
    exact (h.fderiv_right (m := n) (by simp)).clm_apply contDiffAt_const

theorem smooth_mixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Plane → E}
    {p : Plane} (hf : ContDiffAt ℝ ∞ f p) (t x : ℕ) : ContDiffAt ℝ ∞ (mixedD t x f) p :=
  contDiffAt_infty.mpr fun n => smooth_iterate 0 t n (smooth_iterate 1 x (n+t)
    (contDiffAt_infty.mp hf _))

private theorem partial_commute_two {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} {p : Plane} (hf : ContDiffAt ℝ 2 f p) (i j : Fin 2) :
    partialD i (partialD j f) p = partialD j (partialD i f) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hSym := hf.isSymmSndFDerivAt (by simp)
  unfold partialD
  simp only [fderiv_clm_apply hd (differentiableAt_const _), fderiv_const_apply,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact hSym _ _

private theorem commute_iterate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i j : Fin 2) (k : ℕ) {f : Plane → E} {p : Plane}
    (hf : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f p) :
    partialD i ((partialD j)^[k] f) p = (partialD j)^[k] (partialD i f) p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have htwo : ContDiffAt ℝ 2 ((partialD j)^[k] f) p :=
      smooth_iterate j k 2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hf)
    rw [partial_commute_two htwo]
    have hlow : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f p := hf.of_le (by exact_mod_cast Nat.le_succ _)
    have heq : partialD i ((partialD j)^[k] f) =ᶠ[nhds p] (partialD j)^[k] (partialD i f) :=
      (hlow.eventually (by simp)).mono fun _ hx => ih hx
    exact congrArg (fun A : Plane →L[ℝ] E => A (if j = 0 then (1,0) else (0,1))) heq.fderiv_eq

private theorem smooth_mixed_of_order {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} {p : Plane} (n t x : ℕ)
    (hf : ContDiffAt ℝ ((n + t + x : ℕ) : WithTop ℕ∞) f p) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (mixedD t x f) p :=
  smooth_iterate 0 t n (smooth_iterate 1 x (n+t) hf)

/-- Add a derivative in either coordinate while keeping the source order t then x. -/
theorem partial_mixed_of_order {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Plane → E}
    {p : Plane} (t x : ℕ) (i : Fin 2) (hf : ContDiffAt ℝ ((t + x + 1 : ℕ) : WithTop ℕ∞) f p) :
    partialD i (mixedD t x f) p = mixedD (t + if i = 0 then 1 else 0)
      (x + if i = 0 then 0 else 1) f p := by
  fin_cases i
  · simp [mixedD, Function.iterate_succ_apply']
  · have h := commute_iterate 1 0 t (f := (partialD 1)^[x] f) (p := p)
      (smooth_iterate 1 x (t+1) (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hf))
    simpa [mixedD, Function.iterate_succ_apply'] using h

theorem partial_mixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Plane → E}
    {p : Plane} (hf : ContDiffAt ℝ ∞ f p) (t x : ℕ) (i : Fin 2) :
    partialD i (mixedD t x f) p = mixedD (t + if i = 0 then 1 else 0)
      (x + if i = 0 then 0 else 1) f p :=
  partial_mixed_of_order t x i (contDiffAt_infty.mp hf _)

/-- Reindex an existing positive jet into one larger jet space. -/
def liftVar {j : ℕ} (v : JetVar j) : JetVar (j+1) :=
  let t := v.1.val.val.1
  let x := v.1.val.val.2
  (⟨⟨(t.castSucc, x.castSucc), Nat.le_step v.1.val.property⟩, v.1.property⟩, v.2)

/-- The jet appearing when a positive-order coordinate is differentiated. -/
def shiftVar {j : ℕ} (i : Fin 2) (v : JetVar j) : JetVar (j+1) :=
  let t := v.1.val.val.1
  let x := v.1.val.val.2
  if i = 0 then
    (⟨⟨(t.succ, x.castSucc), by have := v.1.val.property; dsimp [t,x] at *; omega⟩,
      by simp [t,x]⟩, v.2)
  else
    (⟨⟨(t.castSucc, x.succ), by have := v.1.val.property; dsimp [t,x] at *; omega⟩,
      by simp [t,x]⟩, v.2)

@[simp] theorem jet_liftVar {j : ℕ} (F : Surface) (p : Plane) (v : JetVar j) :
    jet (j+1) F p (liftVar v) = jet j F p v := rfl

theorem smooth_jet {j : ℕ} {F : Surface} {p : Plane} (hF : ContDiffAt ℝ ∞ F p) (v : JetVar j) :
    SmoothAt (fun q => jet j F q v) p :=
  (contDiffAt_piLp 2).mp (smooth_mixed hF _ _) _

theorem smooth_jet_of_order {j : ℕ} {F : Surface} {p : Plane} (n : ℕ)
    (hF : ContDiffAt ℝ ((n + j : ℕ) : WithTop ℕ∞) F p) (v : JetVar j) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (fun q => jet j F q v) p := by
  apply (contDiffAt_piLp 2).mp (smooth_mixed_of_order n v.1.val.val.1.val v.1.val.val.2.val ?_) v.2
  apply hF.of_le
  exact_mod_cast (show n + v.1.val.val.1.val + v.1.val.val.2.val ≤ n + j by have := v.1.val.property; omega)

theorem partial_jet_of_order {j : ℕ} {F : Surface} {p : Plane} (hF : ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞) F p)
    (i : Fin 2) (v : JetVar j) :
    partialD i (fun q => jet j F q v) p = jet (j+1) F p (shiftVar i v) := by
  let t := v.1.val.val.1.val
  let x := v.1.val.val.2.val
  let L : Ambient →L[ℝ] ℝ := PiLp.proj 2 _ v.2
  have htx : t + x ≤ j := v.1.val.property
  have hder : ContDiffAt ℝ ((t + x + 1 : ℕ) : WithTop ℕ∞) F p :=
    hF.of_le (by exact_mod_cast (Nat.add_le_add_right htx 1))
  have hdiff := (smooth_mixed_of_order 1 t x (by simpa [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm]
    using hder)).differentiableAt (by norm_num)
  have hmap : partialD i (fun q => jet j F q v) p = L (partialD i (mixedD t x F) p) := by
    unfold partialD
    change (fderiv ℝ (L ∘ mixedD t x F) p) _ = _
    rw [fderiv_comp _ L.differentiableAt hdiff, L.fderiv]
    rfl
  rw [hmap, partial_mixed_of_order t x i hder]
  fin_cases i <;> simp [shiftVar, jet, t, x, L]

theorem partial_jet {j : ℕ} {F : Surface} {p : Plane} (hF : ContDiffAt ℝ ∞ F p)
    (i : Fin 2) (v : JetVar j) :
    partialD i (fun q => jet j F q v) p = jet (j+1) F p (shiftVar i v) :=
  partial_jet_of_order (contDiffAt_infty.mp hF _) i v

abbrev Polynomial (j : ℕ) := MvPolynomial (JetVar j) ℝ

def value {j : ℕ} (P : Polynomial j) (F : Surface) (p : Plane) : ℝ := eval (jet j F p) P

/-- Formal total derivative in direction i: each formal partial is multiplied by
the next positive jet and the old variables are embedded in order j+1. -/
def horizontal {j : ℕ} (i : Fin 2) (P : Polynomial j) : Polynomial (j+1) :=
  ∑ v : JetVar j, rename liftVar (pderiv v P) * X (shiftVar i v)

@[simp] theorem value_lift {j : ℕ} (P : Polynomial j) (F : Surface) (p : Plane) :
    value (rename liftVar P) F p = value P F p := by
  simp only [value, eval_rename]
  rfl

@[simp] theorem horizontal_C (j : ℕ) (i : Fin 2) (c : ℝ) :
    horizontal (j := j) i (C c) = 0 := by simp [horizontal]

@[simp] theorem horizontal_add {j : ℕ} (i : Fin 2) (P Q : Polynomial j) :
    horizontal i (P+Q) = horizontal i P + horizontal i Q := by
  simp [horizontal, add_mul, Finset.sum_add_distrib]

@[simp] theorem horizontal_X {j : ℕ} (i : Fin 2) (v : JetVar j) :
    horizontal i (X v) = X (shiftVar i v) := by
  classical
  unfold horizontal
  rw [Finset.sum_eq_single v]
  · simp
  · intro k _ hkv
    rw [pderiv_X_of_ne hkv.symm]
    simp
  · simp

theorem horizontal_mul {j : ℕ} (i : Fin 2) (P Q : Polynomial j) :
    horizontal i (P*Q) =
      horizontal i P * rename liftVar Q + rename liftVar P * horizontal i Q := by
  simp only [horizontal, pderiv_mul, map_add, map_mul, Finset.sum_mul, Finset.mul_sum,
    add_mul, Finset.sum_add_distrib]
  apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;> intros <;> ac_rfl

theorem smooth_value_of_order {j : ℕ} (P : Polynomial j) {F : Surface} {p : Plane}
    (n : ℕ) (hF : ContDiffAt ℝ ((n + j : ℕ) : WithTop ℕ∞) F p) : ContDiffAt ℝ (n : WithTop ℕ∞) (value P F) p := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    change ContDiffAt ℝ (n : WithTop ℕ∞) (fun x => eval (jet j F x) (C c)) p
    simp only [eval_C]
    exact contDiffAt_const
  | add P Q ihP ihQ =>
    change ContDiffAt ℝ (n : WithTop ℕ∞) (fun x => eval (jet j F x) (P+Q)) p
    simp only [map_add]
    exact ihP.add ihQ
  | mul_X P v ih =>
    change ContDiffAt ℝ (n : WithTop ℕ∞) (fun x => eval (jet j F x) (P * X v)) p
    simp only [map_mul, eval_X]
    exact ih.mul (smooth_jet_of_order n hF v)

theorem smooth_value {j : ℕ} (P : Polynomial j) {F : Surface} {p : Plane}
    (hF : ContDiffAt ℝ ∞ F p) : SmoothAt (value P F) p :=
  contDiffAt_infty.mpr fun n => smooth_value_of_order P n (contDiffAt_infty.mp hF _)

private theorem partial_add {f g : Scalar} {p : Plane} (i : Fin 2) (hf : SmoothAt f p) (hg : SmoothAt g p) :
    partialD i (fun x => f x + g x) p = partialD i f p + partialD i g p := by
  simp only [partialD, fderiv_fun_add (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp)),
    ContinuousLinearMap.add_apply]

private theorem partial_mul {f g : Scalar} {p : Plane} (i : Fin 2) (hf : SmoothAt f p) (hg : SmoothAt g p) :
    partialD i (fun x => f x * g x) p = f p * partialD i g p + g p * partialD i f p := by
  simp only [partialD, fderiv_fun_mul (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp)),
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

private theorem partial_add_diff {f g : Scalar} {p : Plane} (i : Fin 2)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialD i (fun x => f x + g x) p = partialD i f p + partialD i g p := by
  simp only [partialD, fderiv_fun_add hf hg, ContinuousLinearMap.add_apply]

private theorem partial_mul_diff {f g : Scalar} {p : Plane} (i : Fin 2)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialD i (fun x => f x * g x) p = f p * partialD i g p + g p * partialD i f p := by
  simp only [partialD, fderiv_fun_mul hf hg, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]

@[simp] theorem value_add {j : ℕ} (P Q : Polynomial j) (F : Surface) (p : Plane) :
    value (P+Q) F p = value P F p + value Q F p := eval_add

@[simp] theorem value_mul {j : ℕ} (P Q : Polynomial j) (F : Surface) (p : Plane) :
    value (P*Q) F p = value P F p * value Q F p := eval_mul

@[simp] theorem value_X {j : ℕ} (v : JetVar j) (F : Surface) (p : Plane) :
    value (X v) F p = jet j F p v := eval_X _

/-- The formal total derivative evaluates to the physical partial derivative on
the manuscript's actual mixed jet, including angular derivatives past t derivatives. -/
theorem partial_value_of_order {j : ℕ} (i : Fin 2) (P : Polynomial j) {F : Surface} {p : Plane}
    (hF : ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞) F p) :
    partialD i (value P F) p = value (horizontal i P) F p := by
  have hF' : ContDiffAt ℝ ((1 + j : ℕ) : WithTop ℕ∞) F p := by simpa [Nat.add_comm] using hF
  have hd (Q : Polynomial j) := (smooth_value_of_order Q 1 hF').differentiableAt (by norm_num)
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [horizontal_C]
    change fderiv ℝ (fun x => eval (jet j F x) (C c)) p _ = eval (jet (j+1) F p) 0
    simp
  | add P Q ihP ihQ =>
    have heq : value (P+Q) F = fun x => value P F x + value Q F x := funext (value_add P Q F)
    rw [horizontal_add, heq, partial_add_diff i (hd P) (hd Q), ihP, ihQ, value_add]
  | mul_X P v ih =>
    have heq : value (P * X v) F = fun x => value P F x * jet j F x v :=
      funext fun x => by rw [value_mul, value_X]
    rw [horizontal_mul, horizontal_X, heq, partial_mul_diff i (hd P) ((smooth_jet_of_order 1 hF' v).differentiableAt (by norm_num)),
      ih, partial_jet_of_order hF, value_add, value_mul, value_mul, value_lift, value_lift, value_X, value_X]
    ring

theorem partial_value {j : ℕ} (i : Fin 2) (P : Polynomial j) {F : Surface} {p : Plane}
    (hF : ContDiffAt ℝ ∞ F p) :
    partialD i (value P F) p = value (horizontal i P) F p :=
  partial_value_of_order i P (contDiffAt_infty.mp hF _)

/-- Fractions retain their specified denominator even if their numerator vanishes. -/
structure Fraction (j : ℕ) where
  num : Polynomial j
  den : Polynomial j

def Fraction.run {j : ℕ} (r : Fraction j) (F : Surface) (p : Plane) : ℝ :=
  value r.num F p / value r.den F p

def Fraction.derivative {j : ℕ} (i : Fin 2) (r : Fraction j) : Fraction (j+1) where
  num := horizontal i r.num * rename liftVar r.den - rename liftVar r.num * horizontal i r.den
  den := rename liftVar r.den ^ 2

@[simp] theorem derivative_den {j : ℕ} (r : Fraction j) (i : Fin 2) (F : Surface) (p : Plane) :
    value (r.derivative i).den F p = value r.den F p ^ 2 := by
  change eval (jet (j+1) F p) ((rename liftVar r.den) ^ 2) = _
  rw [map_pow]
  rw [show eval (jet (j+1) F p) (rename liftVar r.den) = _ from value_lift r.den F p]

theorem Fraction.smooth_run {j : ℕ} (r : Fraction j) {F : Surface} {p : Plane}
    (hF : ContDiffAt ℝ ∞ F p) (hne : value r.den F p ≠ 0) : SmoothAt (r.run F) p :=
  (smooth_value r.num hF).div (smooth_value r.den hF) hne

/-- The quotient rule is valid wherever the stored polynomial denominator is nonzero. -/
theorem Fraction.partial_run_of_order {j : ℕ} (r : Fraction j) (i : Fin 2) {F : Surface} {p : Plane}
    (hF : ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞) F p) (hne : value r.den F p ≠ 0) :
    partialD i (r.run F) p = (r.derivative i).run F p := by
  have hF' : ContDiffAt ℝ ((1 + j : ℕ) : WithTop ℕ∞) F p := by simpa [Nat.add_comm] using hF
  have hB := (smooth_value_of_order r.den 1 hF').differentiableAt (by norm_num)
  have hr : DifferentiableAt ℝ (r.run F) p :=
    (((smooth_value_of_order r.num 1 hF').div (smooth_value_of_order r.den 1 hF') hne).differentiableAt (by norm_num))
  let A := value r.num F
  let B := value r.den F
  have heq : ((r.run F) * B) =ᶠ[nhds p] A := by
    filter_upwards [hB.continuousAt.eventually_ne hne] with x hx
    exact div_mul_cancel₀ _ hx
  have hp : partialD i (r.run F * B) p = partialD i A p :=
    congrArg (fun L : Plane →L[ℝ] ℝ => L (if i = 0 then (1,0) else (0,1))) heq.fderiv_eq
  have prod_rule : partialD i (r.run F * B) p =
      r.run F p * partialD i B p + B p * partialD i (r.run F) p := by
    simp [partialD, fderiv_mul (c := r.run F) hr hB, B]
  rw [prod_rule] at hp
  dsimp only [A, B] at hp
  rw [partial_value_of_order i _ hF, partial_value_of_order i _ hF] at hp
  simp only [Fraction.run, Fraction.derivative, value, map_sub, map_mul, map_pow, eval_rename,
    Function.comp_def, jet_liftVar] at hp ⊢
  change eval (jet j F p) r.den ≠ 0 at hne
  field_simp [hne] at hp ⊢
  linear_combination hp

theorem Fraction.partial_run {j : ℕ} (r : Fraction j) (i : Fin 2) {F : Surface} {p : Plane}
    (hF : ContDiffAt ℝ ∞ F p) (hne : value r.den F p ≠ 0) :
    partialD i (r.run F) p = (r.derivative i).run F p :=
  r.partial_run_of_order i (contDiffAt_infty.mp hF _) hne

def Fraction.lift {j : ℕ} (r : Fraction j) : Fraction (j+1) :=
  ⟨rename liftVar r.num, rename liftVar r.den⟩

@[simp] theorem Fraction.run_lift {j : ℕ} (r : Fraction j) (F : Surface) (p : Plane) :
    r.lift.run F p = r.run F p := by simp [Fraction.lift, Fraction.run]

def Fraction.zero (j : ℕ) : Fraction j := ⟨0, 1⟩

def Fraction.add {j : ℕ} (r s : Fraction j) : Fraction j :=
  ⟨r.num * s.den + s.num * r.den, r.den * s.den⟩

def Fraction.mul {j : ℕ} (r s : Fraction j) : Fraction j := ⟨r.num * s.num, r.den * s.den⟩

/-- Inversion keeps both original polynomial factors in the new denominator,
so a successful denominator check certifies both the input and the reciprocal. -/
def Fraction.inv {j : ℕ} (r : Fraction j) : Fraction j := ⟨r.den ^ 2, r.num * r.den⟩

@[simp] theorem Fraction.run_zero (j : ℕ) (F : Surface) (p : Plane) :
    (Fraction.zero j).run F p = 0 := by simp [Fraction.run, Fraction.zero, value]

theorem Fraction.run_add {j : ℕ} (r s : Fraction j) (F : Surface) (p : Plane)
    (hr : value r.den F p ≠ 0) (hs : value s.den F p ≠ 0) :
    (r.add s).run F p = r.run F p + s.run F p := by
  simp only [Fraction.run, Fraction.add, value_add, value_mul]
  field_simp

theorem Fraction.run_mul {j : ℕ} (r s : Fraction j) (F : Surface) (p : Plane) :
    (r.mul s).run F p = r.run F p * s.run F p := by
  simp only [Fraction.run, Fraction.mul, value_mul]
  exact mul_div_mul_comm _ _ _ _

theorem Fraction.run_inv {j : ℕ} (r : Fraction j) (F : Surface) (p : Plane)
    (hne : value (r.inv.den) F p ≠ 0) : r.inv.run F p = (r.run F p)⁻¹ := by
  have hguard : value r.num F p * value r.den F p ≠ 0 := by simpa [Fraction.inv] using hne
  obtain ⟨hn, hd⟩ := mul_ne_zero_iff.mp hguard
  change eval _ (_ ^ 2) / value (r.num * r.den) F p = _
  rw [map_pow, value_mul]
  change value r.den F p ^ 2 / _ = (value r.num F p / value r.den F p)⁻¹
  field_simp

/-- A linear differential term is a rational coefficient multiplying one tensor jet. -/
structure Term (q j : ℕ) where
  order : Multi q
  component : Fin 3
  coeff : Fraction j

def inputJet {q : ℕ} (a : Multi q) (k : Fin 3) (h : Tensor) : Scalar :=
  mixedD a.val.1.val a.val.2.val (fun x => h x k)

def Term.run {q j : ℕ} (t : Term q j) (F : Surface) (h : Tensor) : Scalar :=
  fun x => t.coeff.run F x * inputJet t.order t.component h x

def liftOrder {q : ℕ} (a : Multi q) : Multi (q+1) :=
  ⟨(a.val.1.castSucc, a.val.2.castSucc), Nat.le_step a.property⟩

def shiftOrder {q : ℕ} (i : Fin 2) (a : Multi q) : Multi (q+1) :=
  if i = 0 then ⟨(a.val.1.succ, a.val.2.castSucc), by have := a.property; simp; omega⟩
  else ⟨(a.val.1.castSucc, a.val.2.succ), by have := a.property; simp; omega⟩

/-- Differentiating a linear term gives the differentiated coefficient times the
old input jet and the lifted old coefficient times the differentiated input jet. -/
def Term.differentiate {q j : ℕ} (t : Term q j) (i : Fin 2) : Term (q+1) (j+1) × Term (q+1) (j+1) :=
  (⟨liftOrder t.order, t.component, t.coeff.derivative i⟩,
    ⟨shiftOrder i t.order, t.component, t.coeff.lift⟩)

theorem Term.partial_run {q j : ℕ} (t : Term q j) (i : Fin 2) {F : Surface} {h : Tensor} {p : Plane}
    (hF : ContDiffAt ℝ ∞ F p) (hh : ContDiffAt ℝ ∞ h p) (hne : value t.coeff.den F p ≠ 0) :
    partialD i (t.run F h) p = (t.differentiate i).1.run F h p + (t.differentiate i).2.run F h p := by
  have hin := contDiffAt_pi.mp hh t.component
  have hjet : SmoothAt (inputJet t.order t.component h) p := smooth_mixed hin _ _
  change partialD i (fun x => t.coeff.run F x * inputJet t.order t.component h x) p = _
  rw [partial_mul i (t.coeff.smooth_run hF hne) hjet, t.coeff.partial_run i hF hne]
  have hshift : partialD i (inputJet t.order t.component h) p =
      inputJet (shiftOrder i t.order) t.component h p := by
    unfold inputJet
    rw [partial_mixed hin]
    fin_cases i <;> simp [shiftOrder]
  rw [hshift]
  simp only [Term.differentiate, Term.run, Fraction.run_lift]
  change _ = (t.coeff.derivative i).run F p * inputJet t.order t.component h p +
    t.coeff.run F p * inputJet (shiftOrder i t.order) t.component h p
  ring

/-- A table entry keeps its term's denominator even when the input jet does not match,
so storage has a common domain of definition for every entry of a row. -/
def Term.entry {q j : ℕ} (t : Term q j) (a : Multi q) (k : Fin 3) : Fraction j :=
  ⟨if a = t.order ∧ k = t.component then t.coeff.num else 0, t.coeff.den⟩

def collect {q j : ℕ} (ts : List (Term q j)) (a : Multi q) (k : Fin 3) : Fraction j :=
  ts.foldr (fun t acc => (t.entry a k).add acc) (Fraction.zero j)

def toOperator {q j : ℕ} (rows : Fin 4 → List (Term q j)) : RationalOperator q j where
  num a k r := (collect (rows r) a k).num
  den a k r := (collect (rows r) a k).den

/-- The stored denominator of every table entry is exactly the product of the row's denominators. -/
theorem collect_den {q j : ℕ} (ts : List (Term q j)) (a : Multi q) (k : Fin 3) (F : Surface) (p : Plane) :
    value (collect ts a k).den F p = (ts.map (fun t => value t.coeff.den F p)).prod := by
  induction ts with
  | nil => simp [collect, Fraction.zero, value]
  | cons t ts ih =>
    change value (t.coeff.den * (collect ts a k).den) F p = _
    rw [value_mul, ih]
    rfl

private theorem term_entry_sum {q j : ℕ} (t : Term q j) (F : Surface) (h : Tensor) (p : Plane) :
    (∑ a : Multi q, ∑ k : Fin 3, (t.entry a k).run F p * inputJet a k h p) = t.run F h p := by
  classical
  rw [Finset.sum_eq_single t.order]
  · rw [Finset.sum_eq_single t.component]
    · simp [Term.entry, Fraction.run, Term.run]
    · intro k _ hk; simp [Term.entry, hk, Fraction.run, value]
    · simp
  · intro a _ ha; simp [Term.entry, ha, Fraction.run, value]
  · simp

theorem collect_run {q j : ℕ} (ts : List (Term q j)) (F : Surface) (h : Tensor) (p : Plane)
    (hden : ∀ t ∈ ts, value t.coeff.den F p ≠ 0) :
    (∑ a : Multi q, ∑ k : Fin 3, (collect ts a k).run F p * inputJet a k h p) =
      (ts.map (fun t => t.run F h p)).sum := by
  induction ts with
  | nil => simp [collect]
  | cons t ts ih =>
    have ht := hden t (by simp)
    have hts : ∀ u ∈ ts, value u.coeff.den F p ≠ 0 := fun u hu => hden u (by simp [hu])
    have hprod : (ts.map (fun u => value u.coeff.den F p)).prod ≠ 0 :=
      List.prod_ne_zero (by simpa using hts)
    have he (a : Multi q) (k : Fin 3) : (collect (t :: ts) a k).run F p =
        (t.entry a k).run F p + (collect ts a k).run F p :=
      Fraction.run_add _ _ _ _ ht ((collect_den ts a k F p).symm ▸ hprod)
    simp_rw [he, add_mul, Finset.sum_add_distrib]
    rw [term_entry_sum, ih hts]
    rfl

theorem toOperator_run {q j : ℕ} (rows : Fin 4 → List (Term q j)) (F : Surface) (h : Tensor) (p : Plane)
    (hden : ∀ r, ∀ t ∈ rows r, value t.coeff.den F p ≠ 0) (r : Fin 4) :
    (toOperator rows).run F h p r = ((rows r).map (fun t => t.run F h p)).sum :=
  collect_run (rows r) F h p (hden r)

def rowValue {q j : ℕ} (ts : List (Term q j)) (F : Surface) (h : Tensor) (p : Plane) : ℝ :=
  (ts.map (fun t => t.run F h p)).sum

def differentiateRow {q j : ℕ} (ts : List (Term q j)) (i : Fin 2) : List (Term (q+1) (j+1)) :=
  ts.flatMap fun t => [(t.differentiate i).1, (t.differentiate i).2]

theorem smooth_row {q j : ℕ} (ts : List (Term q j)) {F : Surface} {h : Tensor} {p : Plane}
    (hF : ContDiffAt ℝ ∞ F p) (hh : ContDiffAt ℝ ∞ h p) (hden : ∀ t ∈ ts, value t.coeff.den F p ≠ 0) :
    SmoothAt (rowValue ts F h) p := by
  induction ts with
  | nil => exact contDiffAt_const
  | cons t ts ih =>
    have ht := t.coeff.smooth_run hF (hden t (by simp))
    have hj := smooth_mixed (contDiffAt_pi.mp hh t.component) t.order.val.1.val t.order.val.2.val
    exact (ht.mul hj).add (ih (fun u hu => hden u (by simp [hu])))

theorem partial_rowValue {q j : ℕ} (ts : List (Term q j)) (i : Fin 2) {F : Surface} {h : Tensor} {p : Plane}
    (hF : ContDiffAt ℝ ∞ F p) (hh : ContDiffAt ℝ ∞ h p) (hden : ∀ t ∈ ts, value t.coeff.den F p ≠ 0) :
    partialD i (rowValue ts F h) p = rowValue (differentiateRow ts i) F h p := by
  induction ts with
  | nil =>
    change fderiv ℝ (fun _ : Plane => (0 : ℝ)) p _ = 0
    simp
  | cons t ts ih =>
    have hn := hden t (by simp)
    have hns : ∀ u ∈ ts, value u.coeff.den F p ≠ 0 := fun u hu => hden u (by simp [hu])
    have ht : SmoothAt (t.run F h) p := (t.coeff.smooth_run hF hn).mul
      (smooth_mixed (contDiffAt_pi.mp hh t.component) _ _)
    change partialD i (fun x => t.run F h x + rowValue ts F h x) p = _
    rw [partial_add i ht (smooth_row ts hF hh hns), t.partial_run i hF hh hn, ih hns]
    change _ = (t.differentiate i).1.run F h p + ((t.differentiate i).2.run F h p +
      rowValue (differentiateRow ts i) F h p)
    ring

theorem differentiateRow_valid {q j : ℕ} (ts : List (Term q j)) (i : Fin 2) (F : Surface) (p : Plane) :
    (∀ u ∈ differentiateRow ts i, value u.coeff.den F p ≠ 0) ↔
    ∀ t ∈ ts, value t.coeff.den F p ≠ 0 := by
  constructor
  · intro h t ht
    have h₁ : (t.differentiate i).2 ∈ differentiateRow ts i :=
      List.mem_flatMap.mpr ⟨t, ht, by simp⟩
    simpa only [Term.differentiate, Fraction.lift, value_lift] using h _ h₁
  · intro h u hu
    obtain ⟨t, ht, hu⟩ := List.mem_flatMap.mp hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · simpa only [Term.differentiate, derivative_den] using pow_ne_zero 2 (h t ht)
    · simpa only [Term.differentiate, Fraction.lift, value_lift] using h t ht

/-- A table denominator tests all coefficient denominators of its row. This
implication also holds for a row with no terms. -/
theorem collect_den_ne_zero {q j : ℕ} (ts : List (Term q j)) (a : Multi q) (k : Fin 3)
    (F : Surface) (p : Plane) :
    value (collect ts a k).den F p ≠ 0 ↔ ∀ t ∈ ts, value t.coeff.den F p ≠ 0 := by
  rw [collect_den]
  simp

open scoped Matrix

/-- A positive (t,x)-jet coordinate of the surface, as a polynomial generator. -/
def coordinate (j t x : ℕ) (hpos : 0 < t + x) (hle : t + x ≤ j) (i : Fin 4) : Polynomial j :=
  X (⟨⟨(⟨t, by omega⟩, ⟨x, by omega⟩), hle⟩, hpos⟩, i)

theorem coordinate_value (j t x : ℕ) (hpos : 0 < t + x) (hle : t + x ≤ j)
    (i : Fin 4) (F : Surface) (p : Plane) :
    value (coordinate j t x hpos hle i) F p = mixedD t x F p i := by
  exact eval_X _

/-- The coordinate polynomial matrix with columns Fₜ, Fₓ, Fₜₜ and 2Fₜₓ. -/
def framePolynomial : Matrix (Fin 4) (Fin 4) (Polynomial 2) := fun i =>
  ![coordinate 2 1 0 (by decide) (by decide) i, coordinate 2 0 1 (by decide) (by decide) i,
    coordinate 2 2 0 (by decide) (by decide) i, 2 * coordinate 2 1 1 (by decide) (by decide) i]

theorem eval_framePolynomial (F : Surface) (p : Plane) :
    (eval (jet 2 F p)).mapMatrix framePolynomial = Profiles.frameMatrix F p := by
  ext i j
  change value (framePolynomial i j) F p = _
  fin_cases j <;> simp [framePolynomial, Profiles.frameMatrix, value, coordinate, jet, mixedD,
    Function.iterate_succ_apply']

/-- The common Cramer denominator in the four coefficients of (5.15). -/
def frameDet : Polynomial 2 := framePolynomial.det

theorem frameDet_value (F : Surface) (p : Plane) :
    value frameDet F p = (Profiles.frameMatrix F p).det := by
  change eval (jet 2 F p) framePolynomial.det = _
  rw [RingHom.map_det, eval_framePolynomial]

/-- The four rational coefficients of the global frame relation, constructed inside
the exact order-two polynomial ring of the target. -/
def relationFraction (i : Fin 4) : Fraction 2 where
  num := (framePolynomial.adjugate *ᵥ (fun k => -coordinate 2 0 2 (by decide) (by decide) k)) i
  den := frameDet

theorem relationFraction_run (i : Fin 4) (F : Surface) (p : Plane) :
    (relationFraction i).run F p = Profiles.relation F p i := by
  let e := eval (jet 2 F p)
  have he : framePolynomial.adjugate.map e = (Profiles.frameMatrix F p).adjugate := by
    change e.mapMatrix framePolynomial.adjugate = _
    rw [RingHom.map_adjugate, eval_framePolynomial]
  have hvec : e ∘ (fun k => -coordinate 2 0 2 (by decide) (by decide) k) =
      fun k => -Profiles.dx (Profiles.dx F) p k := by
    ext k
    simp [e, coordinate, jet, mixedD, Function.iterate_succ_apply']
  change e ((framePolynomial.adjugate *ᵥ _) i) / value frameDet F p = _
  rw [frameDet_value, RingHom.map_mulVec, he, hvec]
  simp [Profiles.relation, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mulVec, div_eq_inv_mul]

/-- A coefficient expression with a verified rational representation of order j.
The representation applies at points of finite Cʲ regularity and checks its actual
stored denominator. -/
structure Formula (j : ℕ) (f : Surface → Scalar) where
  fraction : Fraction j
  correct : ∀ (F : Surface) (p : Plane), ContDiffAt ℝ (j : WithTop ℕ∞) F p →
    value fraction.den F p ≠ 0 → fraction.run F p = f F p

def Formula.lift {j : ℕ} {f : Surface → Scalar} (a : Formula j f) : Formula (j+1) f where
  fraction := a.fraction.lift
  correct F p hF hden := by
    rw [Fraction.run_lift]
    apply a.correct F p (hF.of_le (by exact_mod_cast Nat.le_succ j))
    simpa only [Fraction.lift, value_lift] using hden

def Formula.add {j : ℕ} {f g : Surface → Scalar} (a : Formula j f) (b : Formula j g) :
    Formula j (fun F x => f F x + g F x) where
  fraction := a.fraction.add b.fraction
  correct F p hF hden := by
    obtain ⟨ha, hb⟩ : value a.fraction.den F p ≠ 0 ∧ value b.fraction.den F p ≠ 0 := by
      simpa only [Fraction.add, value_mul, mul_ne_zero_iff] using hden
    rw [Fraction.run_add _ _ _ _ ha hb, a.correct F p hF ha, b.correct F p hF hb]

def Formula.mul {j : ℕ} {f g : Surface → Scalar} (a : Formula j f) (b : Formula j g) :
    Formula j (fun F x => f F x * g F x) where
  fraction := a.fraction.mul b.fraction
  correct F p hF hden := by
    obtain ⟨ha, hb⟩ : value a.fraction.den F p ≠ 0 ∧ value b.fraction.den F p ≠ 0 := by
      simpa only [Fraction.mul, value_mul, mul_ne_zero_iff] using hden
    rw [Fraction.run_mul, a.correct F p hF ha, b.correct F p hF hb]

def Formula.neg {j : ℕ} {f : Surface → Scalar} (a : Formula j f) : Formula j (fun F x => -f F x) where
  fraction := ⟨-a.fraction.num, a.fraction.den⟩
  correct F p hF hden := by
    change eval _ (-a.fraction.num) / _ = _
    rw [map_neg, neg_div, ← a.correct F p hF hden]
    rfl

def Formula.sub {j : ℕ} {f g : Surface → Scalar} (a : Formula j f) (b : Formula j g) :
    Formula j (fun F x => f F x - g F x) :=
  a.add b.neg

def Formula.inv {j : ℕ} {f : Surface → Scalar} (a : Formula j f) : Formula j (fun F x => (f F x)⁻¹) where
  fraction := a.fraction.inv
  correct F p hF hden := by
    have ha : value a.fraction.den F p ≠ 0 := (mul_ne_zero_iff.mp
      (show value a.fraction.num F p * value a.fraction.den F p ≠ 0 by simpa [Fraction.inv] using hden)).2
    rw [Fraction.run_inv _ _ _ hden, a.correct F p hF ha]

def Formula.div {j : ℕ} {f g : Surface → Scalar} (a : Formula j f) (b : Formula j g) :
    Formula j (fun F x => f F x / g F x) := by
  simpa only [div_eq_mul_inv] using a.mul b.inv

def Formula.const (j : ℕ) (c : ℝ) : Formula j (fun _ _ => c) where
  fraction := ⟨C c, 1⟩
  correct F p _ _ := by simp [Fraction.run, value]

def Formula.diff {j : ℕ} {f : Surface → Scalar} (a : Formula j f) (i : Fin 2) :
    Formula (j+1) (fun F => partialD i (f F)) where
  fraction := a.fraction.derivative i
  correct F p hF hden := by
    have ha : value a.fraction.den F p ≠ 0 := by simpa only [derivative_den, ne_eq, pow_eq_zero_iff,
      OfNat.ofNat_ne_zero, not_false_eq_true, and_true] using hden
    have hF₀ : ContDiffAt ℝ (j : WithTop ℕ∞) F p := hF.of_le (by exact_mod_cast Nat.le_succ j)
    have hreg : ContinuousAt (value a.fraction.den F) p :=
      (smooth_value_of_order a.fraction.den 0 (by simpa using hF₀)).continuousAt
    have hlocal : a.fraction.run F =ᶠ[nhds p] f F := by
      filter_upwards [hF₀.eventually (by simp), hreg.eventually_ne ha] with x hx hnx
      exact a.correct F x hx hnx
    rw [← a.fraction.partial_run_of_order i hF ha]
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L (if i = 0 then (1,0) else (0,1))) hlocal.fderiv_eq

def relationFormula (i : Fin 4) : Formula 2 (fun F p => Profiles.relation F p i) where
  fraction := relationFraction i
  correct F p _ _ := relationFraction_run i F p

def detQFormula : Formula 2 Profiles.detQ := by
  change Formula 2 (fun F p => Profiles.relation F p 2 - Profiles.relation F p 3 ^ 2)
  simp only [sq]
  exact (relationFormula 2).sub ((relationFormula 3).mul (relationFormula 3))

def covectorFormula (i : Fin 2) : Formula 3 (fun F x => Profiles.covectorNumerator F x i) := by
  let a := relationFormula 2
  let b := relationFormula 3
  let v := ((relationFormula 0).lift.sub (a.diff 0)).sub (b.diff 1)
  let w := (relationFormula 1).lift.sub (b.diff 0)
  by_cases hi : i = 0
  · subst i; exact v.sub (b.lift.mul w)
  · have hi' : i = 1 := by omega
    subst i; exact (a.lift.mul w).sub (b.lift.mul v)

def connectionFormula (i : Fin 2) : Formula 3 (fun F => DifferentialInverse.frameConnection F i) :=
  (covectorFormula i).div detQFormula.lift

/-- The cleared scalar curl has a rational representation using actual positive
map jets only through order four. -/
def curlFormula : Formula 4 Profiles.clearedCurl :=
  ((detQFormula.lift.lift.mul (((covectorFormula 1).diff 0).sub ((covectorFormula 0).diff 1))).sub
    ((detQFormula.diff 0).lift.mul (covectorFormula 1).lift)).add
    ((detQFormula.diff 1).lift.mul (covectorFormula 0).lift)

def angularFormula (k : ℕ) : Formula (4+k) (fun F => DifferentialInverse.angularJet (Profiles.clearedCurl F) k) :=
  match k with
  | 0 => curlFormula
  | k+1 => (angularFormula k).diff 1

end HyperbolicPlane.JetAlgebra
