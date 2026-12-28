import Manuscript.Order.Coefficients

/-! The order count of §5 before term collection. The bound for a
column allows an arbitrary input already involving F up to order m ≥ 2. -/
noncomputable section
open scoped ContDiff BigOperators Matrix
open Filter
namespace HyperbolicPlane.JetAlgebra.Order
open DifferentialInverse
open private columnMap normalizedColumn loweredInput frameInput from HyperbolicPlane.KernelCompiler

variable (J : ℕ)

theorem cov (i : Fin 2) {f : LinearInput} {q m : ℕ} (hm : 2 ≤ m)
    (hf : Row (regularRegion J) q m f) :
    Row (regularRegion J) (q+1) (m+1) (fun F h => covariant (frameConnection F) i (f F h)) :=
  (hf.diff i).add (Row.smul ((connection J i).up (by omega))
    (hf.up (by omega) (by omega)))

theorem contracted : Row (regularRegion J) 0 2 contractedInput := by
  let Z := regularRegion J
  have a := Row.smul (relation J 2) (Row.input Z 0 2 0)
  have b := Row.smul ((Coeff.const Z 2 2).mul (relation J 3)) (Row.input Z 0 2 1)
  have c := (a.add b).add (Row.input Z 0 2 2)
  convert Row.smul (Coeff.const Z 2 (1/2)) c using 1
  funext F h p
  unfold contractedInput
  ring

theorem column_row (j : ℕ) {q m : ℕ} {f : LinearInput} (hm : 2 ≤ m)
    (hf : Row (regularRegion J) q m f) :
    Row (regularRegion J) (q+j+1) (m+j+1) (fun F h => (columnMap j f F h).1) ∧
    Row (regularRegion J) (q+j+1) (m+j+1) (fun F h => (columnMap j f F h).2) := by
  induction j generalizing q m f with
  | zero =>
    have hd : Coeff (regularRegion J) 2 (fun F p => Profiles.detQ F p ^ 2) := by
      simpa only [sq] using (determinant J).mul (determinant J)
    have hdv := Row.smul (hd.up hm) hf
    exact ⟨cov J 1 hm hdv, (cov J 0 hm hdv).neg⟩
  | succ j ih =>
    have h := ih (by omega : 2 ≤ m+1) (cov J 1 hm hf)
    have h₁ := h.1.up (by omega : q+1+j+1 ≤ q+(j+1)+1) (by omega : m+1+j+1 ≤ m+(j+1)+1)
    have h₂ := h.2.up (by omega : q+1+j+1 ≤ q+(j+1)+1) (by omega : m+1+j+1 ≤ m+(j+1)+1)
    exact ⟨h₁.neg,(Row.smul ((angular J j).up (by omega))
      (hf.up (by omega) (by omega))).sub h₂⟩

theorem column_order (j : ℕ) (i : Fin 3) :
    let f : LinearInput := fun _ h p => h p i
    Row (regularRegion J) (j+1) (j+3) (fun F h => (columnMap j f F h).1) ∧
    Row (regularRegion J) (j+1) (j+3) (fun F h => (columnMap j f F h).2) := by
  simpa only [Nat.zero_add,show 2+j+1 = j+3 by omega] using
    column_row J j le_rfl (Row.input (regularRegion J) 0 2 i)

theorem normalized :
    Row (regularRegion J) (J+1) (2*J+5) (fun F h => (normalizedColumn J F h).1) ∧
    Row (regularRegion J) (J+1) (2*J+5) (fun F h => (normalizedColumn J F h).2) := by
  let Z := regularRegion J
  let g (j : ℕ) : LinearInput := fun F h =>
    angularJet (Profiles.clearedCurl F) j / jetSum J (Profiles.clearedCurl F) * contractedInput F h
  have hinv := (sumSq J).inv (fun _ _ _ _ _ _ hZ => hZ.2.2)
  have hg (j : ℕ) (hj : j ∈ Finset.range (J+1)) : Row Z 0 (4+J) (g j) := by
    have he := (angular J j).up (show 4+j ≤ 4+J by simp at hj; omega)
    simpa only [g,Pi.mul_apply,Pi.div_apply,div_eq_mul_inv] using
      Row.smul (he.mul hinv) ((contracted J).up le_rfl (by omega))
  have hc (j : ℕ) (hj : j ∈ Finset.range (J+1)) := column_row J j (by omega) (hg j hj)
  constructor
  · convert Row.sum (Z := Z) (q := J+1) (j := 2*J+5) (Finset.range (J+1))
      (fun j F h => (columnMap j (g j) F h).1)
      (fun j hj => (hc j hj).1.up (by simp at hj; omega) (by simp at hj; omega)) using 1
    funext F h p
    simp [normalizedColumn,inverseColumn,Prod.fst_sum,Finset.sum_apply,columnMap,g]
  · convert Row.sum (Z := Z) (q := J+1) (j := 2*J+5) (Finset.range (J+1))
      (fun j F h => (columnMap j (g j) F h).2)
      (fun j hj => (hc j hj).2.up (by simp at hj; omega) (by simp at hj; omega)) using 1
    funext F h p
    simp [normalizedColumn,inverseColumn,Prod.snd_sum,Finset.sum_apply,columnMap,g]

theorem lowered (i : Fin 2) : Row (regularRegion J) (J+1) (2*J+5) (loweredInput J i) := by
  obtain ⟨a,b⟩ := normalized J
  have h (k : Fin 4) := (relation J k).up (show 2 ≤ 2*J+5 by omega)
  have hv := (detInv J).up (show 2 ≤ 2*J+5 by omega)
  fin_cases i
  · convert Row.smul hv (a.sub (Row.smul (h 3) b)) using 1
    funext F u p
    simp [loweredInput,lowerQ,div_eq_inv_mul]
  · convert Row.smul hv ((Row.smul (h 2) b).sub (Row.smul (h 3) a)) using 1
    funext F u p
    simp [loweredInput,lowerQ,div_eq_inv_mul]

theorem data (i : Fin 4) : Row (regularRegion J) (J+2) (2*J+6) (frameInput J i) := by
  fin_cases i
  · exact (lowered J 0).up (by omega) (by omega)
  · exact (lowered J 1).up (by omega) (by omega)
  · have ht := ((lowered J 0).diff 0).sub
      (Row.smul (Coeff.const _ _ (1/2)) (Row.input _ _ _ 0))
    convert ht using 1
    funext F u p
    change partialD 0 (loweredInput J 0 F u) p - u p 0 / 2 =
      partialD 0 (loweredInput J 0 F u) p - (1/2)*u p 0
    ring
  · exact (((lowered J 1).diff 0).add ((lowered J 0).diff 1)).sub (Row.input _ _ _ 1)

theorem operator (i : Fin 4) :
    Row (regularRegion J) (J+2) (2*J+6) (fun F h p => localInverse J F h p i) :=
  Row.sum Finset.univ
    (fun a F h p => ((Profiles.frameMatrix F p).transpose)⁻¹ i a * frameInput J a F h p)
    (fun a _ => Row.smul ((frameInv J i a).up (by omega)) (data J a))

end HyperbolicPlane.JetAlgebra.Order
