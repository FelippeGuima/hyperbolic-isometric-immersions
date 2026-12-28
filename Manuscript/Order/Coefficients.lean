import Manuscript.Order.Bounds

/-! Arithmetic of the scalar inverse coefficients, with explicit map order. -/
noncomputable section
open scoped ContDiff BigOperators Matrix
open Filter
namespace HyperbolicPlane.JetAlgebra.Order
open DifferentialInverse
open private det_bound from HyperbolicPlane.KernelCompiler

variable (J : ℕ)

theorem relation (i : Fin 4) :
    Coeff (regularRegion J) 2 (fun F p => Profiles.relation F p i) :=
  ⟨⟨relationFormula i,det_bound J⟩⟩

theorem determinant : Coeff (regularRegion J) 2 Profiles.detQ := by
  change Coeff _ _ (fun F p => Profiles.relation F p 2 - Profiles.relation F p 3 ^ 2)
  simpa only [sq] using (relation J 2).sub ((relation J 3).mul (relation J 3))

theorem covector (i : Fin 2) :
    Coeff (regularRegion J) 3 (fun F p => Profiles.covectorNumerator F p i) := by
  have h (k : Fin 4) := (relation J k).up (show 2 ≤ 3 by decide)
  have v := ((h 0).sub ((relation J 2).diff 0)).sub ((relation J 3).diff 1)
  have w := (h 1).sub ((relation J 3).diff 0)
  fin_cases i
  · exact v.sub ((h 3).mul w)
  · exact ((h 2).mul w).sub ((h 3).mul v)

theorem detInv : Coeff (regularRegion J) 2 (fun F p => (Profiles.detQ F p)⁻¹) :=
  (determinant J).inv fun _ _ _ _ _ _ h => h.2.1

theorem connection (i : Fin 2) :
    Coeff (regularRegion J) 3 (fun F => frameConnection F i) := by
  simpa only [frameConnection,Pi.div_apply,div_eq_mul_inv] using
    (covector J i).mul ((detInv J).up (by decide))

theorem curl : Coeff (regularRegion J) 4 Profiles.clearedCurl :=
  ((((determinant J).up (by decide : 2 ≤ 4)).mul (((covector J 1).diff 0).sub
    ((covector J 0).diff 1))).sub ((((determinant J).diff 0).up (by decide)).mul
    ((covector J 1).up (by decide)))).add ((((determinant J).diff 1).up (by decide)).mul
      ((covector J 0).up (by decide)))

theorem angular (k : ℕ) :
    Coeff (regularRegion J) (4+k) (fun F => angularJet (Profiles.clearedCurl F) k) := by
  induction k with
  | zero => exact curl J
  | succ k ih => exact ih.diff 1

theorem sumSq :
    Coeff (regularRegion J) (4+J) (fun F => jetSum J (Profiles.clearedCurl F)) := by
  apply Coeff.sum
  intro k hk
  have h := (angular J k).up (show 4+k ≤ 4+J by simp at hk; omega)
  simpa only [sq] using h.mul h

theorem frameInv (i a : Fin 4) :
    Coeff (regularRegion J) 2 (fun F p => ((Profiles.frameMatrix F p).transpose)⁻¹ i a) := by
  refine ⟨⟨⟨⟨framePolynomial.transpose.adjugate i a,frameDet⟩,?_⟩,det_bound J⟩⟩
  intro F p _ _
  have he : (MvPolynomial.eval (jet 2 F p)).mapMatrix framePolynomial.transpose.adjugate =
      (Profiles.frameMatrix F p).transpose.adjugate := by
    rw [RingHom.map_adjugate]
    exact congrArg Matrix.adjugate (congrArg Matrix.transpose (eval_framePolynomial F p))
  change value (framePolynomial.transpose.adjugate i a) F p / value frameDet F p = _
  rw [frameDet_value, Matrix.inv_def, Matrix.det_transpose, Ring.inverse_eq_inv]
  have hi := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i a) he
  change value (framePolynomial.transpose.adjugate i a) F p = _ at hi
  rw [hi]
  simp [div_eq_inv_mul]

end HyperbolicPlane.JetAlgebra.Order
