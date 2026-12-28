import HyperbolicSpace.Definitions
import HyperbolicPlane.GuardedJets

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Rational compilation of the frame, scalar inverse columns and final reconstruction in §5.3. -/

noncomputable section
open scoped ContDiff BigOperators Matrix
open MvPolynomial
namespace HyperbolicPlane.JetAlgebra
open DifferentialInverse

private theorem det_bound (J : ℕ) : DenBound (regularRegion J) frameDet :=
  ⟨1, fun F p δ _ _ _ h => by simpa only [pow_one, frameDet_value] using h.1⟩

theorem relation_hasFormula (J : ℕ) (i : Fin 4) :
    HasFormula (regularRegion J) (fun F p => Profiles.relation F p i) :=
  ⟨2,⟨⟨relationFormula i,det_bound J⟩⟩⟩

theorem determinant_hasFormula (J : ℕ) : HasFormula (regularRegion J) Profiles.detQ := by
  change HasFormula _ (fun F p => Profiles.relation F p 2 - Profiles.relation F p 3 ^ 2)
  simpa only [sq] using
    (relation_hasFormula J 2).sub ((relation_hasFormula J 3).mul (relation_hasFormula J 3))

theorem covector_hasFormula (J : ℕ) (i : Fin 2) :
    HasFormula (regularRegion J) (fun F p => Profiles.covectorNumerator F p i) := by
  have a := relation_hasFormula J 2
  have b := relation_hasFormula J 3
  have v := ((relation_hasFormula J 0).sub (a.diff 0)).sub (b.diff 1)
  have w := (relation_hasFormula J 1).sub (b.diff 0)
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · exact v.sub (b.mul w)
  · exact (a.mul w).sub (b.mul v)

theorem detInv_hasFormula (J : ℕ) :
    HasFormula (regularRegion J) (fun F x => (Profiles.detQ F x)⁻¹) :=
  (determinant_hasFormula J).inv fun _ _ _ _ _ _ h => h.2.1

theorem connection_hasFormula (J : ℕ) (i : Fin 2) :
    HasFormula (regularRegion J) (fun F => frameConnection F i) := by
  simpa only [frameConnection, Pi.div_apply, div_eq_mul_inv] using
    (covector_hasFormula J i).mul (detInv_hasFormula J)

theorem curl_hasFormula (J : ℕ) : HasFormula (regularRegion J) Profiles.clearedCurl :=
  (((determinant_hasFormula J).mul (((covector_hasFormula J 1).diff 0).sub
    ((covector_hasFormula J 0).diff 1))).sub (((determinant_hasFormula J).diff 0).mul
    (covector_hasFormula J 1))).add (((determinant_hasFormula J).diff 1).mul (covector_hasFormula J 0))

theorem angular_hasFormula (J k : ℕ) :
    HasFormula (regularRegion J) (fun F => angularJet (Profiles.clearedCurl F) k) := by
  induction k with
  | zero => exact curl_hasFormula J
  | succ k ih => exact ih.diff 1

theorem sum_hasFormula (J : ℕ) :
    HasFormula (regularRegion J) (fun F => jetSum J (Profiles.clearedCurl F)) := by
  apply HasFormula.sum
  intro k _
  simpa only [sq] using (angular_hasFormula J k).mul (angular_hasFormula J k)

private theorem covariant_hasLinear (J : ℕ) (i : Fin 2) {f : LinearInput} (h : HasLinear (regularRegion J) f) :
    HasLinear (regularRegion J) (fun F v => covariant (frameConnection F) i (f F v)) :=
  (h.diff i).add (HasLinear.smul (connection_hasFormula J i) h)

private theorem contracted_hasLinear (J : ℕ) : HasLinear (regularRegion J) contractedInput := by
  let Z := regularRegion J
  have a := HasLinear.smul (relation_hasFormula J 2) (HasLinear.input Z 0)
  have b := HasLinear.smul ((HasFormula.const Z 2).mul (relation_hasFormula J 3)) (HasLinear.input Z 1)
  have c := (a.add b).add (HasLinear.input Z 2)
  convert HasLinear.smul (HasFormula.const Z (1/2)) c using 1
  funext F h x
  unfold contractedInput
  ring

private def columnMap (k : ℕ) (f : LinearInput) (F : Surface) (h : Tensor) : Column :=
  column (frameConnection F) (Profiles.detQ F) (Profiles.clearedCurl F) k (f F h)

private theorem column_hasLinear (J k : ℕ) {f : LinearInput} (hf : HasLinear (regularRegion J) f) :
    HasLinear (regularRegion J) (fun F h => (columnMap k f F h).1) ∧
    HasLinear (regularRegion J) (fun F h => (columnMap k f F h).2) := by
  induction k generalizing f with
  | zero =>
    have hd : HasFormula (regularRegion J) (fun F x => Profiles.detQ F x ^ 2) := by
      simpa only [sq] using (determinant_hasFormula J).mul (determinant_hasFormula J)
    have hdv := HasLinear.smul hd hf
    exact ⟨covariant_hasLinear J 1 hdv, (covariant_hasLinear J 0 hdv).neg⟩
  | succ k ih =>
    have h := ih (covariant_hasLinear J 1 hf)
    exact ⟨h.1.neg, (HasLinear.smul (angular_hasFormula J k) hf).sub h.2⟩

private def normalizedColumn (J : ℕ) (F : Surface) (h : Tensor) : Column :=
  inverseColumn J (frameConnection F) (Profiles.detQ F) (Profiles.clearedCurl F) (contractedInput F h)

private theorem inverseColumn_hasLinear (J : ℕ) :
    HasLinear (regularRegion J) (fun F h => (normalizedColumn J F h).1) ∧
    HasLinear (regularRegion J) (fun F h => (normalizedColumn J F h).2) := by
  let Z := regularRegion J
  let g (j : ℕ) : LinearInput := fun F h =>
    angularJet (Profiles.clearedCurl F) j / jetSum J (Profiles.clearedCurl F) * contractedInput F h
  have h_inv := (sum_hasFormula J).inv (fun _ _ _ _ _ _ hZ => hZ.2.2)
  have hg (j : ℕ) : HasLinear Z (g j) := by
    simpa only [g,Pi.mul_apply,Pi.div_apply,div_eq_mul_inv] using
      HasLinear.smul ((angular_hasFormula J j).mul h_inv) (contracted_hasLinear J)
  have hcol (j : ℕ) := column_hasLinear J j (hg j)
  constructor
  · convert HasLinear.sum (Finset.range (J+1)) (fun j F h => (columnMap j (g j) F h).1) (fun j _ => (hcol j).1) using 1
    funext F h p
    simp [normalizedColumn,inverseColumn,Prod.fst_sum,Finset.sum_apply,columnMap,g]
  · convert HasLinear.sum (Finset.range (J+1)) (fun j F h => (columnMap j (g j) F h).2) (fun j _ => (hcol j).2) using 1
    funext F h p
    simp [normalizedColumn,inverseColumn,Prod.snd_sum,Finset.sum_apply,columnMap,g]

private def loweredInput (J : ℕ) (i : Fin 2) : LinearInput := fun F h => lowerQ F (normalizedColumn J F h) i

private theorem lowered_hasLinear (J : ℕ) (i : Fin 2) : HasLinear (regularRegion J) (loweredInput J i) := by
  obtain ⟨a,b⟩ := inverseColumn_hasLinear J
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · have ht := a.sub (HasLinear.smul (relation_hasFormula J 3) b)
    convert HasLinear.smul (detInv_hasFormula J) ht using 1
    funext F h p
    simp [loweredInput,lowerQ,div_eq_inv_mul]
  · have ht := (HasLinear.smul (relation_hasFormula J 2) b).sub (HasLinear.smul (relation_hasFormula J 3) a)
    convert HasLinear.smul (detInv_hasFormula J) ht using 1
    funext F h p
    simp [loweredInput,lowerQ,div_eq_inv_mul]

private def frameInput (J : ℕ) (i : Fin 4) : LinearInput := fun F h x =>
  frameData (lowerQ F (normalizedColumn J F h)) h x i

private theorem frameInput_hasLinear (J : ℕ) (i : Fin 4) : HasLinear (regularRegion J) (frameInput J i) := by
  fin_cases i
  · exact lowered_hasLinear J 0
  · exact lowered_hasLinear J 1
  · have ht := ((lowered_hasLinear J 0).diff 0).sub (HasLinear.smul (HasFormula.const _ (1/2)) (HasLinear.input _ 0))
    convert ht using 1
    funext F h x
    change partialD 0 (loweredInput J 0 F h) x - h x 0 / 2 = partialD 0 (loweredInput J 0 F h) x - (1/2)*h x 0
    ring
  · exact (((lowered_hasLinear J 1).diff 0).add ((lowered_hasLinear J 0).diff 1)).sub (HasLinear.input _ 1)

private theorem frameInverse_hasFormula (J : ℕ) (i a : Fin 4) :
    HasFormula (regularRegion J) (fun F p => ((Profiles.frameMatrix F p).transpose)⁻¹ i a) := by
  refine ⟨2,⟨⟨⟨⟨framePolynomial.transpose.adjugate i a, frameDet⟩, ?_⟩, det_bound J⟩⟩⟩
  intro F p _ _
  have he : (eval (jet 2 F p)).mapMatrix framePolynomial.transpose.adjugate =
      (Profiles.frameMatrix F p).transpose.adjugate := by
    rw [RingHom.map_adjugate]
    exact congrArg Matrix.adjugate (congrArg Matrix.transpose (eval_framePolynomial F p))
  change value (framePolynomial.transpose.adjugate i a) F p / value frameDet F p = _
  rw [frameDet_value, Matrix.inv_def, Matrix.det_transpose, Ring.inverse_eq_inv]
  have hi := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i a) he
  change value (framePolynomial.transpose.adjugate i a) F p = _ at hi
  rw [hi]
  simp [div_eq_inv_mul]

/-- Every component of the actual local inverse is a linear sum of input jets
with fixed rational coefficients and a power bound on every denominator. -/
theorem localInverse_hasLinear (J : ℕ) (i : Fin 4) :
    HasLinear (regularRegion J) (fun F h p => localInverse J F h p i) := by
  exact HasLinear.sum Finset.univ
    (fun a F h p => ((Profiles.frameMatrix F p).transpose)⁻¹ i a * frameInput J a F h p)
    (fun a _ => HasLinear.smul (frameInverse_hasFormula J i a) (frameInput_hasLinear J a))

end HyperbolicPlane.JetAlgebra
