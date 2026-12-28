import Manuscript.Order.Trim

/-! The operator with the stated tensor and map jet orders of §5. -/
noncomputable section
open scoped ContDiff BigOperators Matrix Topology
open Filter
namespace HyperbolicPlane.JetAlgebra.Order
open DifferentialInverse
open private guard guard_ne guard_bound basicScale basicScale_ge originIndex
  from HyperbolicPlane.CompiledInverse

theorem scales (J : ℕ) (i : Fin 3) :
    Coeff (regularRegion J) (2*J+6) (basicScale J i) := by
  fin_cases i
  · have ha : Coeff (regularRegion J) 2 (fun F p => (Profiles.frameMatrix F p).det) := by
      refine ⟨⟨⟨⟨frameDet,1⟩,?_⟩, DenBound.one _ _⟩⟩
      intro F p _ _
      simpa [Fraction.run, value] using frameDet_value F p
    exact ha.up (by omega)
  · exact (determinant J).up (by omega)
  · exact (sumSq J).up (by omega)

theorem exact_inverse (J : ℕ) : ∃ R : RationalOperator (J+2) (2*J+6),
    R.RightInverse ∧ ∀ a k i, DenBound (regularRegion J) (R.den a k i) := by
  classical
  let Z := regularRegion J
  let j := 2*J+6
  let b (i : Fin 3) := (scales J i).some
  let c (i : Fin 4) := (compile (operator J i)).some
  let rows := fun i => (c i).terms
  let P := guard (b 0).toFormula * guard (b 1).toFormula * guard (b 2).toFormula
  let R := guardedTable rows P
  have hb (i : Fin 3) : DenBound Z (guard (b i).toFormula) :=
    guard_bound (b i) (fun _ _ _ _ _ _ hz => basicScale_ge J i hz)
  refine ⟨R, ?_, fun a k i =>
    (((hb 0).mul (hb 1)).mul (hb 2)).mul (table_den_bound (rows i) a k (c i).bound)⟩
  intro F h p hF hh hden
  have nz (a k i) : value (R.den a k i) F p ≠ 0 := hden a k i
  have split (a k i) (x : Plane) (hx : value (R.den a k i) F x ≠ 0) :
      value P F x ≠ 0 ∧ value (collect (rows i) a k).den F x ≠ 0 := by
    apply mul_ne_zero_iff.mp
    simpa only [R,guardedTable,value_mul] using hx
  have hp := (split _ _ _ p (nz (originIndex (J+2)) 0 0)).1
  change value (guard (b 0).toFormula * guard (b 1).toFormula * guard (b 2).toFormula) F p ≠ 0 at hp
  simp only [value_mul, mul_ne_zero_iff] at hp
  have dj := contDiffAt_infty.mp hF j
  have hj := contDiffAt_infty.mp hh j
  have ha := guard_ne (b 0).toFormula dj hp.1.1
  have hd := guard_ne (b 1).toFormula dj hp.1.2
  have hs := guard_ne (b 2).toFormula dj hp.2
  have hnbr : ∀ᶠ x in 𝓝 p, ∀ a k i, value (R.den a k i) F x ≠ 0 :=
    eventually_all.mpr fun a => eventually_all.mpr fun k => eventually_all.mpr fun i =>
      (smooth_value (R.den a k i) hF).continuousAt.eventually_ne (nz a k i)
  have heq : R.run F h =ᶠ[𝓝 p] localInverse J F h := by
    filter_upwards [hnbr, dj.eventually (by simp), hj.eventually (by simp)] with x hx hf hv
    ext i
    rw [guardedTable_run rows P F h x hx i]
    apply (c i).correct F h x hf hv
    exact (collect_den_ne_zero _ (originIndex (J+2)) 0 F x).mp (split _ _ i x (hx (originIndex (J+2)) 0 i)).2
  have hvar : metricVariation F (R.run F h) p = metricVariation F (localInverse J F h) p := by
    simp only [metricVariation, partialD, heq.fderiv_eq]
  rw [hvar]
  apply metricVariation_localInverse J hF hh ha hd
  change jetSum J (Profiles.clearedCurl F) p ≠ 0 at hs
  simpa only [jetSum, angularJet_eq_mixedD] using hs

end HyperbolicPlane.JetAlgebra.Order
