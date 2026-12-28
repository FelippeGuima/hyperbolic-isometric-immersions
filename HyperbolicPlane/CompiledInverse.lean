import HyperbolicPlane.KernelCompiler

/-! The universal rational differential inverse of §5.3 at a fixed angular order. -/
noncomputable section
open scoped ContDiff BigOperators Matrix Topology
open Filter
namespace HyperbolicPlane.JetAlgebra
open DifferentialInverse

/-- The polynomial whose nonvanishing certifies both the value and its denominator. -/
private def guard {j : ℕ} {f : Surface → Scalar} (a : Formula j f) : Polynomial j :=
  a.fraction.num * a.fraction.den

private theorem guard_ne {j : ℕ} {f : Surface → Scalar} (a : Formula j f) {F : Surface} {p : Plane}
    (hF : ContDiffAt ℝ (j : WithTop ℕ∞) F p) (hg : value (guard a) F p ≠ 0) : f F p ≠ 0 := by
  have hp := mul_ne_zero_iff.mp (show value a.fraction.num F p * value a.fraction.den F p ≠ 0 by
    simpa [guard] using hg)
  rw [← a.correct F p hF hp.2]
  exact div_ne_zero hp.1 hp.2

private theorem guard_bound {Z : Region} {j : ℕ} {f : Surface → Scalar} (a : GuardedFormula Z j f)
    (hb : ∀ F p δ, 0 < δ → δ ≤ 1 → ContDiffAt ℝ ∞ F p → Z F p δ → δ ≤ |f F p|) :
    DenBound Z (guard a.toFormula) := DenBound.inverse a.toFormula a.bound hb

/-- Clearing a guard must retain it in every entry, including entries equal to zero. -/
private def guardedTable {j : ℕ} (rows : Fin 4 → List (Term j j)) (P : Polynomial j) :
    RationalOperator j j where
  num a k i := P * (collect (rows i) a k).num
  den a k i := P * (collect (rows i) a k).den

private theorem table_den_bound {Z : Region} {j : ℕ} (ts : List (Term j j))
    (a : Multi j) (k : Fin 3) (h : ∀ t ∈ ts, DenBound Z t.coeff.den) :
    DenBound Z (collect ts a k).den := by
  induction ts with
  | nil => exact DenBound.one Z j
  | cons t ts ih =>
    exact (h t List.mem_cons_self).mul (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

private def originIndex (j : ℕ) : Multi j := ⟨(0,0),by simp⟩

private theorem guardedTable_run {j : ℕ} (rows : Fin 4 → List (Term j j)) (P : Polynomial j)
    (F : Surface) (h : Tensor) (p : Plane) (hn : ∀ a k i,
      value ((guardedTable rows P).den a k i) F p ≠ 0) (i : Fin 4) :
    (guardedTable rows P).run F h p i = rowValue (rows i) F h p := by
  have ne (a k r) : value P F p ≠ 0 ∧ value (collect (rows r) a k).den F p ≠ 0 := by
    apply mul_ne_zero_iff.mp
    simpa only [guardedTable, value_mul] using hn a k r
  have terms (r) := (collect_den_ne_zero (rows r) (originIndex j) 0 F p).mp (ne _ _ r).2
  rw [show rowValue (rows i) F h p = (toOperator rows).run F h p i from (toOperator_run rows F h p terms i).symm]
  change (∑ a : Multi j, ∑ k : Fin 3, value (P * _) F p / value (P * _) F p * _) = _
  simp only [value_mul, mul_div_mul_left _ _ (ne (originIndex j) 0 i).1]
  rfl

private def basicScale (J : ℕ) (i : Fin 3) (F : Surface) (p : Plane) : ℝ :=
  ![(Profiles.frameMatrix F p).det, Profiles.detQ F p, jetSum J (Profiles.clearedCurl F) p] i

private theorem basicScale_formula (J : ℕ) (i : Fin 3) :
    HasFormula (regularRegion J) (basicScale J i) := by
  fin_cases i
  · refine ⟨2,⟨⟨⟨⟨frameDet,1⟩, ?_⟩, DenBound.one _ _⟩⟩⟩
    intro F p _ _
    simpa [Fraction.run, value] using frameDet_value F p
  · exact determinant_hasFormula J
  · exact sum_hasFormula J

private theorem basicScale_ge (J : ℕ) (i : Fin 3) {F : Surface} {p : Plane} {δ : ℝ}
    (hz : regularRegion J F p δ) : δ ≤ |basicScale J i F p| := by
  fin_cases i
  · exact hz.1
  · exact hz.2.1
  · exact hz.2.2

/-- For fixed J the local right inverse is one rational operator of fixed order.
Every specified denominator has a power lower bound on the same three geometric
scales. The right-inverse identity applies wherever its displayed denominators are nonzero. -/
theorem exists_compiled_inverse (J : ℕ) : ∃ j : ℕ, 1 ≤ j ∧ ∃ R : RationalOperator j j,
    R.RightInverse ∧ ∀ a k i, DenBound (regularRegion J) (R.den a k i) := by
  classical
  let Z := regularRegion J
  choose m hm using localInverse_hasLinear J
  choose n hn using basicScale_formula J
  let j := max 1 (max (Finset.univ.sup m) (Finset.univ.sup n))
  have hmj (i : Fin 4) : m i ≤ j := (Finset.le_sup (Finset.mem_univ i)).trans
    ((le_max_left ..).trans (le_max_right ..))
  have hnj (i : Fin 3) : n i ≤ j := (Finset.le_sup (Finset.mem_univ i)).trans
    ((le_max_right ..).trans (le_max_right ..))
  let b (i : Fin 3) := (hn i).some.promote (n := j) (hnj i)
  let c (i : Fin 4) := (hm i).some.promote (n := j) (hmj i)
  let rows := fun i => (c i).terms
  let P := guard (b 0).toFormula * guard (b 1).toFormula * guard (b 2).toFormula
  let R := guardedTable rows P
  have hb (i : Fin 3) : DenBound Z (guard (b i).toFormula) :=
    guard_bound (b i) (fun _ _ _ _ _ _ hz => basicScale_ge J i hz)
  refine ⟨j, le_max_left .., R, ?_, fun a k i =>
    (((hb 0).mul (hb 1)).mul (hb 2)).mul (table_den_bound (rows i) a k (c i).bound)⟩
  intro F h p hF hh hden
  have nz (a k i) : value (R.den a k i) F p ≠ 0 := hden a k i
  have split (a k i) (x : Plane) (hx : value (R.den a k i) F x ≠ 0) :
      value P F x ≠ 0 ∧ value (collect (rows i) a k).den F x ≠ 0 := by
    apply mul_ne_zero_iff.mp
    simpa only [R,guardedTable,value_mul] using hx
  have hp := (split _ _ _ p (nz (originIndex j) 0 0)).1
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
    exact (collect_den_ne_zero _ (originIndex j) 0 F x).mp (split _ _ i x (hx (originIndex j) 0 i)).2
  have hvar : metricVariation F (R.run F h) p = metricVariation F (localInverse J F h) p := by
    simp only [metricVariation, partialD, heq.fderiv_eq]
  rw [hvar]
  apply metricVariation_localInverse J hF hh ha hd
  change jetSum J (Profiles.clearedCurl F) p ≠ 0 at hs
  simpa only [jetSum, angularJet_eq_mixedD] using hs

end HyperbolicPlane.JetAlgebra
