import Manuscript.Order.Columns

/-! Reindex all rows on precisely the allowed input multi-indices. -/
noncomputable section
open scoped ContDiff BigOperators Matrix
open Filter
namespace HyperbolicPlane.JetAlgebra.Order
open DifferentialInverse
open private originIndex from HyperbolicPlane.CompiledInverse

variable {q j : ℕ} {Z : Region}

def trim (q : ℕ) (t : Term j j) : Term q j :=
  let a := t.order.val.1.val
  let b := t.order.val.2.val
  let m : Multi q := if h : a+b ≤ q then
    ⟨(⟨a,by omega⟩,⟨b,by omega⟩),h⟩ else originIndex q
  ⟨m,t.component,t.coeff⟩

theorem trim_run {t : Term j j} (h : Small q t) (F : Surface) (u : Tensor) (p : Plane) :
    (trim q t).run F u p = t.run F u p := by
  unfold Small at h
  simp only [trim,dif_pos h]
  rfl

structure Compiled (Z : Region) (q j : ℕ) (f : LinearInput) where
  terms : List (Term q j)
  bound : ∀ t ∈ terms, DenBound Z t.coeff.den
  correct : ∀ F u p, ContDiffAt ℝ (j : WithTop ℕ∞) F p → ContDiffAt ℝ (j : WithTop ℕ∞) u p →
    (∀ t ∈ terms, value t.coeff.den F p ≠ 0) → rowValue terms F u p = f F u p

theorem compile {f : LinearInput} (h : Row Z q j f) : Nonempty (Compiled Z q j f) := by
  obtain ⟨L,hL⟩ := h
  refine ⟨⟨L.terms.map (trim q),?_,?_⟩⟩
  · intro t ht
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
    exact L.bound w hw
  intro F u p hF hu hn
  rw [← L.correct F u p hF hu (fun t ht => hn (trim q t) (List.mem_map_of_mem ht))]
  simp only [rowValue,List.map_map]
  apply congrArg List.sum
  exact List.map_congr_left (fun t ht => trim_run (hL t ht) F u p)

/-- Clearing a guard must retain it in every entry, including entries equal to zero. -/
def guardedTable {q j : ℕ} (rows : Fin 4 → List (Term q j)) (P : Polynomial j) :
    RationalOperator q j where
  num a k i := P * (collect (rows i) a k).num
  den a k i := P * (collect (rows i) a k).den

theorem table_den_bound {Z : Region} {q j : ℕ} (ts : List (Term q j))
    (a : Multi q) (k : Fin 3) (h : ∀ t ∈ ts, DenBound Z t.coeff.den) :
    DenBound Z (collect ts a k).den := by
  induction ts with
  | nil => exact DenBound.one Z j
  | cons t ts ih =>
    exact (h t List.mem_cons_self).mul (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem guardedTable_run {q j : ℕ} (rows : Fin 4 → List (Term q j)) (P : Polynomial j)
    (F : Surface) (h : Tensor) (p : Plane) (hn : ∀ a k i,
      value ((guardedTable rows P).den a k i) F p ≠ 0) (i : Fin 4) :
    (guardedTable rows P).run F h p i = rowValue (rows i) F h p := by
  have ne (a k r) : value P F p ≠ 0 ∧ value (collect (rows r) a k).den F p ≠ 0 := by
    apply mul_ne_zero_iff.mp
    simpa only [guardedTable, value_mul] using hn a k r
  have terms (r) := (collect_den_ne_zero (rows r) (originIndex q) 0 F p).mp (ne _ _ r).2
  rw [show rowValue (rows i) F h p = (toOperator rows).run F h p i from (toOperator_run rows F h p terms i).symm]
  change (∑ a : Multi q, ∑ k : Fin 3, value (P * _) F p / value (P * _) F p * _) = _
  simp only [value_mul, mul_div_mul_left _ _ (ne (originIndex q) 0 i).1]
  rfl

end HyperbolicPlane.JetAlgebra.Order
