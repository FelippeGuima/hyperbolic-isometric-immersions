import Manuscript.Planar.VelocityPolynomials

/-! The coefficients of the polynomial in the cell inverse frequency for each metric entry. -/
noncomputable section
open Polynomial
open scoped Polynomial BigOperators ContDiff
namespace HyperbolicPlane.Profiles.Planar

private def slowEntry (g : Geometry) (L : ℕ) (p : Plane) (i : ℕ) : V 4 :=
  if i=0 then seedY g.seed g.c p.1 else y (coefficients g L) i p

private def fastEntry (g : Geometry) (L : ℕ) (p : Plane) (i : ℕ) : V 4 :=
  if i=0 then fullX g p.1 p.2 else x (coefficients g L) i p

private def vPoly (n : ℕ) (v : ℕ → V 4) (k : Fin 4) : ℝ[X] :=
  ∑ j ∈ Finset.range n, monomial j (v j k)

private def dotPoly (P Q : Fin 4 → ℝ[X]) : ℝ[X] := ∑ k, P k * Q k

/-- The error in each of the three symmetric metric entries, before evaluating z=1/k. -/
def metricErrorPolynomial (g : Geometry) (L : ℕ) (p : Plane) (k : Fin 3) : ℝ[X] :=
  let A := vPoly (L+1) (slowEntry g L p)
  let B := vPoly L (fastEntry g L p)
  ![dotPoly A A,dotPoly A B,dotPoly B B] k - C (target g.seed g.c p k)

private theorem vPoly_coeff (n : ℕ) (v : ℕ → V 4) (k : Fin 4) (j : ℕ) :
    (vPoly n v k).coeff j = if j < n then v j k else 0 := by
  classical
  simp [vPoly,finset_sum_coeff,coeff_monomial]

private theorem dotPoly_coeff (P Q : Fin 4 → ℝ[X]) (i : ℕ) :
    (dotPoly P Q).coeff i = ∑ j ∈ Finset.range (i+1),
      dot (fun k => (P k).coeff j) (fun k => (Q k).coeff (i-j)) := by
  simp only [dotPoly,finset_sum_coeff,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,dot]
  rw [Finset.sum_comm]

private theorem dotPoly_zero {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (v w : ℕ → V 4) :
    (dotPoly (vPoly m v) (vPoly n w)).coeff 0 = dot (v 0) (w 0) := by
  simp [dotPoly_coeff,vPoly_coeff,hm,hn]

private theorem dotPoly_pos {m n i : ℕ} (hi : 0 < i) (hm : i < m) (hn : i < n) (v w : ℕ → V 4) :
    (dotPoly (vPoly m v) (vPoly n w)).coeff i =
      dot (v 0) (w i) + dot (v i) (w 0) + ∑ j ∈ Finset.Ico 1 i, dot (v j) (w (i-j)) := by
  rw [dotPoly_coeff]
  have he (j : ℕ) (hj : j ∈ Finset.range (i+1)) :
      dot (fun k => (vPoly m v k).coeff j) (fun k => (vPoly n w k).coeff (i-j)) =
        dot (v j) (w (i-j)) := by
    have hj' := Finset.mem_range.mp hj
    simp only [vPoly_coeff,if_pos (by omega : j < m),if_pos (by omega : i-j < n)]
  rw [Finset.sum_congr rfl he, Finset.sum_range_succ, Nat.sub_self, ← Nat.Ico_zero_eq_range,
    ← Finset.insert_Ico_succ_left_eq_Ico hi, Finset.sum_insert (by simp), Nat.sub_zero]
  simp only [Order.succ_eq_add_one, zero_add]
  abel

/-- The constant coefficient is precisely the target sheared metric. -/
theorem metricErrorPolynomial_constant (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L : ℕ) (hL : 1 ≤ L) (p : Plane) (k : Fin 3) : (metricErrorPolynomial g L p k).coeff 0 = 0 := by
  have hcosh := (Real.cosh_pos p.1).ne'
  let A := vPoly (L+1) (slowEntry g L p)
  let B := vPoly L (fastEntry g L p)
  fin_cases k <;> simp only [metricErrorPolynomial, coeff_sub, coeff_C_zero]
  · change (dotPoly A A).coeff 0 - target g.seed g.c p 0 = 0
    rw [dotPoly_zero (Nat.succ_pos L) (Nat.succ_pos L)]
    simp [slowEntry,seedY_self g.seed hg.2.1 hg.2.2.1,target,shearRate]
    field_simp; ring
  · change (dotPoly A B).coeff 0 - target g.seed g.c p 1 = 0
    rw [dotPoly_zero (Nat.succ_pos L) hL]
    simp [slowEntry,fastEntry, seedY_dot_fullX hg, target,shearRate]
    field_simp; ring
  · change (dotPoly B B).coeff 0 - target g.seed g.c p 2 = 0
    rw [dotPoly_zero hL hL]
    simp [fastEntry,fullX_sq hg,target]

/-- All positive coefficients below L vanish. In the tt entry degree L vanishes as well. -/
theorem metricErrorPolynomial_low (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L i : ℕ) (hi : 1 ≤ i) (hL : i ≤ L) (p : Plane) (k : Fin 3) (hk : i < L ∨ k = 0) :
    (metricErrorPolynomial g L p k).coeff i = 0 := by
  let a := coefficients g L
  let v := slowEntry g L p
  let w := fastEntry g L p
  have hh := metric_coefficients_cancel g hg L i hi hL p.1 p.2
  have hpos : i ≠ 0 := by omega
  have hvw (j : ℕ) (hj : j ∈ Finset.Ico 1 i) : 0 < j ∧ 0 < i-j := by
    have := Finset.mem_Ico.mp hj; omega
  have hy (j : ℕ) (hj : 0 < j) : v j = y a j p := if_neg hj.ne'
  have hx (j : ℕ) (hj : 0 < j) : w j = x a j p := if_neg hj.ne'
  have ht : (∑ j ∈ Finset.Ico 1 i, dot (v j) (v (i-j))) = ttSum a i p :=
    Finset.sum_congr rfl fun j hj => congrArg₂ dot (hy j (hvw j hj).1) (hy _ (hvw j hj).2)
  have htx : (∑ j ∈ Finset.Ico 1 i, dot (v j) (w (i-j))) = txSum a i p :=
    Finset.sum_congr rfl fun j hj => congrArg₂ dot (hy j (hvw j hj).1) (hx _ (hvw j hj).2)
  have hxx : (∑ j ∈ Finset.Ico 1 i, dot (w j) (w (i-j))) = xxSum a i p :=
    Finset.sum_congr rfl fun j hj => congrArg₂ dot (hx j (hvw j hj).1) (hx _ (hvw j hj).2)
  have hc (x y : V 4) : dot x y = dot y x := by simp [dot,mul_comm]
  have hv₀ : v 0 = seedY g.seed g.c p.1 := rfl
  have hw₀ : w 0 = fullX g p.1 p.2 := rfl
  have his := Nat.lt_succ_of_le hL
  fin_cases k <;> simp only [metricErrorPolynomial, coeff_sub, coeff_C, if_neg hpos, sub_zero]
  · change (dotPoly (vPoly (L+1) v) (vPoly (L+1) v)).coeff i = 0
    rw [dotPoly_pos hi his his v v, ht, hv₀, hy i hi, hc (y a i p)]
    linarith only [hh.1]
  · have hil : i < L := hk.resolve_right (by decide)
    change (dotPoly (vPoly (L+1) v) (vPoly L w)).coeff i = 0
    rw [dotPoly_pos hi his hil v w, htx, hv₀, hw₀, hx i hi, hy i hi, hc (y a i p)]
    exact (hh.2 hil).1
  · have hil : i < L := hk.resolve_right (by decide)
    change (dotPoly (vPoly L w) (vPoly L w)).coeff i = 0
    rw [dotPoly_pos hi hil hil w w, hxx, hw₀, hx i hi, hc (x a i p)]
    linarith only [(hh.2 hil).2]

private theorem nat_Ico_add_one (a b : ℕ) : Finset.Ico a (b+1) = Finset.Icc a b := by
  ext j; simp only [Finset.mem_Ico,Finset.mem_Icc]; omega

private theorem vPoly_eval {n : ℕ} (hn : 0 < n) (v : ℕ → V 4) (z : ℝ) (k : Fin 4) :
    (vPoly n v k).eval z = (v 0 + ∑ i ∈ Finset.Ico 1 n, z^i • v i) k := by
  simp only [vPoly,eval_finset_sum,eval_monomial,← Nat.Ico_zero_eq_range]
  rw [← Finset.insert_Ico_succ_left_eq_Ico hn, Finset.sum_insert (by simp)]
  simp [Finset.sum_apply, mul_comm]

private theorem dotPoly_eval (P Q : Fin 4 → ℝ[X]) (z : ℝ) :
    (dotPoly P Q).eval z = dot (fun k => (P k).eval z) (fun k => (Q k).eval z) := by
  simp [dotPoly, eval_finset_sum, dot]

private theorem inner_toAmbient (u v : V 4) :
    inner ℝ (WithLp.toLp 2 u : Ambient) (WithLp.toLp 2 v) = dot u v := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dot, mul_comm]

/-- Evaluation at the cell inverse frequency gives the physical metric error, including
at both endpoints of every closed cell. -/
theorem metricErrorPolynomial_eval (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L N : ℕ) (hL : 1 ≤ L) (hN : 1 ≤ N) (p : Plane) (hc : belongs g.cell p.1) (i : Fin 3) :
    let k : ℝ := N * (multiplier g.cell : ℝ)
    let q : Plane := (p.1, k*p.2)
    (metricErrorPolynomial g L q i).eval k⁻¹ =
      metricEntries ((constructed g.seed g.speed g.c g.E).F L N) p i - target g.seed g.c p i := by
  let k : ℝ := N * (multiplier g.cell : ℝ)
  let q : Plane := (p.1,k*p.2)
  let a := coefficients g L
  let F := (constructed g.seed g.speed g.c g.E).F L N
  let A := seedY g.seed g.c p.1 + ∑ j ∈ Finset.Icc 1 L, k⁻¹^j • y a j q
  let B := fullX g p.1 q.2 + ∑ j ∈ Finset.Ico 1 L, k⁻¹^j • x a j q
  have hA (m : Fin 4) : (vPoly (L+1) (slowEntry g L q) m).eval k⁻¹ = A m := by
    rw [vPoly_eval (by omega), nat_Ico_add_one 1 L]
    change (seedY g.seed g.c p.1 + _) m = _
    have he : (∑ j ∈ Finset.Icc 1 L, k⁻¹^j • slowEntry g L q j) =
        ∑ j ∈ Finset.Icc 1 L, k⁻¹^j • y a j q := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [slowEntry, (show j ≠ 0 by have := (Finset.mem_Icc.mp hj).1; omega), a]
    rw [he]
  have hB (m : Fin 4) : (vPoly L (fastEntry g L q) m).eval k⁻¹ = B m := by
    rw [vPoly_eval hL]
    change (fullX g p.1 q.2 + _) m = _
    have he : (∑ j ∈ Finset.Ico 1 L, k⁻¹^j • fastEntry g L q j) =
        ∑ j ∈ Finset.Ico 1 L, k⁻¹^j • x a j q := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [fastEntry, (show j ≠ 0 by have := (Finset.mem_Ico.mp hj).1; omega), a]
    rw [he]
  obtain ⟨ht,hx⟩ : dt F p = WithLp.toLp 2 A ∧ dx F p = WithLp.toLp 2 B :=
    physical_velocities g hg L N hL hN p hc
  change (metricErrorPolynomial g L q i).eval k⁻¹ = metricEntries F p i - _
  change partialD 0 F p = _ at ht
  change partialD 1 F p = _ at hx
  fin_cases i <;> simp [metricErrorPolynomial, metricEntries, ht, hx,
    dotPoly_eval, hA, hB, inner_toAmbient, target, q]

private theorem vPoly_degree {n L : ℕ} (hn : n ≤ L+1) (v : ℕ → V 4) (m : Fin 4) :
    (vPoly n v m).natDegree ≤ L := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_monomial_le _).trans (by have := Finset.mem_range.mp hj; omega)

theorem metricErrorPolynomial_degree (g : Geometry) (L : ℕ) (q : Plane) (k : Fin 3) :
    (metricErrorPolynomial g L q k).natDegree ≤ 2*L := by
  have hd {P Q : Fin 4 → ℝ[X]} (hp : ∀ m, (P m).natDegree ≤ L) (hq : ∀ m, (Q m).natDegree ≤ L) :
      (dotPoly P Q).natDegree ≤ 2*L := by
    apply natDegree_sum_le_of_forall_le
    intro m _
    exact natDegree_mul_le.trans (by have := hp m; have := hq m; omega)
  unfold metricErrorPolynomial
  apply (natDegree_sub_le _ _).trans
  apply max_le _ (by simp)
  fin_cases k <;> apply hd <;> apply vPoly_degree <;> omega

/-- Exact tail on a closed cell used for the derivative estimates in (3.8). -/
theorem metric_error_tail (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L N : ℕ) (hL : 1 ≤ L) (hN : 1 ≤ N) (p : Plane) (hc : belongs g.cell p.1) (i : Fin 3) :
    let k : ℝ := N * (multiplier g.cell : ℝ)
    let q : Plane := (p.1,k*p.2)
    metricEntries ((constructed g.seed g.speed g.c g.E).F L N) p i - target g.seed g.c p i =
      ∑ j ∈ Finset.Icc L (2*L), (metricErrorPolynomial g L q i).coeff j * k⁻¹^j := by
  let k : ℝ := N * (multiplier g.cell : ℝ)
  let q : Plane := (p.1,k*p.2)
  let P := metricErrorPolynomial g L q i
  have hzero : (∑ j ∈ Finset.range L, P.coeff j * k⁻¹^j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    cases j with
    | zero => exact mul_eq_zero_of_left (metricErrorPolynomial_constant g hg L hL q i) _
    | succ j => exact mul_eq_zero_of_left (metricErrorPolynomial_low g hg L _ (by omega)
        (by omega) q i (Or.inl hj')) _
  rw [← metricErrorPolynomial_eval g hg L N hL hN p hc i]
  change P.eval k⁻¹ = _
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (metricErrorPolynomial_degree g L q i)),
    ← Finset.sum_range_add_sum_Ico _ (show L ≤ 2*L+1 by omega), hzero, zero_add,
    nat_Ico_add_one L (2*L)]

/-- Each positive-degree coefficient is jointly smooth in time and the independent angle. -/
theorem metricErrorPolynomial_coeff_smooth (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L r : ℕ) (hr : 0 < r) (i : Fin 3) :
    ContDiff ℝ ∞ (fun p => (metricErrorPolynomial g L p i).coeff r) := by
  have ha := CollarRecursion.coefficients_regular hg L
  have hslow (j : ℕ) : ContDiff ℝ ∞ (fun p => slowEntry g L p j) := by
    by_cases hj : j = 0
    · simpa [slowEntry, hj] using (seedY_smooth g.seed hg.2.1 hg.2.2.1).comp (contDiff_fst (E := ℝ) (F := ℝ))
    · simpa [slowEntry, hj, y] using ((ha.slow j).comp contDiff_fst).add ((ha.osc j).partial 0).smooth
  have hfast (j : ℕ) : ContDiff ℝ ∞ (fun p => fastEntry g L p j) := by
    by_cases hj : j = 0
    · have he (p : Plane) := (CollarRecursion.first_velocity_pairings g hg L p.1 p.2).2
      simpa only [fastEntry, if_pos hj, ← he] using
        (contDiff_const (c := g.c • e₁)).add ((ha.osc 1).partial 1).smooth
    · simpa [fastEntry, hj, x] using ((ha.osc (j+1)).partial 1).smooth
  have hv {f : Plane → ℕ → V 4} (hf : ∀ j, ContDiff ℝ ∞ (fun p => f p j)) (n j : ℕ) (m : Fin 4) :
      ContDiff ℝ ∞ (fun p => (vPoly n (f p) m).coeff j) := by
    by_cases hj : j < n
    · simpa [vPoly_coeff,hj] using contDiff_pi.mp (hf j) m
    · simpa only [vPoly_coeff,if_neg hj] using (contDiff_const (c := (0:ℝ)))
  have hd {f w : Plane → ℕ → V 4} (hf : ∀ j, ContDiff ℝ ∞ (fun p => f p j))
      (hw : ∀ j, ContDiff ℝ ∞ (fun p => w p j)) (m n : ℕ) :
      ContDiff ℝ ∞ (fun p => (dotPoly (vPoly m (f p)) (vPoly n (w p))).coeff r) := by
    simp only [dotPoly_coeff,dot]
    exact ContDiff.sum fun j _ => ContDiff.sum fun k _ => (hv hf m j k).mul (hv hw n (r-j) k)
  fin_cases i <;> simp only [metricErrorPolynomial,coeff_sub,coeff_C,if_neg hr.ne',sub_zero]
  · exact hd hslow hslow (L+1) (L+1)
  · exact hd hslow hfast (L+1) L
  · exact hd hfast hfast L L

/-- The coefficient of degree r in a truncated physical velocity, extended by zero
beyond its actual degree. Axis zero is time; axis one is the physical x velocity. -/
def velocityTerm (g : Geometry) (L : ℕ) (axis : Fin 2) (r : ℕ) (p : Plane) : V 4 :=
  if axis=0 then
    if r<L+1 then if r=0 then seedY g.seed g.c p.1 else y (coefficients g L) r p else 0
  else if r<L then if r=0 then fullX g p.1 p.2 else x (coefficients g L) r p else 0

/-- At every positive degree, including the whole uncancelled tail, the coefficient
is the convolution of the two truncated velocities. -/
theorem metric_coeff_convolution (g : Geometry) (L r : ℕ) (hr : 0 < r) (p : Plane) (i : Fin 3) :
    (metricErrorPolynomial g L p i).coeff r =
      ∑ j ∈ Finset.range (r+1), dot (velocityTerm g L (if i=2 then 1 else 0) j p)
        (velocityTerm g L (if i=0 then 0 else 1) (r-j) p) := by
  have hs (j : ℕ) : (fun m => (vPoly (L+1) (slowEntry g L p) m).coeff j) = velocityTerm g L 0 j p := by
    funext m
    by_cases hj : j < L+1 <;> simp [vPoly_coeff, velocityTerm, hj,slowEntry]
  have hx (j : ℕ) : (fun m => (vPoly L (fastEntry g L p) m).coeff j) = velocityTerm g L 1 j p := by
    funext m
    by_cases hj : j < L <;> simp [vPoly_coeff, velocityTerm, hj,fastEntry]
  fin_cases i <;> simp [metricErrorPolynomial,coeff_C,hr.ne',dotPoly_coeff,hs,hx]

end HyperbolicPlane.Profiles.Planar
