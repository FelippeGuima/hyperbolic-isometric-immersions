import HyperbolicSpace.Definitions
import HyperbolicPlane.Operators

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Polynomial representatives of arbitrary finite Taylor jets in two coordinates. -/

noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.JetRealization

variable {K E : Type} [NontriviallyNormedField K] [CharZero K]
    [NormedAddCommGroup E] [NormedSpace K E]

omit [CharZero K] in
theorem powerJet_smooth (n r : ℕ) : ContDiff K ∞ (powerJet (K := K) n r) := by
  unfold powerJet
  split <;> fun_prop

private theorem divided_power_succ (k : ℕ) (x : K) :
    HasDerivAt (fun z : K => z^(k+1) / ((k+1).factorial : K)) (x^k / (k.factorial : K)) x := by
  have hn : ((k+1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  convert (hasDerivAt_pow (k+1) x).div_const ((k+1).factorial : K) using 1
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_div_mul_left _ _ hn]

theorem powerJet_hasDerivAt (n r : ℕ) (x : K) :
    HasDerivAt (powerJet n r) (powerJet n (r+1) x) x := by
  change HasDerivAt (fun z : K => if r ≤ n then z^(n-r) / (n-r).factorial else 0)
    (powerJet n (r+1) x) x
  by_cases h : r < n
  · have h' : r+1 ≤ n := by omega
    have he : n - r = (n - (r+1)) + 1 := by omega
    simp only [powerJet, if_pos h.le, if_pos h', he]
    exact divided_power_succ (n-(r+1)) x
  · by_cases he : n = r
    · subst r
      simpa [powerJet] using (hasDerivAt_const x (1 : K))
    · have h₀ : ¬r ≤ n := by omega
      have h₁ : ¬r+1 ≤ n := by omega
      simpa [powerJet, h₀, h₁] using (hasDerivAt_const x (0 : K))

theorem powerJet_zero (n r : ℕ) : powerJet n r (0:K) = if r=n then 1 else 0 := by
  by_cases he : r = n
  · simp [powerJet, he]
  · by_cases h : r ≤ n
    · simp [powerJet,h,he,show n-r ≠ 0 by omega]
    · simp [powerJet,h,he]

/-- Finite Taylor polynomial and its differentiated coefficient sums. -/
def series (j : ℕ) (c : Multi j → E) (t x : ℕ) (p : K × K) : E :=
  ∑ a : Multi j, (powerJet a.1.1.val t p.1 * powerJet a.1.2.val x p.2) • c a

omit [CharZero K] in
theorem series_smooth (j : ℕ) (c : Multi j → E) (t x : ℕ) :
    ContDiff K ∞ (series (K := K) j c t x) := by
  apply ContDiff.sum
  intro a _
  exact (((powerJet_smooth _ _).comp contDiff_fst).mul
    ((powerJet_smooth _ _).comp contDiff_snd)).smul contDiff_const

private theorem partial_series (j : ℕ) (c : Multi j → E) (t x : ℕ) (i : Fin 2) :
    partialD i (series (K := K) j c t x) =
      if i=0 then series j c (t+1) x else series j c t (x+1) := by
  funext p
  let term (a : Multi j) (z : K × K) := (powerJet a.1.1.val t z.1 * powerJet a.1.2.val x z.2) • c a
  have h (a : Multi j) := ((((powerJet_hasDerivAt a.1.1.val t p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := K) (p := p))).mul
    ((powerJet_hasDerivAt a.1.2.val x p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := K) (p := p)))).smul_const (c a))
  have hd (a : Multi j) : DifferentiableAt K (term a) p := (h a).differentiableAt
  unfold partialD
  change (fderiv K (fun z => ∑ a, term a z) p) _ = _
  rw [fderiv_fun_sum fun a _ => hd a, ContinuousLinearMap.sum_apply]
  by_cases hi : i = 0 <;> simp only [hi, if_true, if_false, series] <;>
    apply Finset.sum_congr rfl <;> intro a _ <;>
    rw [show fderiv K (term a) p = _ from (h a).fderiv] <;>
    simp [mul_comm]

theorem mixed_series (j : ℕ) (c : Multi j → E) (t x u v : ℕ) :
    mixedD t x (series (K := K) j c u v) = series j c (u+t) (v+x) := by
  have h₁ (a b n : ℕ) : (partialD 1)^[n] (series (K := K) j c a b) = series j c a (b+n) := by
    induction n with
    | zero => simp
    | succ n ih => simp [Function.iterate_succ_apply', ih,partial_series, Nat.add_assoc]
  have h₀ (a b n : ℕ) : (partialD 0)^[n] (series (K := K) j c a b) = series j c (a+n) b := by
    induction n with
    | zero => simp
    | succ n ih => simp [Function.iterate_succ_apply', ih,partial_series, Nat.add_assoc]
  exact (congrArg _ (h₁ u v x)).trans (h₀ u (v+x) t)

theorem series_jet (j : ℕ) (c : Multi j → E) (a : Multi j) :
    mixedD a.1.1.val a.1.2.val (series (K := K) j c 0 0) 0 = c a := by
  rw [mixed_series]
  simp only [Nat.zero_add, series, Prod.fst_zero, Prod.snd_zero, powerJet_zero]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    by_cases ht : a.1.1.val = b.1.1.val
    · have hx : a.1.2.val ≠ b.1.2.val := by
        intro h
        exact hba (Subtype.ext (Prod.ext (Fin.ext ht.symm) (Fin.ext h.symm)))
      simp [ht, hx]
    · simp [ht]
  · simp

/-- Every array of positive real jet coordinates comes from a globally smooth polynomial map
in exactly the Euclidean target of Proposition 6.1. -/
theorem positive_jet_surjective (j : ℕ) (x : JetVar j → ℝ) :
    ∃ F : Surface, ContDiff ℝ ∞ F ∧ jet j F 0 = x := by
  let c (a : Multi j) : Ambient := WithLp.toLp 2 fun i =>
    if h : 0 < a.1.1.val + a.1.2.val then x (⟨a,h⟩,i) else 0
  refine ⟨series j c 0 0, series_smooth .., ?_⟩
  funext v
  unfold jet
  rw [series_jet]
  change (if h : 0 < v.1.val.val.1.val + v.1.val.val.2.val then x (⟨v.1.val,h⟩,v.2) else 0) = x v
  rw [dif_pos v.1.property]

end HyperbolicPlane.JetRealization
