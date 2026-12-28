import HyperbolicSpace.Definitions
import HyperbolicPlane.Operators

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Polynomial estimates for the positive jet rational coefficients in (6.3). -/

noncomputable section
open MvPolynomial
namespace HyperbolicPlane.JetStability

variable {σ : Type*}

theorem ceval_real (p : MvPolynomial σ ℝ) (x : σ → ℝ) :
    ceval p (fun i => (x i : ℂ)) = (MvPolynomial.eval x p : ℝ) := by
  induction p using MvPolynomial.induction_on with
  | C => simp [ceval]
  | add p q hp hq => simpa only [ceval, map_add, Complex.ofReal_add] using congrArg₂ (·+·) hp hq
  | mul_X p i hp => simpa [ceval] using congrArg (· * (x i : ℂ)) hp

/-- A common power bounds both a polynomial and its divided differences on coordinate balls. -/
def BallBound (p : MvPolynomial σ ℝ) (C : ℝ) (n : ℕ) : Prop :=
  ∀ (B δ : ℝ), 1 ≤ B → 0 ≤ δ → ∀ (x y : σ → ℂ),
    (∀ i, ‖x i‖ ≤ B) → (∀ i, ‖y i‖ ≤ B) → (∀ i, ‖x i - y i‖ ≤ δ) →
    ‖ceval p x‖ ≤ C * B^n ∧ ‖ceval p x - ceval p y‖ ≤ (C * B^n) * δ

theorem ballBound_mono {p : MvPolynomial σ ℝ} {C D : ℝ} {n m : ℕ}
    (h : BallBound p C n) (hC : 0 ≤ C) (hCD : C ≤ D) (hn : n ≤ m) : BallBound p D m := by
  intro B δ hB hδ x y hx hy hd
  have hpow := pow_le_pow_right₀ hB hn
  have hcmp := mul_le_mul hCD hpow (pow_nonneg (by linarith : 0 ≤ B) _) (hC.trans hCD)
  have hh := h B δ hB hδ x y hx hy hd
  exact ⟨hh.1.trans hcmp, hh.2.trans (mul_le_mul_of_nonneg_right hcmp hδ)⟩

theorem polynomial_ballBound (p : MvPolynomial σ ℝ) : ∃ C > (0 : ℝ), ∃ n : ℕ, BallBound p C n := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨‖c‖ + 1, by positivity, 0, ?_⟩
    intro B δ hB hδ x y hx hy hd
    simp [ceval]
    positivity
  | add p q hp hq =>
    obtain ⟨C,hC,n,hn⟩ := hp
    obtain ⟨D,hD,m,hm⟩ := hq
    refine ⟨C+D,by positivity,max n m,?_⟩
    intro B δ hB hδ x y hx hy hd
    have pbound := ballBound_mono hn hC.le (le_refl _) (le_max_left n m) B δ hB hδ x y hx hy hd
    have qbound := ballBound_mono hm hD.le (le_refl _) (le_max_right n m) B δ hB hδ x y hx hy hd
    simp only [ceval, map_add]
    change ‖ceval p x + ceval q x‖ ≤ _ ∧ ‖(ceval p x + ceval q x) - (ceval p y + ceval q y)‖ ≤ _
    constructor
    · simpa [add_mul] using (norm_add_le _ _).trans (add_le_add pbound.1 qbound.1)
    · rw [show (ceval p x + ceval q x) - (ceval p y + ceval q y) =
           (ceval p x - ceval p y) + (ceval q x - ceval q y) by ring]
      simpa [add_mul] using (norm_add_le _ _).trans (add_le_add pbound.2 qbound.2)
  | mul_X p i hp =>
    obtain ⟨C,hC,n,hn⟩ := hp
    refine ⟨2*C,by positivity,n+1,?_⟩
    intro B δ hB hδ x y hx hy hd
    have hpow : 0 ≤ B^n := pow_nonneg (by linarith) _
    have hprod : 0 ≤ C * B^n := mul_nonneg hC.le hpow
    have h₁ := hn B δ hB hδ x y hx hy hd
    have h₂ := hn B 0 hB (by norm_num) y y hy hy (by simp)
    simp only [ceval, map_mul, eval₂Hom_X'] at h₁ h₂ ⊢
    constructor
    · rw [norm_mul, pow_succ]
      have hh := mul_le_mul h₁.1 (hx i) (norm_nonneg _) hprod
      nlinarith only [hh, mul_nonneg hprod (by linarith : 0 ≤ B)]
    · let a := ceval p x
      let b := ceval p y
      change ‖a*x i - b*y i‖ ≤ _
      rw [show a*x i-b*y i = (a-b)*x i+b*(x i-y i) by ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul, norm_mul, pow_succ]
      have h₃ := mul_le_mul h₁.2 (hx i) (norm_nonneg _) (mul_nonneg hprod hδ)
      have h₄ := mul_le_mul h₂.1 (hd i) (norm_nonneg _) hprod
      change ‖a-b‖*‖x i‖ ≤ _ at h₃
      change ‖b‖*‖x i-y i‖ ≤ _ at h₄
      nlinarith only [h₃,h₄,mul_nonneg (mul_nonneg hprod hδ) (sub_nonneg.mpr hB)]

/-- Finitely many coefficients share one degree and one positive constant. -/
theorem finite_ballBound (ps : Finset (MvPolynomial σ ℝ)) :
    ∃ C > (0 : ℝ), ∃ n : ℕ, ∀ p ∈ ps, BallBound p C n := by
  classical
  induction ps using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,0,by simp⟩
  | insert p ps _ ih =>
    obtain ⟨C,hC,n,hp⟩ := polynomial_ballBound p
    obtain ⟨D,hD,m,hps⟩ := ih
    refine ⟨max C D,lt_max_of_lt_left hC,max n m,?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact ballBound_mono hp hC.le (le_max_left _ _) (le_max_left _ _)
    · exact ballBound_mono (hps q hq) hD.le (le_max_right _ _) (le_max_right _ _)

private theorem weighted_ballBound {p : MvPolynomial σ ℝ} {C : ℝ} {n : ℕ}
    (hp : BallBound p C n) {A S W δ : ℝ} (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hW : 1 ≤ W) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (x : σ → ℝ) (y : σ → ℂ)
    (hx : ∀ i, |x i| ≤ S * W^A) (hd : ∀ i, ‖y i - (x i : ℂ)‖ ≤ δ) :
    ‖ceval p y‖ ≤ (C*(S+1)^n) * W^(A*(n:ℝ)) ∧
    ‖ceval p y - (MvPolynomial.eval x p : ℝ)‖ ≤ (C*(S+1)^n) * W^(A*(n:ℝ)) * δ := by
  have hWA : 1 ≤ W^A := Real.one_le_rpow hW hA
  let B := (S+1) * W^A
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by linarith) hWA
  have hx' (i : σ) : ‖(x i : ℂ)‖ ≤ B := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hx i).trans (by dsimp [B]; linarith)
  have hy (i : σ) : ‖y i‖ ≤ B := by
    have htri := norm_add_le (y i - (x i : ℂ)) (x i : ℂ)
    rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] at htri
    dsimp [B]
    linarith [hd i, hx i]
  have hvalue := hp B δ hB hδ y (fun i => (x i : ℂ)) hy hx' hd
  rwa [ceval_real, show C * B^n = C*(S+1)^n * W^(A*(n:ℝ)) by
    rw [Real.rpow_mul (by linarith : 0 ≤ W), Real.rpow_natCast]
    simp only [B,mul_pow,mul_assoc]] at hvalue

/-- The radius exponent d and the coefficient exponent P are chosen before the
truncation-dependent jet height S and lower denominator constant c, as in (6.3). -/
theorem rational_jet_margin {ι : Type*} [Fintype ι] (num den : ι → MvPolynomial σ ℝ)
    (A D : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∃ (d P : ℝ), 0 ≤ d ∧ 0 ≤ P ∧ ∀ (S c : ℝ), 0 ≤ S → 0 < c →
      ∃ κ > (0:ℝ), κ ≤ 1 ∧ ∃ K > (0:ℝ), ∀ (W : ℝ), 1 ≤ W →
      ∀ (x : σ → ℝ) (y : σ → ℂ),
        (∀ i, |x i| ≤ S * W^A) →
        (∀ a, c * W^(-D) ≤ |MvPolynomial.eval x (den a)|) →
        (∀ i, ‖y i - (x i : ℂ)‖ ≤ κ * W^(-d)) →
        ∀ a, c/2 * W^(-D) ≤ ‖ceval (den a) y‖ ∧
          ‖ceval (num a) y / ceval (den a) y‖ ≤ K * W^P := by
  classical
  let ps := Finset.univ.image num ∪ Finset.univ.image den
  obtain ⟨C,hC,n,hn⟩ := finite_ballBound ps
  have hnum (a : ι) := hn (num a) (show num a ∈ ps by
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  have hden (a : ι) := hn (den a) (show den a ∈ ps by
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  let M := A*(n:ℝ)
  have hM : 0 ≤ M := mul_nonneg hA (Nat.cast_nonneg n)
  refine ⟨M+D+1,M+D,by linarith,by linarith,?_⟩
  intro S c hS hc
  let T := C*(S+1)^n
  have hT : 0 < T := mul_pos hC (pow_pos (by linarith) _)
  let κ := min 1 (c/(2*T))
  have hk : 0 < κ := lt_min (by norm_num) (div_pos hc (by positivity))
  have hk1 : κ ≤ 1 := min_le_left _ _
  have hkT : T*κ ≤ c/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*T)).mp (min_le_right 1 (c/(2*T)))
    dsimp [κ]; linarith
  refine ⟨κ,hk,hk1,T/(c/2),by positivity,?_⟩
  intro W hW x y hx hl hd a
  have hW0 : 0 < W := by linarith
  let δ := κ * W ^ (-(M+D+1))
  have hδ : 0 ≤ δ := mul_nonneg hk.le (Real.rpow_nonneg hW0.le _)
  have hδ1 : δ ≤ 1 :=
    mul_le_one₀ hk1 (Real.rpow_nonneg hW0.le _) (Real.rpow_le_one_of_one_le_of_nonpos hW (by linarith))
  have hg := (weighted_ballBound (hnum a) hA hS hW hδ hδ1 x y hx hd).1
  have hm := (weighted_ballBound (hden a) hA hS hW hδ hδ1 x y hx hd).2
  change ‖ceval (den a) y - (MvPolynomial.eval x (den a) : ℝ)‖ ≤ T*W^M*δ at hm
  have pow_bound : W^M * W^(-(M+D+1)) ≤ W^(-D) := by
    rw [← Real.rpow_add hW0]
    exact Real.rpow_le_rpow_of_exponent_le hW (by linarith)
  have hdiff : ‖ceval (den a) y - (MvPolynomial.eval x (den a) : ℝ)‖ ≤ c/2 * W^(-D) := by
    refine hm.trans ?_
    change T*W^M*(κ*W^(-(M+D+1))) ≤ _
    rw [mul_mul_mul_comm]
    exact mul_le_mul hkT pow_bound (by positivity) (by positivity)
  have hlower : c/2*W^(-D) ≤ ‖ceval (den a) y‖ := by
    have hh := norm_add_le (ceval (den a) y - (MvPolynomial.eval x (den a) : ℝ)) (-ceval (den a) y)
    have hcancel : ceval (den a) y - (MvPolynomial.eval x (den a) : ℝ) + -ceval (den a) y =
        -(MvPolynomial.eval x (den a) : ℝ) := by ring
    rw [hcancel] at hh
    simp only [norm_neg,Complex.norm_real,Real.norm_eq_abs] at hh
    linarith [hl a]
  refine ⟨hlower,?_⟩
  rw [norm_div]
  have hmin : 0 < c/2*W^(-D) := by positivity
  calc
    _ ≤ (T * W^M) / (c/2*W^(-D)) := div_le_div₀ (by positivity) hg hmin hlower
    _ = T/(c/2) * W^(M+D) := by rw [Real.rpow_add hW0,Real.rpow_neg hW0.le]; field_simp

/-- A real polynomial identity on all real jets with nonzero common denominator
continues to every complex jet with that denominator nonzero. -/
theorem complex_polynomial_identity (p q den : MvPolynomial σ ℝ)
    (hid : ∀ x : σ → ℝ, MvPolynomial.eval x den ≠ 0 → MvPolynomial.eval x p = MvPolynomial.eval x q)
    (z : σ → ℂ) (hn : ceval den z ≠ 0) : ceval p z = ceval q z := by
  have hpq : p * den = q * den := MvPolynomial.funext fun x => by
    simp only [map_mul]
    by_cases hx : MvPolynomial.eval x den = 0
    · simp [hx]
    · rw [hid x hx]
  have he := congrArg (MvPolynomial.eval₂Hom Complex.ofRealHom z) hpq
  exact mul_right_cancel₀ hn (by simpa only [map_mul] using he)

/-- The uniform margin specialized to the paper's positive jet and coefficient tensor.
The two exponents precede every truncation-dependent constant and every reference map. -/
theorem operator_jet_margin {q j : ℕ} (R : RationalOperator q j) (c₀ D : ℝ)
    (hc₀ : 0 ≤ c₀) (hD : 0 ≤ D) :
    ∃ (d P : ℝ), 0 ≤ d ∧ 0 ≤ P ∧ ∀ (CF : ℕ → ℝ) (c : ℝ), (∀ r, 0 < CF r) → 0 < c →
      ∃ κ > (0:ℝ), κ ≤ 1 ∧ ∃ K > (0:ℝ), ∀ N : ℕ, 1 ≤ N → ∀ F : Surface,
      R.DenominatorBound D c N F →
      (∀ t x : ℕ, 0 < t+x → ∀ p : Plane,
        ‖mixedD t x F p‖ ≤ CF (t+x) * weight N p.1 ^ ((t+x : ℕ) + c₀)) →
      ∀ (p : Plane) (z : JetVar j → ℂ),
        (∀ i, ‖z i - (jet j F p i : ℂ)‖ ≤ κ * weight N p.1 ^ (-d)) →
        ∀ a k i, c/2 * weight N p.1 ^ (-D) ≤ ‖ceval (R.den a k i) z‖ ∧
          ‖ceval (R.num a k i) z / ceval (R.den a k i) z‖ ≤ K * weight N p.1 ^ P := by
  let num (a : Multi q × Fin 3 × Fin 4) := R.num a.1 a.2.1 a.2.2
  let den (a : Multi q × Fin 3 × Fin 4) := R.den a.1 a.2.1 a.2.2
  obtain ⟨d,P,hd,hP,h⟩ := rational_jet_margin num den ((j:ℝ)+c₀) D (by positivity) hD
  refine ⟨d,P,hd,hP,?_⟩
  intro CF c hCF hc
  let S := ∑ r ∈ Finset.range (j+1), CF r
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => (hCF _).le
  obtain ⟨κ,hκ,hκ1,K,hK,hstab⟩ := h S c hS hc
  refine ⟨κ,hκ,hκ1,K,hK,?_⟩
  intro N hN F hden hder p z hz a k i
  have hW : 1 ≤ weight N p.1 := by
    unfold weight
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hN)
      (one_le_pow₀ (by linarith [Real.one_le_cosh p.1]))
  have hheight (v : JetVar j) : |jet j F p v| ≤ S * weight N p.1 ^ ((j:ℝ)+c₀) := by
    let t := v.1.val.val.1.val
    let x := v.1.val.val.2.val
    have hpos : 0 < t+x := v.1.property
    have hr : t+x ≤ j := v.1.val.property
    have hmax : CF (t+x) ≤ S := Finset.single_le_sum (fun n _ => (hCF n).le) (Finset.mem_range.mpr (by omega))
    have hcoord := PiLp.norm_apply_le (mixedD t x F p) v.2
    rw [Real.norm_eq_abs] at hcoord
    apply hcoord.trans ((hder t x hpos p).trans ?_)
    apply mul_le_mul hmax (Real.rpow_le_rpow_of_exponent_le hW ?_) (Real.rpow_nonneg (by linarith) _) hS
    exact add_le_add_right (by exact_mod_cast hr) _
  exact hstab (weight N p.1) hW (jet j F p) z hheight (fun v => hden p v.1 v.2.1 v.2.2) hz (a,k,i)

end HyperbolicPlane.JetStability
