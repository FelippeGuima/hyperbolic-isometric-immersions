import Manuscript.Analytic.ComplexLimit
import HyperbolicPlane.GaussianInitialization

/-! §6. The actual Newton iterates converge on the half-width tube, with joint
locally uniform convergence of the first differential, and the limit has
the prescribed metric on the entire complex tube. -/

noncomputable section
open Set Filter
open scoped Topology
namespace HyperbolicPlane
open private width_continuous partialD_apply widths from HyperbolicPlane.NewtonStep
open private weight_one_le from HyperbolicPlane.WeightedCauchy
open private complexMetricEntries_analytic iterate_real_trace_smooth from HyperbolicPlane.NewtonInduction
open private real_initial_bound from HyperbolicPlane.GaussianInitialization
open private partial_coordinate_trace from HyperbolicPlane.ComplexOperator

private theorem derivative_limit {f : ℕ → ℂ × ℂ → Fin 4 → ℂ} {V : ℂ × ℂ → Fin 4 → ℂ}
    {z : ℂ × ℂ} (h : Tendsto (fun n => fderiv ℂ (f n) z) atTop (𝓝 (fderiv ℂ V z)))
    (k : Fin 2) (i : Fin 4) :
    Tendsto (fun n => partialD k (f n) z i) atTop (𝓝 (partialD k V z i)) := by
  let v : ℂ × ℂ := if k = 0 then (1,0) else (0,1)
  let L := ContinuousLinearMap.apply ℂ (Fin 4 → ℂ) v
  exact tendsto_pi_nhds.mp (L.continuous.continuousAt.tendsto.comp h) i

/-- The Newton conclusion, with the convergent sequence and its holomorphic
limit retained. The bootstrap, weighted sums and step bound are those of
`RationalOperator.newton_correction`. -/
theorem RationalOperator.newton_tube_correction {q j : ℕ} (R : RationalOperator q j) (hR : R.RightInverse)
    (hj : 1 ≤ j) (b E P K a d κ : ℝ) (hb : 0 ≤ b) (hK : 0 < K) (ha₀ : 0 ≤ a) (had : d ≤ a)
    (hκ : 0 < κ) (hE : 2*(P+b*(q+1)) ≤ E) (ha : P+b*(q+j)+a ≤ E) :
    ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ {N : ℕ}, 1 ≤ N →
    ∀ (G : ℂ × ℂ → SymEntries ℂ) (g : Tensor) (f₀ : ℂ × ℂ → Fin 4 → ℂ) (F₀ : Surface)
      (J : ℂ × ℂ → JetVar j → ℂ) (ε : ℝ), 0 ≤ ε → ε ≤ δ →
    AnalyticOnNhd ℂ G (weightedDomain N b 1) → AnalyticOnNhd ℂ f₀ (weightedDomain N b 1) →
    (∀ p k, (g p k : ℂ) = G (realPlaneInclusion p) k) →
    (∀ p i, (F₀ p i : ℂ) = f₀ (realPlaneInclusion p) i) →
    (∀ z ∈ weightedDomain N b 1, ∀ k, weight N z.1.re ^ E * ‖(G-complexMetricEntries f₀) z k‖ ≤ ε) →
    (∀ z ∈ weightedDomain N b 1, ∀ v, ‖complexJet j f₀ z v - J z v‖ ≤ κ/2 * weight N z.1.re ^ (-d)) →
    (∀ n (u : ℂ × ℂ → Fin 4 → ℂ),
      (∀ z ∈ weightedDomain N b (newtonWidth n), ∀ v, ‖complexJet j u z v - J z v‖ ≤ κ * weight N z.1.re ^ (-d)) →
      NewtonCoefficientBounds R N b (newtonWidth n) P K u) →
    let U := weightedDomain N b (1/2)
    let f := R.newtonIterate G f₀
    ∃ V : ℂ × ℂ → Fin 4 → ℂ, AnalyticOnNhd ℂ V U ∧ TendstoUniformlyOn f V atTop U ∧
      TendstoLocallyUniformlyOn (fun n => fderiv ℂ (f n)) (fderiv ℂ V) atTop U ∧
      (∀ z ∈ U, complexMetricEntries V z = G z) ∧
      ∃ F : Surface, (∀ p i, (F p i : ℂ) = V (realPlaneInclusion p) i) ∧
        (∀ p, AnalyticAt ℝ F p) ∧ metricEntries F = g ∧ ∀ p : Plane,
        ‖F p-F₀ p‖ + ‖fderiv ℝ (F-F₀) p‖ ≤ C*ε*weight N p.1 ^ (-a) := by
  obtain ⟨A,hA,Q,hQ,boot⟩ := R.newton_bootstrap hR b E P K a d κ hb hK had hE ha
  obtain ⟨A₀,hA₀,step⟩ := R.newton_step_bound 0 b E P K hb hK
  let B := (2:ℝ)^(2*(q+1))
  have hB : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hbpos := zero_lt_one.trans_le hB
  let T := A*(2*(2:ℝ)^((q+j)*(q+j+1)))
  have hT : 0 < T := by dsimp only [T]; positivity
  let δ := min ((1/2)/(Q*B)) ((κ/2)/T)
  have hδ : 0 < δ := lt_min (div_pos (by norm_num) (mul_pos hQ hbpos)) (div_pos (half_pos hκ) hT)
  refine ⟨6*T,by positivity,δ,hδ,?_⟩
  intro N hN G g f₀ F₀ J ε hε hεδ hG hf₀ eg ef₀ e₀ j₀ stable
  let η := newtonDefectMajorant Q B ε
  let f := R.newtonIterate G f₀
  let D := fun n => weightedDomain N b (newtonWidth n)
  let inc := fun n => (2:ℝ)^(n*(q+j))*η n
  have small : newtonScaled Q B η 0 ≤ 1/2 := by
    have le := (le_div_iff₀ (mul_pos hQ hbpos)).mp (hεδ.trans (min_le_left _ _))
    simpa only [newtonScaled,η,newtonDefectMajorant,Nat.zero_add,pow_one,mul_comm ε] using le
  have margin : T*ε ≤ κ/2 := by
    simpa only [mul_comm ε] using (le_div_iff₀ hT).mp (hεδ.trans (min_le_right _ _))
  have wzero : newtonWidth 0 = 1 := by norm_num [newtonWidth]
  have alln := boot hN G g f₀ F₀ J ε hε small margin (by simpa only [wzero] using hG) (by simpa only [wzero] using hf₀)
    eg ef₀ (by simpa only [wzero] using e₀) (by simpa only [wzero] using j₀) stable
  have hη (n : ℕ) : 0 ≤ η n := by
    cases n with
    | zero => exact hε
    | succ n => exact mul_nonneg (mul_nonneg hQ.le (pow_nonneg hbpos.le _)) (sq_nonneg _)
  have sum (n : ℕ) : ∑ k ∈ Finset.range n, inc k ≤ (2*(2:ℝ)^((q+j)*(q+j+1)))*ε :=
    newton_weighted_partial_sum (q+j) n hQ hB (fun k _ => hη k) (fun _ _ => le_rfl) small
  have hsumm : Summable inc := summable_of_sum_range_le (fun n => mul_nonneg (by positivity) (hη n)) sum
  have hηsumm : Summable η := by
    apply summable_of_sum_range_le (c := 2*ε) hη
    intro n
    simpa [η,newtonDefectMajorant] using newton_weighted_partial_sum 0 n hQ hB (fun k _ => hη k) (fun _ _ => le_rfl) small
  let U := weightedDomain N b (1/2)
  have hopen : IsOpen U := isOpen_lt
    ((Complex.continuous_im.comp continuous_fst).abs.max (Complex.continuous_im.comp continuous_snd).abs)
    ((width_continuous hN b (1/2)).comp (Complex.continuous_re.comp continuous_fst))
  have sub (n : ℕ) : U ⊆ D n := weightedDomain_mono hN (show 1/2 ≤ newtonWidth n from le_add_of_nonneg_right (by positivity))
  have realmem (p : Plane) : realPlaneInclusion p ∈ U := realPlaneInclusion_mem_weightedDomain hN b (by norm_num) p
  have drift (n t x : ℕ) (hr : t+x ≤ j) (z : ℂ × ℂ) (hz : z ∈ D n) (i : Fin 4) :
      ‖mixedD t x (fun w => f n w i) z - mixedD t x (fun w => f₀ w i) z‖ ≤ T*ε*weight N z.1.re ^ (-a) := by
    apply ((alln n).2.2.2 t x hr z hz i).trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (zero_le_one.trans (weight_one_le hN _)) _)
    exact (mul_le_mul_of_nonneg_left (sum n) hA.le).trans_eq (by dsimp [T]; ring)
  have hreal (n : ℕ) := (alln n).2.1
  have incBound (n : ℕ) (z : ℂ × ℂ) (hz : z ∈ U) (i : Fin 4) :
      ‖f (n+1) z i - f n z i‖ ≤ A₀*inc n := by
    have hf := (alln n).1
    have s1 : D n ⊆ weightedDomain N b 1 := weightedDomain_mono hN (widths n).2.2.2.1
    have hcoe := stable n (f n) (by
      intro w hw u
      have hw' := weight_one_le hN w.1.re
      have dnow := drift n _ _ u.1.val.property w hw u.2
      have hdiff : ‖complexJet j (f n) w u - complexJet j f₀ w u‖ ≤ κ/2 * weight N w.1.re ^ (-d) :=
        dnow.trans (mul_le_mul margin (Real.rpow_le_rpow_of_exponent_le hw' (neg_le_neg had))
          (Real.rpow_nonneg (zero_le_one.trans hw') _) (half_pos hκ).le)
      have tri := dist_triangle (complexJet j (f n) w u) (complexJet j f₀ w u) (J w u)
      simp only [dist_eq_norm] at tri
      linarith [j₀ w (s1 hw) u])
    let e := G-complexMetricEntries (f n)
    have he : AnalyticOnNhd ℂ e (D n) :=
      fun w hw => (hG w (s1 hw)).sub (complexMetricEntries_analytic (hf w hw))
    have raw := step hN (f n) e hf he hcoe (hη n) (alln n).2.2.1 0 0 (by decide) z (sub (n+1) hz) i
    have wp : weight N z.1.re ^ (-E+P+b*q) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (weight_one_le hN _) (by nlinarith [mul_nonneg hb (Nat.cast_nonneg j)])
    have two := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (Nat.mul_le_mul_left n (Nat.le_add_right q j))
    change ‖(f n z i + R.complexRun (f n) e z i) - f n z i‖ ≤ _
    rw [add_sub_cancel_left]
    simp only [Nat.cast_zero,add_zero,mixedD,Function.iterate_zero_apply] at raw
    exact raw.trans ((mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left two hA₀.le) wp
      (Real.rpow_nonneg (zero_le_one.trans (weight_one_le hN _)) _) (by positivity)) (hη n)).trans_eq (by dsimp [inc]; ring))
  have err (z : ℂ × ℂ) (hz : z ∈ U) (k : Fin 3) :
      Tendsto (fun n => (G-complexMetricEntries (f n)) z k) atTop (𝓝 0) := by
    have wp := Real.rpow_pos_of_pos (zero_lt_one.trans_le (weight_one_le hN z.1.re)) E
    apply squeeze_zero_norm (a := fun n => η n / weight N z.1.re ^ E)
    · intro n
      apply (le_div_iff₀ wp).mpr
      simpa only [mul_comm (weight N z.1.re ^ E)] using (alln n).2.2.1 z (sub n hz) k
    · simpa using hηsumm.tendsto_atTop_zero.div_const (weight N z.1.re ^ E)
  obtain ⟨V,hV,hv,hd,F,eF,hF,hm⟩ := newton_complex_metric_limit hopen realmem f g G eg
    (fun n => (alln n).1.mono (sub n)) hreal (hsumm.mul_left A₀) incBound
    (fun p => err _ (realmem p))
  refine ⟨V,hV,hv,hd,?_,F,eF,hF,hm,?_⟩
  · intro z hz
    funext k
    have dh := derivative_limit (f := f) (V := V) (hd.tendsto_at hz)
    have hslot (i l : Fin 2) : Tendsto (fun n => complexMetricEntry (f n) z i l) atTop
        (𝓝 (complexMetricEntry V z i l)) :=
      tendsto_finset_sum _ fun a _ => (dh i a).mul (dh l a)
    have hmet : Tendsto (fun n => complexMetricEntries (f n) z k) atTop
        (𝓝 (complexMetricEntries V z k)) := by
      fin_cases k
      · exact hslot 0 0
      · exact hslot 0 1
      · exact hslot 1 1
    have hzero : G z k - complexMetricEntries V z k = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.sub hmet) (err z hz k)
    exact (sub_eq_zero.mp hzero).symm
  · have h₀ (p : Plane) := hf₀ _ (realPlaneInclusion_mem_weightedDomain hN b zero_lt_one p)
    have sm₀ := iterate_real_trace_smooth h₀ ef₀
    have bound (p : Plane) (t x : ℕ) (ht : t+x ≤ 1) (i : Fin 4) :
        ‖mixedD t x (fun w => V w i) (realPlaneInclusion p) - (mixedD t x F₀ p i:ℂ)‖ ≤
          T*ε*weight N p.1 ^ (-a) := by
      let z := realPlaneInclusion p
      have dh (k : Fin 2) : Tendsto (fun n => partialD k (fun w => f n w i) z) atTop
          (𝓝 (partialD k (fun w => V w i) z)) := by
        have hh := derivative_limit (f := f) (V := V) (hd.tendsto_at (realmem p)) k i
        have e : (fun n => partialD k (f n) z i) = fun n => partialD k (fun w => f n w i) z :=
          funext fun n => partialD_apply ((alln n).1 z (sub n (realmem p))) k i
        rw [← e, ← partialD_apply (hV z (realmem p))]
        exact hh
      have lim : Tendsto (fun n => mixedD t x (fun w => f n w i) z) atTop
          (𝓝 (mixedD t x (fun w => V w i) z)) := by
        rcases show t=0 ∧ x=0 ∨ t=0 ∧ x=1 ∨ t=1 ∧ x=0 by omega with
          ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact tendsto_pi_nhds.mp (hv.tendsto_at (realmem p)) i
        · exact dh 1
        · exact dh 0
      have e : (mixedD t x F₀ p i:ℂ) = mixedD t x (fun w => f₀ w i) z := by
        have e' (k : Fin 2) := partial_coordinate_trace sm₀ h₀ ef₀ p k i
        simp_rw [partialD_apply (h₀ p)] at e'
        rcases show t=0 ∧ x=0 ∨ t=0 ∧ x=1 ∨ t=1 ∧ x=0 by omega with
          ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ef₀ p i
        · exact e' 1
        · exact e' 0
      rw [e]
      exact le_of_tendsto' (lim.sub tendsto_const_nhds).norm
        (fun n => drift n _ _ (ht.trans hj) z (sub n (realmem p)) i)
    intro p
    have hh := (real_initial_bound hN sm₀ (fun p => hV _ (realmem p)) eF
      (mul_nonneg hT.le hε) (le_refl a) bound).2 p
    rwa [← mul_assoc 6 T ε] at hh

end HyperbolicPlane
