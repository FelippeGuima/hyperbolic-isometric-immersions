import HyperbolicSpace.Definitions
import HyperbolicPlane.NewtonStep
import HyperbolicPlane.TubeDisplacement
import HyperbolicPlane.BidiskHolomorphy
import Mathlib.Analysis.Complex.LocallyUniformLimit

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Bootstrap and convergence of the rational Newton iteration in §6. -/

noncomputable section
open Set Filter
open scoped BigOperators Topology ContDiff
namespace HyperbolicPlane
open private width_continuous partialD_apply widths from HyperbolicPlane.NewtonStep
open private weight_one_le from HyperbolicPlane.WeightedCauchy
open private partial_analytic real_trace_analytic from HyperbolicPlane.RealRestriction
open private partial_coordinate_trace from HyperbolicPlane.ComplexOperator

/-- A positive majorant can be iterated without dividing by a possibly zero defect. -/
def newtonDefectMajorant (Q B ε : ℝ) : ℕ → ℝ
  | 0 => ε
  | n+1 => Q * B^n * (newtonDefectMajorant Q B ε n)^2

private theorem complexMetricEntries_analytic {f : ℂ × ℂ → Fin 4 → ℂ} {z : ℂ × ℂ}
    (hf : AnalyticAt ℂ f z) : AnalyticAt ℂ (complexMetricEntries f) z := by
  have h (i k : Fin 2) : AnalyticAt ℂ (fun w => complexMetricEntry f w i k) z := by
    have pd (a : Fin 2) : AnalyticAt ℂ (partialD a f) z :=
      (hf.fderiv.contDiffAt (n := ω) |>.clm_apply contDiffAt_const).analyticAt
    apply Finset.univ.analyticAt_fun_sum
    intro u _
    exact (analyticAt_pi_iff.mp (pd i) u).mul (analyticAt_pi_iff.mp (pd k) u)
  apply AnalyticAt.pi
  intro k
  fin_cases k
  · exact h 0 0
  · exact h 0 1
  · exact h 1 1

private theorem complexMetricEntries_trace {F : Surface} {f : ℂ × ℂ → Fin 4 → ℂ}
    (hF : ContDiff ℝ ∞ F) (hf : ∀ p, AnalyticAt ℂ f (realPlaneInclusion p))
    (h : ∀ p i, (F p i : ℂ) = f (realPlaneInclusion p) i) (p : Plane) (k : Fin 3) :
    (metricEntries F p k : ℂ) = complexMetricEntries f (realPlaneInclusion p) k := by
  have hh := partial_coordinate_trace hF hf h p
  fin_cases k <;> simp [complexMetricEntries, complexMetricEntry, metricEntries,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← hh, Fin.sum_univ_four]; ring

private theorem iter_partial_add_at (i : Fin 2) (n : ℕ) {f g h : ℂ × ℂ → ℂ}
    {z : ℂ × ℂ} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) (hh : h =ᶠ[𝓝 z] f+g) :
    AnalyticAt ℂ ((partialD i)^[n] f) z ∧ AnalyticAt ℂ ((partialD i)^[n] g) z ∧
    (partialD i)^[n] h =ᶠ[𝓝 z] (partialD i)^[n] f + (partialD i)^[n] g := by
  induction n with
  | zero => exact ⟨hf,hg,hh⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    refine ⟨partial_analytic ih.1 i,partial_analytic ih.2.1 i,?_⟩
    filter_upwards [ih.2.2.fderiv (𝕜 := ℂ), ih.1.eventually_analyticAt, ih.2.1.eventually_analyticAt]
      with w hw hf' hg'
    rw [fderiv_add hf'.differentiableAt hg'.differentiableAt] at hw
    exact congrArg (fun L : (ℂ × ℂ →L[ℂ] ℂ) => L (if i = 0 then (1,0) else (0,1))) hw

theorem mixedD_complex_add_at (t x : ℕ) {f g : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    mixedD t x (f+g) z = mixedD t x f z + mixedD t x g z := by
  obtain ⟨a,b,c⟩ := iter_partial_add_at 1 x hf hg (Filter.EventuallyEq.rfl (f := f+g))
  exact (iter_partial_add_at 0 t a b c).2.2.eq_of_nhds

theorem newtonWidth_antitone : Antitone newtonWidth := by
  apply antitone_nat_of_succ_le
  intro n
  have h := widths n
  exact (h.2.1.trans h.2.2.1).le

private theorem iterate_real_trace_smooth {f : ℂ × ℂ → Fin 4 → ℂ} {F : Surface}
    (hf : ∀ p, AnalyticAt ℂ f (realPlaneInclusion p))
    (e : ∀ p i, (F p i : ℂ) = f (realPlaneInclusion p) i) : ContDiff ℝ ∞ F :=
  (contDiff_piLp 2).mpr fun i => contDiff_iff_contDiffAt.mpr fun p =>
    (real_trace_analytic (fun q => e q i) (analyticAt_pi_iff.mp (hf p) i)).contDiffAt

/-- A finite partial sum of every mixed jet increment, including the value.
The iterate is the actual nonlinear recursion and the margin is propagated on
its full shrinking neighborhood. -/
theorem RationalOperator.newton_bootstrap {q j : ℕ} (R : RationalOperator q j) (hR : R.RightInverse)
    (b E P K a d κ : ℝ) (hb : 0 ≤ b) (hK : 0 < K) (had : d ≤ a)
    (hE : 2*(P+b*(q+1)) ≤ E) (ha : P+b*(q+j)+a ≤ E) :
    ∃ A > (0:ℝ), ∃ Q > (0:ℝ), ∀ {N : ℕ}, 1 ≤ N →
    ∀ (G : ℂ × ℂ → SymEntries ℂ) (g : Tensor) (f₀ : ℂ × ℂ → Fin 4 → ℂ) (F₀ : Surface)
      (J : ℂ × ℂ → JetVar j → ℂ) (ε : ℝ),
    let B := (2:ℝ)^(2*(q+1))
    let η := newtonDefectMajorant Q B ε
    let f := R.newtonIterate G f₀
    let D := fun n => weightedDomain N b (newtonWidth n)
    let inc := fun n => (2:ℝ)^(n*(q+j))*η n
    0 ≤ ε → newtonScaled Q B η 0 ≤ 1/2 → A*(2*(2:ℝ)^((q+j)*((q+j)+1)))*ε ≤ κ/2 →
    AnalyticOnNhd ℂ G (D 0) → AnalyticOnNhd ℂ f₀ (D 0) →
    (∀ p k, (g p k : ℂ) = G (realPlaneInclusion p) k) →
    (∀ p i, (F₀ p i : ℂ) = f₀ (realPlaneInclusion p) i) →
    (∀ z ∈ D 0, ∀ k, weight N z.1.re ^ E * ‖(G-complexMetricEntries f₀) z k‖ ≤ ε) →
    (∀ z ∈ D 0, ∀ v, ‖complexJet j f₀ z v - J z v‖ ≤ κ/2 * weight N z.1.re ^ (-d)) →
    (∀ n (u : ℂ × ℂ → Fin 4 → ℂ),
      (∀ z ∈ D n, ∀ v, ‖complexJet j u z v - J z v‖ ≤ κ * weight N z.1.re ^ (-d)) →
      NewtonCoefficientBounds R N b (newtonWidth n) P K u) →
    ∀ n, AnalyticOnNhd ℂ (f n) (D n) ∧
      (∃ F : Surface, ∀ p i, (F p i : ℂ) = f n (realPlaneInclusion p) i) ∧
      (∀ z ∈ D n, ∀ k, weight N z.1.re ^ E * ‖(G-complexMetricEntries (f n)) z k‖ ≤ η n) ∧
      (∀ t x : ℕ, t+x ≤ j → ∀ z ∈ D n, ∀ i,
       ‖mixedD t x (fun w => f n w i) z - mixedD t x (fun w => f₀ w i) z‖ ≤
       A * (∑ k ∈ Finset.range n, inc k) * weight N z.1.re ^ (-a)) := by
  obtain ⟨A,hA,step⟩ := R.newton_step_bound j b E P K hb hK
  obtain ⟨Q,hQ,quad⟩ := R.newton_quadratic_bound hR b E P K hb hK hE
  refine ⟨A,hA,Q,hQ,?_⟩
  intro N hN G g f₀ F₀ J ε B η f D inc hε hsmall hmargin hG h₀ eg ef₀ e₀ j₀ stable
  have hB : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hη (n : ℕ) : 0 ≤ η n := by
    cases n with
    | zero => exact hε
    | succ n => exact mul_nonneg (mul_nonneg hQ.le (pow_nonneg (zero_le_one.trans hB) _)) (sq_nonneg _)
  have hpartial (n : ℕ) : A * (∑ k ∈ Finset.range n, inc k) ≤ κ/2 := by
    have h := newton_weighted_partial_sum (q+j) n hQ hB (fun k _ => hη k) (fun _ _ => le_rfl) hsmall
    exact (mul_le_mul_of_nonneg_left h hA.le).trans (by simpa only [newtonDefectMajorant,η,mul_assoc] using hmargin)
  have sub0 (n : ℕ) : D n ⊆ D 0 := weightedDomain_mono hN (newtonWidth_antitone (Nat.zero_le n))
  intro n
  induction n with
  | zero => exact ⟨h₀,⟨F₀,ef₀⟩,e₀,by intros; simp [f,RationalOperator.newtonIterate]⟩
  | succ n ih =>
    obtain ⟨hf,⟨F,ef⟩,he,hd⟩ := ih
    have sub : D (n+1) ⊆ D n := weightedDomain_mono hN (newtonWidth_antitone (Nat.le_succ n))
    let e := G-complexMetricEntries (f n)
    let v := R.complexRun (f n) e
    have hc := stable n (f n) (by
      intro z hz u
      have hW := weight_one_le hN z.1.re
      have hwPow := Real.rpow_le_rpow_of_exponent_le hW (neg_le_neg had)
      have hnow := hd _ _ u.1.val.property z hz u.2
      have hjet : ‖complexJet j (f n) z u - complexJet j f₀ z u‖ ≤ κ/2 * weight N z.1.re ^ (-d) :=
        hnow.trans (mul_le_mul (hpartial n) hwPow (Real.rpow_nonneg (zero_le_one.trans hW) _)
          (by have h := hpartial 0; simpa using h))
      have htri := dist_triangle (complexJet j (f n) z u) (complexJet j f₀ z u) (J z u)
      simp only [dist_eq_norm] at htri
      linarith [j₀ z (sub0 n hz) u])
    have emem (p : Plane) := realPlaneInclusion_mem_weightedDomain hN b (newtonWidth_pos n) p
    have hF := iterate_real_trace_smooth (fun p => hf _ (emem p)) ef
    have heA : AnalyticOnNhd ℂ e (D n) := fun z hz =>
      (hG z (sub0 n hz)).sub (complexMetricEntries_analytic (hf z hz))
    have ev (p : Plane) (k : Fin 3) : ((g-metricEntries F) p k : ℂ) = e (realPlaneInclusion p) k := by
      change ((g p k - metricEntries F p k : ℝ) : ℂ) = _
      rw [Complex.ofReal_sub,eg,complexMetricEntries_trace hF (fun u => hf _ (emem u)) ef]
      rfl
    have hH : ContDiff ℝ ∞ (g-metricEntries F) := contDiff_pi.mpr fun k =>
      contDiff_iff_contDiffAt.mpr fun p =>
        (real_trace_analytic (fun u => ev u k) (analyticAt_pi_iff.mp (heA _ (emem p)) k)).contDiffAt
    have hv : AnalyticOnNhd ℂ v (D n) := fun z hz => R.complexRun_analytic (hf z hz) (heA z hz) (hc.nonzero z hz)
    have hev := R.complexRun_real_trace hF (fun p => hf _ (emem p)) (fun p => heA _ (emem p)) ef ev
    refine ⟨fun z hz => (hf z (sub hz)).add (hv z (sub hz)), ⟨F+R.run F (g-metricEntries F),?_⟩,
      quad hN G (f n) hf heA hc F (g-metricEntries F) hF hH ef ev (hη n) he,?_⟩
    · intro p i
      change ((F p i + R.run F (g-metricEntries F) p i : ℝ) : ℂ) = _
      rw [Complex.ofReal_add,ef,hev]
      rfl
    · intro t x htx z hz i
      let W := weight N z.1.re
      have hW := weight_one_le hN z.1.re
      have hW0 := zero_le_one.trans hW
      have hder := step hN (f n) e hf heA hc (hη n) he t x htx z hz i
      have hp : W^(-E+P+b*(q+(t+x:ℕ))) ≤ W^(-a) := by
        apply Real.rpow_le_rpow_of_exponent_le hW
        have htx' : ((t+x:ℕ):ℝ) ≤ j := by exact_mod_cast htx
        linarith [mul_le_mul_of_nonneg_left (add_le_add_left htx' (q:ℝ)) hb]
      have htwo : (2:ℝ)^(n*(q+(t+x))) ≤ (2:ℝ)^(n*(q+j)) :=
        pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left n (Nat.add_le_add_left htx q))
      have hcurr : ‖mixedD t x (fun w => v w i) z‖ ≤ A*inc n*W^(-a) := by
        refine hder.trans ((mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left htwo hA.le)
          hp (Real.rpow_nonneg hW0 _) (by positivity)) (hη n)).trans_eq ?_)
        dsimp only [inc]; ring
      change ‖mixedD t x ((fun w => f n w i)+(fun w => v w i)) z - _‖ ≤ _
      rw [mixedD_complex_add_at t x (analyticAt_pi_iff.mp (hf z (sub hz)) i) (analyticAt_pi_iff.mp (hv z (sub hz)) i),
        add_sub_right_comm,Finset.sum_range_succ]
      exact (norm_add_le _ _).trans ((add_le_add (hd t x htx z (sub hz) i) hcurr).trans_eq (by ring))

/-- On an open subset of the bidisk, uniform convergence of analytic
functions implies joint analyticity of the limit and convergence of each
coordinate derivative. -/
theorem newton_uniform_limit {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    {u : ℕ → ℂ × ℂ → ℂ} {v : ℂ × ℂ → ℂ} (hu : ∀ n, AnalyticOnNhd ℂ (u n) U)
    (h : TendstoUniformlyOn u v atTop U) :
    AnalyticOnNhd ℂ v U ∧ ∀ z ∈ U, ∀ i : Fin 2,
      Tendsto (fun n => partialD i (u n) z) atTop (𝓝 (partialD i v z)) := by
  have slices (L : ℂ → ℂ × ℂ) (hL : Differentiable ℂ L) :
      DifferentiableOn ℂ (v ∘ L) (L ⁻¹' U) ∧
      TendstoLocallyUniformlyOn (fun n => deriv (u n ∘ L)) (deriv (v ∘ L)) atTop (L ⁻¹' U) := by
    have hopen := hU.preimage hL.continuous
    have hconv := (h.comp L).tendstoLocallyUniformlyOn
    have hdiff : ∀ᶠ n in atTop, DifferentiableOn ℂ (u n ∘ L) (L ⁻¹' U) :=
      Eventually.of_forall fun n w hw => ((hu n _ hw).differentiableAt.comp w (hL w)).differentiableWithinAt
    exact ⟨hconv.differentiableOn hdiff hopen,hconv.deriv hdiff hopen⟩
  have an : AnalyticOnNhd ℂ v U := by
    apply Bidisk.analyticOnNhd_of_separately_differentiable hU
      (h.continuousOn (Eventually.of_forall fun n => (hu n).continuousOn))
    · intro z hz
      let L := fun w : ℂ => (w,z.2)
      have hL : Differentiable ℂ L := differentiable_id.prodMk (differentiable_const z.2)
      exact (slices L hL).1.differentiableAt ((hU.preimage hL.continuous).mem_nhds hz)
    · intro z hz
      let L := fun w : ℂ => (z.1,w)
      have hL : Differentiable ℂ L := (differentiable_const z.1).prodMk differentiable_id
      exact (slices L hL).1.differentiableAt ((hU.preimage hL.continuous).mem_nhds hz)
  refine ⟨an,?_⟩
  intro z hz i
  let v₀ : ℂ × ℂ := if i = 0 then (1,0) else (0,1)
  let L (w : ℂ) := z+w • v₀
  have hL : Differentiable ℂ L := fun w =>
    (((hasDerivAt_id w).smul_const v₀).const_add z).differentiableAt
  have hzero : (0:ℂ) ∈ L ⁻¹' U := by simpa [L] using hz
  have eqn (n : ℕ) := partialD_eq_deriv_coordinateLine i (hu n z hz)
  simpa only [eqn, partialD_eq_deriv_coordinateLine i (an z hz)] using (slices L hL).2.tendsto_at hzero

/-- Summable bounds on successive differences construct a uniform limit. -/
theorem newton_limit_of_increments {X : Type*} {u : ℕ → X → ℂ} {U : Set X} {c : ℕ → ℝ}
    (hc : Summable c) (h : ∀ n z, z ∈ U → ‖u (n+1) z - u n z‖ ≤ c n) :
    ∃ v : X → ℂ, TendstoUniformlyOn u v atTop U := by
  let v (z : X) := u 0 z + ∑' n, (u (n+1) z - u n z)
  refine ⟨v,?_⟩
  have conv := tendstoUniformlyOn_tsum_nat hc h
  rw [Metric.tendstoUniformlyOn_iff] at conv ⊢
  intro ε hε
  filter_upwards [conv ε hε] with n hn z hz
  have he : ∑ k ∈ Finset.range n, (u (k+1) z - u k z) = u n z - u 0 z :=
    Finset.sum_range_sub (fun k => u k z) n
  have diff := hn z hz
  rw [he, dist_eq_norm] at diff
  rw [dist_eq_norm]
  simpa only [v,sub_sub_eq_add_sub,add_comm (u 0 z)] using diff

/-- The coefficient-margin premise of the bootstrap follows from (6.3), with
both exponents fixed before the truncation-dependent constants. -/
theorem RationalOperator.newton_coefficient_margin {q j : ℕ} (R : RationalOperator q j)
    (c₀ D : ℝ) (hc₀ : 0 ≤ c₀) (hD : 0 ≤ D) :
    ∃ d P : ℝ, 0 ≤ d ∧ 0 ≤ P ∧ ∀ (CF : ℕ → ℝ) (c : ℝ), (∀ r, 0 < CF r) → 0 < c →
    ∃ κ > (0:ℝ), κ ≤ 1 ∧ ∃ K > (0:ℝ), ∀ N : ℕ, 1 ≤ N → ∀ F : Surface,
    R.DenominatorBound D c N F →
    (∀ t x : ℕ, 0 < t+x → ∀ p : Plane,
      ‖mixedD t x F p‖ ≤ CF (t+x) * weight N p.1 ^ ((t+x : ℕ) + c₀)) →
    ∀ b s : ℝ, ∀ f : ℂ × ℂ → Fin 4 → ℂ,
    (∀ z ∈ weightedDomain N b s, ∀ v,
      ‖complexJet j f z v - (jet j F (z.1.re,z.2.re) v : ℂ)‖ ≤ κ * weight N z.1.re ^ (-d)) →
    NewtonCoefficientBounds R N b s P K f := by
  obtain ⟨d,P,hd,hP,outer⟩ := JetStability.operator_jet_margin R c₀ D hc₀ hD
  refine ⟨d,P,hd,hP,?_⟩
  intro CF c hCF hc
  obtain ⟨κ,hκ,hκ₁,K,hK,inner⟩ := outer CF c hCF hc
  refine ⟨κ,hκ,hκ₁,K,hK,?_⟩
  intro N hN F hden hder b s f hjet
  have compare (z : ℂ × ℂ) (hz : z ∈ weightedDomain N b s) :=
    inner N hN F hden hder (z.1.re,z.2.re) (complexJet j f z) (hjet z hz)
  refine ⟨?_,fun z hz i k l => (compare z hz i k l).2⟩
  intro z hz i k l
  apply norm_pos_iff.mp
  exact (mul_pos (half_pos hc) (Real.rpow_pos_of_pos (zero_lt_one.trans_le (weight_one_le hN z.1.re)) _)).trans_le
    (compare z hz i k l).1

/-- Passage to the real analytic isometric limit. The summable bound is on
the values of the actual increments. The coordinate derivatives needed for
the metric converge by the bidisk limit theorem. -/
theorem newton_metric_limit {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hreal : ∀ p, realPlaneInclusion p ∈ U)
    (f : ℕ → ℂ × ℂ → Fin 4 → ℂ) (g : Tensor) (G : ℂ × ℂ → SymEntries ℂ)
    (eg : ∀ p k, (g p k : ℂ) = G (realPlaneInclusion p) k)
    (hf : ∀ n, AnalyticOnNhd ℂ (f n) U)
    (hr : ∀ n, ∃ F : Surface, ∀ p i, (F p i : ℂ) = f n (realPlaneInclusion p) i)
    {c : ℕ → ℝ} (hc : Summable c)
    (hinc : ∀ n z, z ∈ U → ∀ i, ‖f (n+1) z i - f n z i‖ ≤ c n)
    (hdef : ∀ p k, Tendsto (fun n => (G-complexMetricEntries (f n)) (realPlaneInclusion p) k) atTop (𝓝 0)) :
    ∃ F : Surface, (∀ p, AnalyticAt ℝ F p) ∧ metricEntries F = g ∧
      (∀ p i, Tendsto (fun n => f n (realPlaneInclusion p) i) atTop (𝓝 (F p i : ℂ))) ∧
      ∀ p i k, Tendsto (fun n => partialD k (fun w => f n w i) (realPlaneInclusion p))
        atTop (𝓝 (partialD k F p i : ℂ)) := by
  choose v conv using fun i : Fin 4 => newton_limit_of_increments (u := fun n z => f n z i) hc (fun n z hz => hinc n z hz i)
  let V (z : ℂ × ℂ) (i : Fin 4) := v i z
  have lim (i : Fin 4) := newton_uniform_limit (u := fun n z => f n z i) hU (fun n z hz => analyticAt_pi_iff.mp (hf n z hz) i) (conv i)
  have hV : AnalyticOnNhd ℂ V U := fun z hz => AnalyticAt.pi fun i => (lim i).1 z hz
  let F (p : Plane) : Ambient := WithLp.toLp 2 (fun i => (V (realPlaneInclusion p) i).re)
  have eF (p : Plane) (i : Fin 4) : (F p i : ℂ) = V (realPlaneInclusion p) i := by
    have him := Complex.continuous_im.continuousAt.tendsto.comp ((conv i).tendsto_at (hreal p))
    have hzero (n : ℕ) : (f n (realPlaneInclusion p) i).im = 0 := by
      obtain ⟨u,eu⟩ := hr n
      rw [← eu]; rfl
    have hval : (V (realPlaneInclusion p) i).im = 0 := tendsto_nhds_unique him (by simpa only [Function.comp_def, hzero] using (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ))))
    exact Complex.ext rfl hval.symm
  have hF : ∀ p, AnalyticAt ℝ F p := by
    intro p
    apply ContDiffAt.analyticAt
    apply (contDiffAt_piLp 2).mpr
    exact fun i => (real_trace_analytic (fun p => eF p i) (analyticAt_pi_iff.mp (hV _ (hreal p)) i)).contDiffAt
  have sm : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.mpr fun p => (hF p).contDiffAt
  have deriv (p : Plane) (i : Fin 4) (k : Fin 2) :
      Tendsto (fun n => partialD k (fun w => f n w i) (realPlaneInclusion p)) atTop (𝓝 (partialD k F p i : ℂ)) := by
    rw [partial_coordinate_trace sm (fun p => hV _ (hreal p)) eF, partialD_apply (hV _ (hreal p))]
    exact (lim i).2 _ (hreal p) k
  refine ⟨F,hF,?_,fun p i => (eF p i).symm ▸ (conv i).tendsto_at (hreal p),deriv⟩
  funext p k
  let z := realPlaneInclusion p
  have hmetric (i l : Fin 2) : Tendsto (fun n => complexMetricEntry (f n) z i l) atTop
      (𝓝 (complexMetricEntry V z i l)) := by
    have hd (i : Fin 2) (a : Fin 4) : Tendsto (fun n => partialD i (f n) z a) atTop (𝓝 (partialD i V z a)) := by
      simp_rw [partialD_apply (hV z (hreal p)),partialD_apply (hf _ z (hreal p))]
      exact (lim a).2 z (hreal p) i
    exact tendsto_finset_sum _ fun a _ => (hd i a).mul (hd l a)
  have hm : Tendsto (fun n => complexMetricEntries (f n) z k) atTop (𝓝 (complexMetricEntries V z k)) := by
    fin_cases k
    · exact hmetric 0 0
    · exact hmetric 0 1
    · exact hmetric 1 1
  apply Complex.ofReal_injective
  rw [complexMetricEntries_trace sm (fun p => hV _ (hreal p)) eF,eg]
  have eq : G z k - complexMetricEntries V z k = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.sub hm) (hdef p k)
  exact (sub_eq_zero.mp eq).symm

private theorem ambient_of_components {x : Ambient} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, ‖x i‖ ≤ B) : ‖x‖ ≤ 2*B := by
  have hs : ∑ i, ‖x i‖^2 ≤ ∑ _i : Fin 4, B^2 :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
  rw [← EuclideanSpace.norm_sq_eq] at hs
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hs
  nlinarith [norm_nonneg x]

/-- Completion of the Newton half of Proposition 6.1. A holomorphic starting
map with (6.7)–(6.8) yields the real analytic exact metric and a weighted
value and Fréchet derivative estimate relative to its real trace. -/
theorem RationalOperator.newton_correction {q j : ℕ} (R : RationalOperator q j) (hR : R.RightInverse)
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
    ∃ F : Surface, (∀ p, AnalyticAt ℝ F p) ∧ metricEntries F = g ∧ ∀ p : Plane,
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
    simp only [Nat.add_zero,Nat.cast_zero,add_zero,mixedD,Function.iterate_zero_apply] at raw
    exact raw.trans ((mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left two hA₀.le) wp
      (Real.rpow_nonneg (zero_le_one.trans (weight_one_le hN _)) _) (by positivity)) (hη n)).trans_eq (by dsimp [inc]; ring))
  have err (p : Plane) (k : Fin 3) : Tendsto (fun n => (G-complexMetricEntries (f n)) (realPlaneInclusion p) k) atTop (𝓝 0) := by
    let z := realPlaneInclusion p
    have wp := Real.rpow_pos_of_pos (zero_lt_one.trans_le (weight_one_le hN z.1.re)) E
    apply squeeze_zero_norm (a := fun n => η n / weight N z.1.re ^ E)
    · intro n
      apply (le_div_iff₀ wp).mpr
      simpa only [mul_comm (weight N z.1.re ^ E)] using (alln n).2.2.1 z (sub n (realmem p)) k
    · simpa using hηsumm.tendsto_atTop_zero.div_const (weight N z.1.re ^ E)
  obtain ⟨F,hF,hmet,hv,hdv⟩ := newton_metric_limit hopen realmem f g G eg
    (fun n => (alln n).1.mono (sub n)) hreal (hsumm.mul_left A₀) incBound err
  refine ⟨F,hF,hmet,?_⟩
  intro p
  let z := realPlaneInclusion p
  let M := T*ε*weight N p.1 ^ (-a)
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hT.le hε) (Real.rpow_nonneg (zero_le_one.trans (weight_one_le hN _)) _)
  have sm₀ := iterate_real_trace_smooth (fun p => hf₀ _ (realPlaneInclusion_mem_weightedDomain hN b zero_lt_one p)) ef₀
  have val (i : Fin 4) : ‖(F p-F₀ p) i‖ ≤ M := by
    have lim := ((hv p i).sub (tendsto_const_nhds (x := f₀ z i))).norm
    have hval := le_of_tendsto' lim (fun n => drift n 0 0 (by omega) z (sub n (realmem p)) i)
    change ‖(F p i:ℂ) - f₀ (realPlaneInclusion p) i‖ ≤ M at hval
    simpa only [← ef₀,← Complex.ofReal_sub,Complex.norm_real] using hval
  have dif (k : Fin 2) (i : Fin 4) : ‖(partialD k F p-partialD k F₀ p) i‖ ≤ M := by
    have ed := partial_coordinate_trace sm₀ (fun p => hf₀ _ (realPlaneInclusion_mem_weightedDomain hN b zero_lt_one p)) ef₀ p k i
    rw [partialD_apply (hf₀ z (realPlaneInclusion_mem_weightedDomain hN b zero_lt_one p))] at ed
    have lim := ((hdv p i k).sub (tendsto_const_nhds (x := partialD k (fun w => f₀ w i) z))).norm
    have hd (n : ℕ) : ‖partialD k (fun w => f n w i) z - partialD k (fun w => f₀ w i) z‖ ≤ M := by
      fin_cases k
      · exact drift n 1 0 (by omega) z (sub n (realmem p)) i
      · exact drift n 0 1 (by omega) z (sub n (realmem p)) i
    have hdiff := le_of_tendsto' lim hd
    simpa only [← ed,← Complex.ofReal_sub,Complex.norm_real] using hdiff
  have hax (k : Fin 2) : ‖partialD k F p - partialD k F₀ p‖ ≤ 2*M := ambient_of_components hM (dif k)
  have hop := plane_operator_bound (fderiv ℝ (F-F₀) p)
  rw [fderiv_sub (hF p).differentiableAt (sm₀.differentiable (by simp) p)] at hop ⊢
  change ‖fderiv ℝ F p - fderiv ℝ F₀ p‖ ≤ ‖partialD 0 F p-partialD 0 F₀ p‖ + ‖partialD 1 F p-partialD 1 F₀ p‖ at hop
  have hvb := ambient_of_components hM val
  calc _ ≤ 6*M := by linarith [hax 0,hax 1]
       _ = _ := by dsimp [M]; ring

/-- Add the initial real smoothing error to the Newton correction, in the
value and Fréchet operator norms of the reviewed conclusion. -/
theorem newton_correction_add_initial {N : ℕ} (hN : 1 ≤ N) {a A₀ C S : ℝ}
    (hA : A₀ ≤ a) (hC : 0 ≤ C) {F F₀ Fref : Surface}
    (hF : Differentiable ℝ F) (hF₀ : Differentiable ℝ F₀) (hFref : Differentiable ℝ Fref)
    (hnew : ∀ p : Plane, ‖F p-F₀ p‖ + ‖fderiv ℝ (F-F₀) p‖ ≤ C*weight N p.1 ^ (-a))
    (hini : ∀ p : Plane, ‖F₀ p-Fref p‖ + ‖fderiv ℝ (F₀-Fref) p‖ ≤ S*weight N p.1 ^ (-A₀)) :
    ∀ p : Plane, ‖F p-Fref p‖ + ‖fderiv ℝ (F-Fref) p‖ ≤ (C+S)*weight N p.1 ^ (-A₀) := by
  intro p
  have first := dist_triangle (F p) (F₀ p) (Fref p)
  have second := dist_triangle (fderiv ℝ F p) (fderiv ℝ F₀ p) (fderiv ℝ Fref p)
  simp only [dist_eq_norm] at first second
  have h1 := hnew p
  have h2 := hini p
  rw [fderiv_sub (hF p) (hF₀ p)] at h1
  rw [fderiv_sub (hF₀ p) (hFref p)] at h2
  rw [fderiv_sub (hF p) (hFref p),add_mul]
  linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (weight_one_le hN p.1) (neg_le_neg hA)) hC]

end HyperbolicPlane
