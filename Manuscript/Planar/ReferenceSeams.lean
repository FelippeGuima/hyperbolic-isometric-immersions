import Manuscript.Planar.ProfileRegularity
import HyperbolicPlane.Cells

/-! Agreement of the actual recursive profiles on the zero-switch side of the joins in §3.2. -/
noncomputable section
open scoped Topology ContDiff
namespace HyperbolicPlane.Profiles.Planar.CollarRecursion

private abbrev Agrees {X : Type*} (I : Set ℝ) (f g : Plane → X) :=
  ∀ t ∈ I, ∀ u, f (t,u) = g (t,u)

private theorem partial_agrees {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {I : Set ℝ} (hi : IsOpen I) {f g : Plane → X} (h : Agrees I f g) (i : Fin 2) :
    Agrees I (partialD i f) (partialD i g) := by
  intro t ht u
  have he : f =ᶠ[𝓝 (t,u)] g := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hi.mem_nhds ht)] with p hp
    exact h p.1 hp p.2
  exact congrArg (fun d : Plane →L[ℝ] X => d (if i=0 then (1,0) else (0,1))) he.fderiv_eq

/-- Equality on an open set of slow times, with the angle held independent. -/
structure CoefficientsAgree (I : Set ℝ) (a b : Coefficients) : Prop where
  slow : ∀ i, Set.EqOn (a.m i) (b.m i) I
  osc : ∀ i t, t ∈ I → ∀ u, a.U i (t,u) = b.U i (t,u)

private theorem sums_agree {I : Set ℝ} {a b a' b' : ℕ → Map4}
    (ha : ∀ j, Agrees I (a j) (a' j)) (hb : ∀ j, Agrees I (b j) (b' j)) (i : ℕ) :
    Agrees I (fun p => ∑ j ∈ Finset.Ico 1 i, dot (a j p) (b (i-j) p))
      (fun p => ∑ j ∈ Finset.Ico 1 i, dot (a' j p) (b' (i-j) p)) := by
  intro t ht u
  exact Finset.sum_congr rfl fun j _ => congrArg₂ dot (ha j t ht u) (hb (i-j) t ht u)

private theorem CoefficientsAgree.y {I : Set ℝ} (hi : IsOpen I) {a b : Coefficients}
    (h : CoefficientsAgree I a b) (i : ℕ) : Agrees I (Profiles.y a i) (Profiles.y b i) :=
  fun t ht u => congrArg₂ (· + ·) (h.slow i ht) (partial_agrees hi (h.osc i) 0 t ht u)

private theorem CoefficientsAgree.x {I : Set ℝ} (hi : IsOpen I) {a b : Coefficients}
    (h : CoefficientsAgree I a b) (i : ℕ) : Agrees I (Profiles.x a i) (Profiles.x b i) :=
  partial_agrees hi (h.osc (i+1)) 1

private theorem congr_step (g : Geometry) (cell : Cell) {I : Set ℝ} (hi : IsOpen I)
    (hs : Set.EqOn (switching g.seed g.cell) (switching g.seed cell) I)
    {a b : Coefficients} (hab : CoefficientsAgree I a b) (i : ℕ) :
    let G := inCell g cell
    CoefficientsAgree I (withSlow g a i) (withSlow G b i) ∧
      Agrees I (nextOscillation g (withSlow g a i) i)
        (nextOscillation G (withSlow G b i) i) := by
  let G := inCell g cell
  have hV (t : ℝ) (ht : t ∈ I) (u : ℝ) : velocity g t u = velocity G t u := by
    unfold velocity
    rw [hs ht]
    rfl
  have hX (t : ℝ) (ht : t ∈ I) (u : ℝ) : fullX g t u = fullX G t u := congrArg (_ + ·) (hV t ht u)
  have hQ (t : ℝ) (ht : t ∈ I) (u : ℝ) : Qnormal g t u = Qnormal G t u := by
    unfold Qnormal; rw [hV t ht u]; rfl
  have ht₀ := sums_agree (hab.y hi) (hab.y hi) i
  have hx₀ := sums_agree (hab.y hi) (hab.x hi) i
  have hslow (t : ℝ) (ht : t ∈ I) : nextSlow g a i t = nextSlow G b i t := by
    unfold nextSlow
    simp_rw [show ∀ u, ttSum a i (t,u) = ttSum b i (t,u) from ht₀ t ht,
      show ∀ u, txSum a i (t,u) = txSum b i (t,u) from hx₀ t ht,
      hX t ht, show ∀ u, dt (a.U i) (t,u) = dt (b.U i) (t,u) from partial_agrees hi (hab.osc i) 0 t ht]
    rfl
  let a' := withSlow g a i
  let b' := withSlow G b i
  have hab' : CoefficientsAgree I a' b' := by
    refine ⟨fun j t ht => ?_, hab.osc⟩
    by_cases hj : j = i
    · subst j; simpa only [a', b', withSlow, Function.update_self] using hslow t ht
    · simpa only [a',b',withSlow,Function.update_of_ne hj] using hab.slow j ht
  refine ⟨hab', ?_⟩
  have htx : Agrees I (txSum a' i) (txSum b' i) := sums_agree (hab'.y hi) (hab'.x hi) i
  have htt : Agrees I (ttSum a' (i+1)) (ttSum b' (i+1)) := sums_agree (hab'.y hi) (hab'.y hi) (i+1)
  have hxx : Agrees I (xxSum a' i) (xxSum b' i) := sums_agree (hab'.x hi) (hab'.x hi) i
  have hh : Agrees I (h g a' i) (h G b' i) := by
    intro t ht u; dsimp only [h]; rw [hX t ht, hab'.y hi i t ht, htx t ht]
  have hp (t : ℝ) (ht : t ∈ I) (u : ℝ) :
      primitive (fun v => h g a' i (t,v)) u = primitive (fun v => h G b' i (t,v)) u := by
    simp_rw [hh t ht]
  have hT : Agrees I (T g a' i) (T G b' i) := by
    intro t ht u
    have he : (fun t => primitive (fun v => h g a' i (t,v)) u) =ᶠ[𝓝 t]
        (fun t => primitive (fun v => h G b' i (t,v)) u) := by
      filter_upwards [hi.mem_nhds ht] with s hst; exact hp s hst u
    dsimp only [T,k₀]
    rw [he.deriv_eq, hp t ht]
    simp_rw [htt t ht]
    rfl
  have hq : Agrees I (q g a' i) (q G b' i) := by
    intro t ht u; dsimp only [q]; rw [hxx t ht, hX t ht, show dx (T g a' i) (t,u) = dx (T G b' i) (t,u) from partial_agrees hi hT 1 t ht u]
  have hscaled : Agrees I (scaled g a' i) (scaled G b' i) := by
    intro t ht u; dsimp only [scaled]; rw [hq t ht, hV t ht]; rfl
  have hJ : Agrees I (J g a' i) (J G b' i) := by
    intro t ht u; dsimp only [J]; simp_rw [hscaled t ht, hQ t ht]; rfl
  intro t ht u
  change T g a' i (t,u) + primitive (fun v => J g a' i (t,v)) u =
    T G b' i (t,u) + primitive (fun v => J G b' i (t,v)) u
  simp_rw [hT t ht, hJ t ht]

/-- Cells with the same switch on an open time interval give identical recursive profiles there. -/
theorem coefficients_agree_on_switch (g : Geometry) (cell : Cell) {I : Set ℝ} (hi : IsOpen I)
    (hs : Set.EqOn (switching g.seed g.cell) (switching g.seed cell) I) (L : ℕ) :
    CoefficientsAgree I (coefficients g L) (coefficients (inCell g cell) L) := by
  induction L with
  | zero =>
    refine ⟨fun _ _ _ => rfl, fun i t ht u => ?_⟩
    simp only [coefficients,start,velocity]
    rw [hs ht]
    rfl
  | succ n ih =>
    let G := inCell g cell
    let a := withSlow g (coefficients g n) (n+1)
    let b := withSlow G (coefficients G n) (n+1)
    have ⟨hab,ho⟩ := congr_step g cell hi hs ih (n+1)
    refine ⟨hab.slow, fun j t ht u => ?_⟩
    change (Function.update a.U (n+1+1) (nextOscillation g a (n+1))) j (t,u) =
      (Function.update b.U (n+1+1) (nextOscillation G b (n+1))) j (t,u)
    by_cases hj : j = n+1+1
    · subst j; simpa only [Function.update_self] using ho t ht u
    · simpa only [Function.update_of_ne hj] using hab.osc j t ht u

/-- The smooth open-plateau identities also determine the recursively defined values at its ends. -/
theorem CoefficientsAgree.closure {I : Set ℝ} {a b : Coefficients}
    (h : CoefficientsAgree I a b) (ha : RegularCoefficients a) (hb : RegularCoefficients b) :
    CoefficientsAgree (closure I) a b := by
  refine ⟨fun i => (h.slow i).closure (ha.slow i).continuous (hb.slow i).continuous, ?_⟩
  intro i t ht u
  have he : Set.EqOn (fun t => a.U i (t,u)) (fun t => b.U i (t,u)) I := fun s hs => h.osc i s hs u
  exact he.closure ((ha.osc i).smooth.continuous.comp (continuous_id.prodMk continuous_const))
    ((hb.osc i).smooth.continuous.comp (continuous_id.prodMk continuous_const)) ht

theorem scaling_closure {I : Set ℝ} {a b : Coefficients}
    (h : CoefficientScaling I a b) (ha : RegularCoefficients a) (hb : RegularCoefficients b) :
    CoefficientScaling (closure I) a b := by
  constructor
  · intro i t ht
    have he : Set.EqOn (a.m i) (fun s => collarFactor i • b.m i s) I := fun s hs => h.slow i s hs
    exact he.closure (ha.slow i).continuous ((hb.slow i).continuous.const_smul _) ht
  · intro i t ht u
    have he : Set.EqOn (fun s => a.U i (s,u)) (fun s => collarFactor i • b.U i (s,2*u)) I :=
      fun s hs => h.osc i s hs u
    exact he.closure ((ha.osc i).smooth.continuous.comp (continuous_id.prodMk continuous_const))
      (((hb.osc i).smooth.continuous.comp (continuous_id.prodMk continuous_const)).const_smul _) ht

/-- The two frequency-normalized coefficients used in the slow velocity and physical position. -/
def evaluatedSlow (g : Geometry) (L N i : ℕ) (t : ℝ) : V 4 :=
  (inverseFrequency N g.cell)^i • (coefficients g L).m i t

def evaluatedOsc (g : Geometry) (L N i : ℕ) (p : Plane) : V 4 :=
  (inverseFrequency N g.cell)^i • (coefficients g L).U i (p.1, (N * (multiplier g.cell : ℝ))*p.2)

/-- At a doubling join the actual inner and outer cell coefficients agree at the join,
including the frequency in the physical phase. The one-sided plateaus may be disjoint. -/
theorem evaluated_doubling_join (g : Geometry) (outer : Cell) (hg : Admissible g.seed g.speed g.c g.E)
    {I K : Set ℝ} (hi : IsOpen I) (hk : IsOpen K)
    (hone : ∀ t ∈ I, belongs g.cell t ∧ switching g.seed g.cell t = 1)
    (hzero : ∀ t ∈ K, switching g.seed outer t = 0)
    (hd : multiplier outer = 2 * multiplier g.cell) (L N i : ℕ) {t : ℝ}
    (hin : t ∈ closure I) (hout : t ∈ closure K) (x : ℝ) :
    evaluatedSlow g L N i t = evaluatedSlow (inCell g outer) L N i t ∧
    evaluatedOsc g L N i (t,x) = evaluatedOsc (inCell g outer) L N i (t,x) := by
  let G := inCell g .center
  let O := inCell g outer
  have hinner := scaling_closure (coefficients_double_on_collar g hg I hi hone L)
    (coefficients_regular hg L) (coefficients_regular (g := G) hg L)
  have houter : CoefficientsAgree (closure K) (coefficients O L) (coefficients G L) :=
    (coefficients_agree_on_switch O .center hk (fun t ht => hzero t ht) L).closure
      (coefficients_regular (g := O) hg L) (coefficients_regular (g := G) hg L)
  have hfreq : (N * (multiplier outer : ℝ)) = 2 * (N * (multiplier g.cell : ℝ)) := by
    rw [hd]; push_cast; ring
  have hz : (inverseFrequency N g.cell)^i * collarFactor i = (inverseFrequency N outer)^i := by
    simp only [inverseFrequency, Nat.cast_mul, collarFactor, ← mul_pow]
    rw [hfreq]
    simp only [mul_inv_rev]
  constructor
  · change _ = _ • (coefficients O L).m i t
    unfold evaluatedSlow
    rw [hinner.slow i t hin, houter.slow i hout, smul_smul, hz]
    rfl
  · change _ = (inverseFrequency N outer)^i • (coefficients O L).U i (t,(N * (multiplier outer : ℝ))*x)
    unfold evaluatedOsc
    rw [hinner.osc i t hin, houter.osc i t hout, smul_smul, hz, hfreq]
    simp only [mul_assoc]
    rfl

end HyperbolicPlane.Profiles.Planar.CollarRecursion
