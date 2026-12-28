import Review.RecursionAgreement
import HyperbolicPlane.CellDerivatives

/-! The main definitions allow a smooth extension of the cutoff outside
[0,1] with arbitrary values. The independent definitions require a
constant extension. The comparison below follows the induction of
Manuscript.Planar.ReferenceSeams, changing the seed and keeping the
cell fixed. It identifies the profiles through all orders on each
closed cell and hence the actual maps and twist predicates. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace HyperbolicPlane.Profiles.Planar.CollarRecursion

open private Agrees partial_agrees sums_agree CoefficientsAgree.x CoefficientsAgree.y
  from Manuscript.Planar.ReferenceSeams

private theorem congr_seed_step (g : Geometry) (s : Seed) {I : Set ℝ} (hi : IsOpen I)
    (hs : Set.EqOn (switching g.seed g.cell) (switching s g.cell) I)
    {a b : Coefficients} (hab : CoefficientsAgree I a b) (i : ℕ) :
    let G : Geometry := {g with seed := s}
    CoefficientsAgree I (withSlow g a i) (withSlow G b i) ∧
      Agrees I (nextOscillation g (withSlow g a i) i)
        (nextOscillation G (withSlow G b i) i) := by
  let G : Geometry := {g with seed := s}
  have hV (t : ℝ) (ht : t ∈ I) (u : ℝ) : velocity g t u = velocity G t u := by
    unfold velocity
    rw [hs ht]
    rfl
  have hX (t : ℝ) (ht : t ∈ I) (u : ℝ) : fullX g t u = fullX G t u := congrArg (_ + ·) (hV t ht u)
  have hQ (t : ℝ) (ht : t ∈ I) (u : ℝ) : Qnormal g t u = Qnormal G t u := by
    unfold Qnormal; rw [hV t ht u]; rfl
  have ht₀ := sums_agree (CoefficientsAgree.y hi hab) (CoefficientsAgree.y hi hab) i
  have hx₀ := sums_agree (CoefficientsAgree.y hi hab) (CoefficientsAgree.x hi hab) i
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
  have htx : Agrees I (txSum a' i) (txSum b' i) := sums_agree (CoefficientsAgree.y hi hab') (CoefficientsAgree.x hi hab') i
  have htt : Agrees I (ttSum a' (i+1)) (ttSum b' (i+1)) := sums_agree (CoefficientsAgree.y hi hab') (CoefficientsAgree.y hi hab') (i+1)
  have hxx : Agrees I (xxSum a' i) (xxSum b' i) := sums_agree (CoefficientsAgree.x hi hab') (CoefficientsAgree.x hi hab') i
  have hh : Agrees I (h g a' i) (h G b' i) := by
    intro t ht u; dsimp only [h]; rw [hX t ht, CoefficientsAgree.y hi hab' i t ht, htx t ht]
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

/-- The seed enters only through its switch on the open interval. -/
theorem coefficients_agree_on_seed (g : Geometry) (s : Seed) {I : Set ℝ} (hi : IsOpen I)
    (hs : Set.EqOn (switching g.seed g.cell) (switching s g.cell) I) (L : ℕ) :
    CoefficientsAgree I (coefficients g L) (coefficients ({g with seed := s}) L) := by
  induction L with
  | zero =>
    refine ⟨fun _ _ _ => rfl, fun i t ht u => ?_⟩
    simp only [coefficients,start,velocity]
    rw [hs ht]
    rfl
  | succ n ih =>
    let G : Geometry := {g with seed := s}
    let a := withSlow g (coefficients g n) (n+1)
    let b := withSlow G (coefficients G n) (n+1)
    have ⟨hab,ho⟩ := congr_seed_step g s hi hs ih (n+1)
    refine ⟨hab.slow, fun j t ht u => ?_⟩
    change (Function.update a.U (n+1+1) (nextOscillation g a (n+1))) j (t,u) =
      (Function.update b.U (n+1+1) (nextOscillation G b (n+1))) j (t,u)
    by_cases hj : j = n+1+1
    · subst j; simpa only [Function.update_self] using ho t ht u
    · simpa only [Function.update_of_ne hj] using hab.osc j t ht u

variable {s r : Seed} {c Ω : ℝ}

theorem switch_eqOn (he : EqOn s.χ r.χ (Icc 0 1)) {d : Cell} {t : ℝ}
    (ht : belongs d t) : switching s d t = switching r d t := by
  have hm (j : ℕ) (u : ℝ)
      (h : ((j:ℝ)+1)*width ≤ u ∧ u ≤ (j+2)*width) :
      s.χ (u/width-j-1) = r.χ (u/width-j-1) :=
    he ⟨by linarith [(le_div_iff₀ width_pos).mpr h.1],
      by linarith [(div_le_iff₀ width_pos).mpr h.2]⟩
  cases d with
  | center => rfl
  | positive j => exact hm j t ht
  | negative j => exact hm j (-t) ht

theorem coefficients_eqOn (he : EqOn s.χ r.χ (Icc 0 1))
    (hc : 0 < c) (hc1 : c < 1) (hΩ : 0 < Ω) (d : Cell) (L : ℕ) :
    CoefficientsAgree {t | belongs d t}
      (coefficients ⟨s,Ω,c,normalFrame,d⟩ L)
      (coefficients ⟨r,Ω,c,normalFrame,d⟩ L) := by
  obtain ⟨a,b,hab,hd⟩ := cell_closed_interval d
  let g : Geometry := ⟨s,Ω,c,normalFrame,d⟩
  let G : Geometry := ⟨r,Ω,c,normalFrame,d⟩
  have hopen := coefficients_agree_on_seed g r (isOpen_Ioo (a := a) (b := b))
    (fun t ht => switch_eqOn he ((hd t).mpr (Ioo_subset_Icc_self ht))) L
  have hclosed := hopen.closure (coefficients_regular (g := g) (admissible s hΩ hc hc1) L)
    (coefficients_regular (g := G) (admissible r hΩ hc hc1) L)
  rw [show {t | belongs d t} = closure (Ioo a b) by rw [closure_Ioo hab.ne]; exact Set.ext hd]
  exact hclosed

theorem family_eq_of_cutoff (he : EqOn s.χ r.χ (Icc 0 1))
    (hc : 0 < c) (hc1 : c < 1) (hΩ : 0 < Ω) :
    (constructed s Ω c normalFrame).F = (constructed r Ω c normalFrame).F := by
  funext L N p
  have hm (t : ℝ) (i : ℕ) :
      (coefficients ⟨s,Ω,c,normalFrame,cellAt t⟩ L).m i t =
      (coefficients ⟨r,Ω,c,normalFrame,cellAt t⟩ L).m i t :=
    (coefficients_eqOn he hc hc1 hΩ _ L).slow i (cellAt_spec t)
  have hu (i : ℕ) (θ : ℝ) :
      (coefficients ⟨s,Ω,c,normalFrame,cellAt p.1⟩ L).U i (p.1,θ) =
      (coefficients ⟨r,Ω,c,normalFrame,cellAt p.1⟩ L).U i (p.1,θ) :=
    (coefficients_eqOn he hc hc1 hΩ _ L).osc i p.1 (cellAt_spec p.1) θ
  simp only [constructed,slowCurve,hm,hu,seedY]

theorem strongTwist_eq_of_cutoff (he : EqOn s.χ r.χ (Icc 0 1)) (c Ω : ℝ) :
    StrongTwist (Data s c Ω) ↔ StrongTwist (Data r c Ω) := by
  have hd (d : Cell) (p : Plane) (hp : belongs d p.1) :
      dt (phase (inCell (Data s c Ω) d)) p =
        dt (phase (inCell (Data r c Ω) d)) p := by
    apply partial_eq_on_cell (phase_smooth _) (phase_smooth _) d _ _ p hp
    intro y hy
    change Ω * y.1 + IndependentApproximation.ψ IndependentApproximation.balanceRoot
      (switching s d y.1) y.2 = Ω * y.1 +
      IndependentApproximation.ψ IndependentApproximation.balanceRoot (switching r d y.1) y.2
    rw [switch_eqOn he hy]
  exact forall_congr' fun d => forall_congr' fun p => forall_congr' fun hp => by
    rw [hd d p hp]
    rfl

end HyperbolicPlane.Profiles.Planar.CollarRecursion
