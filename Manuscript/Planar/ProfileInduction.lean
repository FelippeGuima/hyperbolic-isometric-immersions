import Manuscript.Planar.OscillationGrowth
import Manuscript.Planar.WeightedApproximation

/-! The complete weighted recursion from the normalized leading data of §§3.1–3.2. -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles.Planar
open HyperbolicPlane.Profiles.Planar.CollarRecursion

private theorem start_growth (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (B : LeadingGrowth g) :
    RecursiveGrowth (fun cell => start (inCell g cell)) 0 1 := by
  constructor
  · intro i hi hm; omega
  · intro i hi hu
    have he : i=1 := by omega
    subst i
    let G := inCell g
    let z := fun cell (p : Plane) => velocity (G cell) p.1 p.2 - projectedV g p.1
    have hz : ProfileGrowth 1 z := B.velocity.sub (B.projected.mono (by decide))
    have hper (cell : Cell) (t : ℝ) : Function.Periodic (fun u => z cell (t,u)) (2*Real.pi) := by
      intro u
      exact congrArg (· - projectedV g t) ((velocity_smoothProfile (g := G cell) hg).periodic t u)
    have hmean (cell : Cell) (t : ℝ) : mean (fun u => z cell (t,u)) = 0 :=
      centered_velocity_mean (g := G cell) hg t
    simpa only [start,if_pos rfl] using hz.primitive hper hmean

/-- Equations (3.10)–(3.13) preserve the slow and fast growth exponents at every stage. -/
theorem coefficients_growth (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (B : LeadingGrowth g) (n : ℕ) :
    RecursiveGrowth (fun cell => coefficients (inCell g cell) n) n (n+1) := by
  induction n with
  | zero => exact start_growth g hg B
  | succ n ih =>
    let G := inCell g
    let a := fun cell => coefficients (G cell) n
    let b := fun cell => withSlow (G cell) (a cell) (n+1)
    have hb : RecursiveGrowth b (n+1) (n+1) := by
      refine ⟨fun i hi hm => ?_,ih.osc⟩
      by_cases he : i=n+1
      · subst i
        simpa only [b,withSlow,Function.update_self] using
          nextSlow_growth g B (fun cell => coefficients_regular (g := G cell) hg n) ih (n+1) (by omega) le_rfl le_rfl
      · simpa only [b,withSlow,Function.update_of_ne he] using ih.slow i hi (by omega)
    have D (cell : Cell) := (coefficients_levelData (g := G cell) hg Set.univ n).oscillation
    have hU := nextOscillation_growth g B (n+1) (by omega) b hb D
    refine ⟨hb.slow,fun i hi hu => ?_⟩
    change ProfileGrowth _ (fun cell => Function.update ((b cell).U) (n+1+1) (nextOscillation (G cell) (b cell) (n+1)) i)
    by_cases he : i=n+1+1
    · subst i
      rw [show 3*((n+1+1:ℕ):ℤ)-2 = 3*((n+1:ℕ):ℤ)+1 by push_cast; ring]
      simpa only [Function.update_self] using hU
    · simpa only [Function.update_of_ne he] using hb.osc i hi (by omega)

private theorem slow_growth_ordinary (f : Cell → ℝ → V 4) (d : ℤ) (hf : ∀ c, ContDiff ℝ ∞ (f c))
    (h : ProfileGrowth d (fun c (p : Plane) => f c p.1)) (j : ℕ) :
    ∃ C > (0:ℝ), ∀ c t, belongs c t → ‖iteratedDeriv j (f c) t‖ ≤ C*Real.cosh t^d := by
  obtain ⟨C,hC,H⟩ := h.mixed j 0
  refine ⟨C,hC,fun c t ht => ?_⟩
  have he := H c (t,0) ht
  rw [mixedD_timeLift (hf c) j 0] at he
  exact he

/-- The two uniform estimates (3.7), with a common constant across the finitely many degrees. -/
theorem coefficientGrowth_of_leading (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (B : LeadingGrowth g) (L : ℕ) : CoefficientGrowth g L := by
  let G := inCell g
  let S := Finset.Icc 1 L
  let I := {i // i ∈ S}
  have h := coefficients_growth g hg B L
  constructor
  · intro j k
    have hw (i : I) := (h.osc i (Finset.mem_Icc.mp i.property).1
      ((Finset.mem_Icc.mp i.property).2.trans (Nat.le_succ L))).mixed j k
    choose C hc H using hw
    let A := ∑ i, C i
    have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => (hc i).le
    refine ⟨A+1,by linarith,fun c i hi p hp => ?_⟩
    let m : I := ⟨i,hi⟩
    have hb := H m c p hp
    have hle : C m ≤ A := Finset.single_le_sum (f := C) (fun l _ => (hc l).le) (Finset.mem_univ m)
    have hd : (3*(i:ℤ)-2) = ((3*i-2:ℕ):ℤ) := by have := (Finset.mem_Icc.mp hi).1; omega
    change _ ≤ C m*Real.cosh p.1^(3*(i:ℤ)-2) at hb
    rw [hd,zpow_natCast] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · intro j
    have hw (i : I) := slow_growth_ordinary (fun cell => (coefficients (G cell) L).m i)
      (3*(i.val:ℤ)-1) (fun cell => (coefficients_regular (g := G cell) hg L).slow i)
      (h.slow i (Finset.mem_Icc.mp i.property).1 (Finset.mem_Icc.mp i.property).2) j
    choose C hc H using hw
    let A := ∑ i, C i
    have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => (hc i).le
    refine ⟨A+1,by linarith,fun c i hi t ht => ?_⟩
    let m : I := ⟨i,hi⟩
    have hb := H m c t ht
    have hle : C m ≤ A := Finset.single_le_sum (f := C) (fun l _ => (hc l).le) (Finset.mem_univ m)
    have hd : (3*(i:ℤ)-1) = ((3*i-1:ℕ):ℤ) := by have := (Finset.mem_Icc.mp hi).1; omega
    change _ ≤ C m*Real.cosh t^(3*(i:ℤ)-1) at hb
    rw [hd,zpow_natCast] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- The actual finite construction satisfies Proposition 3.1 once its leading frame and
angular data have the stated normalized derivative bounds. -/
theorem constructed_approximates_of_leading (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (B : LeadingGrowth g) : Approximates g.seed g.speed g.c g.E (constructed g.seed g.speed g.c g.E) := by
  intro L hL
  exact ⟨fun N _ => constructed_expansion _ _ _ _ hg L N,
    (constructed_bounds_iff_coefficientGrowth g hg L (by omega)).2 (coefficientGrowth_of_leading g hg B L)⟩


theorem constructed_approximates (s : Seed) (twist c : ℝ) (E : Frame) (h : Admissible s twist c E) :
    Approximates s twist c E (constructed s twist c E) := by
  let g : Geometry := ⟨s,twist,c,E,.center⟩
  exact constructed_approximates_of_leading g h (leadingGrowth g h)

end HyperbolicPlane.Profiles.Planar
