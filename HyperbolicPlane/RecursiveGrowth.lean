import HyperbolicPlane.SlowSource

/-! The weighted induction in §3.2, including cancellation in the slow mixed source. -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles
open CollarRecursion

/-- At an intermediate stage the oscillatory array has one more known index than the slow array. -/
structure RecursiveGrowth (a : Cell → Coefficients) (M U : ℕ) : Prop where
  slow : ∀ i, 1 ≤ i → i ≤ M →
    ProfileGrowth (3*(i:ℤ)-1) (fun c (p : Plane) => (a c).m i p.1)
  osc : ∀ i, 1 ≤ i → i ≤ U →
    ProfileGrowth (3*(i:ℤ)-2) (fun c => (a c).U i)

namespace RecursiveGrowth

variable {a : Cell → Coefficients} {M U : ℕ}

theorem slowVelocity (H : RecursiveGrowth a M U) (i : ℕ) (hi : 1 ≤ i) (hm : i ≤ M) (hu : i ≤ U) :
    ProfileGrowth (3*(i:ℤ)-1) (fun cell => y (a cell) i) :=
  (H.slow i hi hm).add (((H.osc i hi hu).derivAxis 0).mono (by omega))

theorem fastVelocity (H : RecursiveGrowth a M U) (j : ℕ) (hj : j+1 ≤ U) :
    ProfileGrowth (3*(j:ℤ)+1) (fun cell => x (a cell) j) :=
  ((H.osc _ (by omega) hj).derivAxis 1).mono (by omega)

theorem tt (H : RecursiveGrowth a M U) (i : ℕ) (hm : i ≤ M+1) (hu : i ≤ U+1) :
    ProfileGrowth (3*(i:ℤ)-2) (fun cell => ttSum (a cell) i) := by
  apply ProfileGrowth.sum (Finset.Ico 1 i)
  intro r hr
  obtain ⟨hl,hu'⟩ := Finset.mem_Ico.mp hr
  exact ((H.slowVelocity r hl (by omega) (by omega)).dot
    (H.slowVelocity (i-r) (by omega) (by omega) (by omega))).mono (by omega)

theorem tx (H : RecursiveGrowth a M U) (i : ℕ) (hm : i ≤ M+1) (hu : i ≤ U) :
    ProfileGrowth (3*(i:ℤ)) (fun cell => txSum (a cell) i) := by
  apply ProfileGrowth.sum (Finset.Ico 1 i)
  intro r hr
  obtain ⟨hl,hu'⟩ := Finset.mem_Ico.mp hr
  exact ((H.slowVelocity r hl (by omega) (by omega)).dot
    (H.fastVelocity (i-r) (by omega))).mono (by omega)

theorem xx (H : RecursiveGrowth a M U) (i : ℕ) (hu : i ≤ U) :
    ProfileGrowth (3*(i:ℤ)+2) (fun cell => xxSum (a cell) i) := by
  apply ProfileGrowth.sum (Finset.Ico 1 i)
  intro r hr
  obtain ⟨hl,hu'⟩ := Finset.mem_Ico.mp hr
  exact ((H.fastVelocity r (by omega)).dot (H.fastVelocity (i-r) (by omega))).mono (by omega)

/-- Omitting the angularly constant part m_j inside the mean saves one full power of a. -/
theorem reducedTx (H : RecursiveGrowth a M U) (i : ℕ) (hu : i ≤ U) :
    ProfileGrowth (3*(i:ℤ)-1) (fun cell (p : Plane) => ∑ j ∈ Finset.Ico 1 i,
      dot (dt ((a cell).U j) p) (x (a cell) (i-j) p)) := by
  apply ProfileGrowth.sum
  intro r hr
  obtain ⟨hl,hu'⟩ := Finset.mem_Ico.mp hr
  exact (((H.osc r hl (by omega)).derivAxis 0).dot (H.fastVelocity (i-r) (by omega))).mono (by omega)

end RecursiveGrowth

private theorem mean_tx_source {a : Coefficients} (ha : RegularCoefficients a)
    (X : Plane → V 4) (hX : ContDiff ℝ ∞ X) (i : ℕ) (t : ℝ) :
    mean (fun u => dot (X (t,u)) (dt (a.U i) (t,u)) + txSum a i (t,u)) =
      mean (fun u => dot (X (t,u)) (dt (a.U i) (t,u)) +
        ∑ j ∈ Finset.Ico 1 i, dot (dt (a.U j) (t,u)) (x a (i-j) (t,u))) := by
  let U := fun j (u : ℝ) => dt (a.U j) (t,u)
  let Y := fun j (u : ℝ) => y a j (t,u)
  let fast := fun j (u : ℝ) => x a j (t,u)
  have hU (j : ℕ) : Continuous (U j) := ((ha.osc j).partial 0).smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hY (j : ℕ) : Continuous (Y j) := (continuous_const (y := a.m j t)).add (hU j)
  have hV (j : ℕ) : Continuous (fast j) := ((ha.osc _).partial 1).smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hdot {f w : ℝ → V 4} (hf : Continuous f) (hw : Continuous w) :
      Continuous (fun u => dot (f u) (w u)) :=
    continuous_finset_sum _ (fun k _ => ((continuous_apply k).comp hf).mul ((continuous_apply k).comp hw))
  have hXU := hdot (hX.continuous.comp ((continuous_const (y := t)).prodMk (continuous_id (X := ℝ)))) (hU i)
  have hy : Continuous (fun u => txSum a i (t,u)) :=
    continuous_finset_sum (Finset.Ico 1 i) (fun j _ => hdot (hY j) (hV (i-j)))
  have hr := continuous_finset_sum (Finset.Ico 1 i) (fun j _ => hdot (hU j) (hV (i-j)))
  exact (mean_add hXU hy).trans ((congrArg (_ + ·) (reduced_tx_mean ha i t)).trans (mean_add hXU hr).symm)

theorem nextSlow_growth {a : Cell → Coefficients} {M U : ℕ} (g : Geometry) (B : LeadingGrowth g)
    (ha : ∀ cell, RegularCoefficients (a cell)) (H : RecursiveGrowth a M U)
    (i : ℕ) (hi : 1 ≤ i) (hm : i ≤ M+1) (hu : i ≤ U) :
    ProfileGrowth (3*(i:ℤ)-1) (fun cell (p : Plane) => nextSlow (inCell g cell) (a cell) i p.1) := by
  let G := inCell g
  let X := fun cell (p : Plane) => fullX (G cell) p.1 p.2
  let Z := fun cell (p : Plane) => dot (X cell p) (dt ((a cell).U i) p)
  let R := fun cell (p : Plane) => ∑ j ∈ Finset.Ico 1 i, dot (dt ((a cell).U j) p) (x (a cell) (i-j) p)
  have hZ : ProfileGrowth (3*(i:ℤ)-1) Z := (B.full.dot ((H.osc i hi hu).derivAxis 0)).mono (by omega)
  have hR : ProfileGrowth (3*(i:ℤ)-1) R := H.reducedTx i hu
  have hA : ProfileGrowth (3*(i:ℤ)-1) (fun cell (p : Plane) => -(mean fun u => ttSum (a cell) i (p.1,u))/2) := by
    have hh := (((H.tt i hm (by omega)).mean).mono (show 3*(i:ℤ)-2 ≤ 3*(i:ℤ)-1 by omega)).const_smul (-(2:ℝ)⁻¹)
    convert hh using 1
    funext cell p
    change -(mean _)/2 = -(2:ℝ)⁻¹ * mean _
    ring
  have hB := ((hZ.add hR).mean).neg
  have hd := ProfileGrowth.dual (u := fun _ (p : Plane) => seedY g.seed g.c p.1) (v := fun _ _ => g.c • e₁)
    B.slowDual hA hB
  convert hd using 1
  funext cell p
  change dualCombination _ _ _ (-mean _) = dualCombination _ _ _ (-mean _)
  rw [mean_tx_source (ha cell) (X cell) (B.full.smooth cell) i p.1]
  rfl

end HyperbolicPlane.Profiles
