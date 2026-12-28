import HyperbolicPlane.CellCover
import Manuscript.Planar.ReferenceSeams

/-! Global smoothness of the actual piecewise evaluated coefficients in (3.7). -/
noncomputable section
open Set
open scoped Topology ContDiff
namespace HyperbolicPlane.Profiles.Planar.CollarRecursion
theorem switching_cellOnSide (s : Seed) (neg : Bool) (n : ℕ) (t : ℝ) :
    switching s (cellOnSide neg (n+1)) t = s.χ (outwardCoordinate neg t - n - 1) := by
  cases neg <;> rfl

/-- The slow velocity coefficient and the position coefficient evaluated at the same frequency. -/
def termAt (g : Geometry) (d L N i : ℕ) (p : Plane) : V 4 × V 4 :=
  let k : ℝ := N * (d : ℝ)
  ((k⁻¹)^i • (coefficients g L).m i p.1, (k⁻¹)^i • (coefficients g L).U i (p.1,k*p.2))

theorem termAt_smooth {g : Geometry} (hg : Admissible g.seed g.speed g.c g.E) (d L N i : ℕ) :
    ContDiff ℝ ∞ (termAt g d L N i) := by
  have ha := coefficients_regular hg L
  exact (contDiff_const.smul ((ha.slow i).comp contDiff_fst)).prodMk
    (contDiff_const.smul ((ha.osc i).smooth.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))))

private theorem term_agrees {I : Set ℝ} {g G : Geometry} {L : ℕ}
    (h : CoefficientsAgree I (coefficients g L) (coefficients G L)) (d N i : ℕ)
    {t : ℝ} (ht : t ∈ I) (x : ℝ) : termAt g d L N i (t,x) = termAt G d L N i (t,x) := by
  simp only [termAt, h.slow i ht, h.osc i t ht]

private theorem term_doubles {I : Set ℝ} {g G : Geometry} {L : ℕ}
    (h : CoefficientScaling I (coefficients g L) (coefficients G L)) (d N i : ℕ)
    {t : ℝ} (ht : t ∈ I) (x : ℝ) : termAt g d L N i (t,x) = termAt G (2*d) L N i (t,x) := by
  have hz : ((↑N * (d:ℝ))⁻¹)^i * collarFactor i = ((N:ℝ) * (2 * (d:ℝ)))⁻¹^i := by
    unfold collarFactor
    rw [← mul_pow]
    congr 1
    simp only [mul_inv_rev]; ring
  simp only [termAt, h.slow i t ht, h.osc i t ht, Nat.cast_mul, Nat.cast_ofNat, smul_smul, hz]
  rw [show 2 * ((N:ℝ) * d * x) = ↑N * (2 * ↑d) * x by ring]

/-- All admissible choices of cell near either outward join have the same smooth representative.
The central cell occupies position 0 and meets its neighbor at the same frequency. -/
theorem common_term_at_join (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (neg : Bool) (m L N i : ℕ) {t x : ℝ}
    (hnear : |outwardCoordinate neg t - ((m:ℝ)+1)| < 1/4)
    (cell : Cell) (hc : belongs cell t) :
    termAt (inCell g cell) (multiplier cell) L N i (t,x) =
      termAt (inCell g .center) (2^m) L N i (t,x) := by
  let r := outwardCoordinate neg
  let a : ℝ := (m:ℝ)+1
  let I := r ⁻¹' Ioo (a-1/4) a
  let K := r ⁻¹' Ioo a (a+1/4)
  have hi : IsOpen I := isOpen_Ioo.preimage r.continuous
  have hk : IsOpen K := isOpen_Ioo.preimage r.continuous
  have hi' : closure I = r ⁻¹' Icc (a-1/4) a := by
    rw [← r.preimage_closure, closure_Ioo (by linarith)]
  have hk' : closure K = r ⁻¹' Icc a (a+1/4) := by
    rw [← r.preimage_closure, closure_Ioo (by linarith)]
  have hnear' : |r t - a| < 1/4 := hnear
  obtain ⟨hl,hr⟩ := abs_lt.mp hnear'
  have ha : 0 < a - 1/4 := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have ht : 0 < r t := by linarith
  obtain ⟨j,rfl,hj,hj'⟩ := cell_on_active_side ht hc
  change (j:ℝ) ≤ r t at hj
  change r t ≤ (j:ℝ)+1 at hj'
  have hjlo : m ≤ j := Nat.le_of_lt_succ (by exact_mod_cast (show (m:ℝ) < j+1 by dsimp [a] at hl; linarith))
  have hjhi : j ≤ m+1 := Nat.le_of_lt_succ (by exact_mod_cast (show (j:ℝ) < m+1+1 by dsimp [a] at hr; linarith))
  rcases (show j = m ∨ j = m+1 by omega) with rfl | rfl
  · cases j with
    | zero => rfl
    | succ n =>
      let G := inCell g (cellOnSide neg (n+1))
      have hone (s : ℝ) (hs : s ∈ I) : belongs G.cell s ∧ switching G.seed G.cell s = 1 := by
        change r s ∈ Ioo (a-1/4) a at hs
        obtain ⟨h1,h2⟩ := hs
        have hpos : 0 ≤ r s := by linarith
        change belongs (cellOnSide neg (n+1)) s ∧ switching g.seed (cellOnSide neg (n+1)) s = 1
        constructor
        · apply (belongs_on_side neg _ s hpos).2
          dsimp [a] at h1 h2; push_cast at *; constructor <;> linarith
        · rw [switching_cellOnSide]; apply g.seed.χ_right
          change 3/4 ≤ r s - n - 1 ∧ r s - n - 1 ≤ 1
          dsimp [a] at h1 h2; push_cast at *; constructor <;> linarith
      have hb := scaling_closure (coefficients_double_on_collar G hg I hi hone L)
        (coefficients_regular (g := G) hg L) (coefficients_regular (g := inCell G .center) hg L)
      have hmem : t ∈ closure I := by rw [hi']; exact ⟨by linarith, hj'⟩
      simpa only [cellOnSide_multiplier, pow_succ', G, inCell] using term_doubles hb (2^n) N i hmem x
  · let G := inCell g (cellOnSide neg (m+1))
    have hzero (s : ℝ) (hs : s ∈ K) : switching G.seed G.cell s = 0 := by
      change r s ∈ Ioo a (a+1/4) at hs
      change switching g.seed (cellOnSide neg (m+1)) s = 0
      rw [switching_cellOnSide]; apply g.seed.χ_left
      change 0 ≤ r s - m - 1 ∧ r s - m - 1 ≤ 1/4
      obtain ⟨h1,h2⟩ := hs
      dsimp [a] at h1 h2; constructor <;> linarith
    have hb := (coefficients_agree_on_switch G .center hk (fun s hs => hzero s hs) L).closure
      (coefficients_regular (g := G) hg L) (coefficients_regular (g := inCell G .center) hg L)
    have hmem : t ∈ closure K := by rw [hk']; exact ⟨by simpa [a] using hj, by linarith⟩
    simpa only [cellOnSide_multiplier] using term_agrees hb (2^m) N i hmem x

/-- For every time there is one smooth formula valid for every incident cell nearby. -/
theorem local_term (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L N i : ℕ) (t : ℝ) :
    ∃ Φ : Plane → V 4 × V 4, ContDiff ℝ ∞ Φ ∧
      ∀ᶠ u in 𝓝 t, ∀ cell, belongs cell u → ∀ x,
        termAt (inCell g cell) (multiplier cell) L N i (u,x) = Φ (u,x) := by
  by_cases hc : |t| < width
  · refine ⟨termAt (inCell g .center) 1 L N i, termAt_smooth (g := inCell g .center) hg .., ?_⟩
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hc] with u hu
    intro cell hcell x
    have he : cell = .center := by
      cases cell with
      | center => rfl
      | positive n =>
        have h1 := hcell.1
        have h2 := le_abs_self u
        change |u| < width at hu
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) width_pos.le]
      | negative n =>
        have h1 := hcell.1
        have h2 := neg_le_abs u
        change |u| < width at hu
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) width_pos.le]
    subst cell; rfl
  let neg := decide (t < 0)
  let r := outwardCoordinate neg
  have ht : 0 < r t := by
    by_cases h : t < 0
    · simpa [r,neg,h,outwardCoordinate] using div_pos (neg_pos.mpr h) width_pos
    · have hpos : 0 < t := by rw [abs_of_nonneg (le_of_not_gt h)] at hc; linarith [width_pos]
      simpa [r,neg,h,outwardCoordinate] using div_pos hpos width_pos
  let j := ⌊r t⌋₊
  have hl : (j:ℝ) ≤ r t := Nat.floor_le ht.le
  have hr : r t < (j:ℝ)+1 := Nat.lt_floor_add_one _
  rcases hl.eq_or_lt with he | hlt
  · cases hj : j with
    | zero => rw [hj, Nat.cast_zero] at he; linarith
    | succ m =>
      refine ⟨termAt (inCell g .center) (2^m) L N i, termAt_smooth (g := inCell g .center) hg .., ?_⟩
      have hn : |r t - ((m:ℝ)+1)| < 1/4 := by rw [← he, hj, Nat.cast_succ, sub_self, abs_zero]; norm_num
      have ho : IsOpen {u : ℝ | |r u - ((m:ℝ)+1)| < 1/4} :=
        isOpen_lt ((r.continuous.sub continuous_const).abs) continuous_const
      filter_upwards [ho.mem_nhds hn] with u hu
      exact fun cell hc x => common_term_at_join g hg neg m L N i hu cell hc
  · let C := cellOnSide neg j
    refine ⟨termAt (inCell g C) (multiplier C) L N i, termAt_smooth (g := inCell g C) hg .., ?_⟩
    filter_upwards [(isOpen_Ioo.preimage r.continuous).mem_nhds (show r t ∈ Ioo (j:ℝ) (j+1) from ⟨hlt,hr⟩)] with u hu
    intro cell hc x
    rw [unique_interior_cell (neg := neg) hu.1 hu.2 hc]

def gluedTerm (g : Geometry) (L N i : ℕ) (p : Plane) : V 4 × V 4 :=
  termAt (inCell g (cellAt p.1)) (multiplier (cellAt p.1)) L N i p

theorem gluedTerm_smooth (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (L N i : ℕ) :
    ContDiff ℝ ∞ (gluedTerm g L N i) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  obtain ⟨Φ,hΦ,h⟩ := local_term g hg L N i p.1
  apply hΦ.contDiffAt.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds h] with q hq
  exact hq _ (cellAt_spec q.1) q.2

theorem gluedTerm_on_cell (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L N i : ℕ) (cell : Cell) (p : Plane) (hc : belongs cell p.1) :
    gluedTerm g L N i p = termAt (inCell g cell) (multiplier cell) L N i p := by
  obtain ⟨Φ,_,h⟩ := local_term g hg L N i p.1
  exact (h.self_of_nhds _ (cellAt_spec p.1) p.2).trans (h.self_of_nhds cell hc p.2).symm

end HyperbolicPlane.Profiles.Planar.CollarRecursion
