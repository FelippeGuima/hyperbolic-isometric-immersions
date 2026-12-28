import HyperbolicSpace.Definitions
import HyperbolicPlane.InverseBounds
import HyperbolicPlane.Seed

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Change from the fast angular coordinate θ to the physical coordinate x in §5.3. -/

noncomputable section
open scoped Matrix ContDiff
namespace HyperbolicPlane.Profiles

/-- Pull back a function of (t, θ) along θ = k x, with k constant. -/
def physicalPullback {E : Type*} (k : ℝ) (f : Plane → E) (p : Plane) : E :=
  f (p.1, k * p.2)

private def angleScale (k : ℝ) (hk : 0 < k) : Plane ≃L[ℝ] Plane :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 k hk.ne'))

private theorem angleScale_apply (k : ℝ) (hk : 0 < k) (t x : ℝ) :
    angleScale k hk (t,x) = (t,k*x) := by simp [angleScale, mul_comm]

private theorem fderiv_pullback {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℝ} (hk : 0 < k) (f : Plane → E) (p : Plane) :
    fderiv ℝ (physicalPullback k f) p =
      (fderiv ℝ f (p.1,k*p.2)).comp (angleScale k hk : Plane →L[ℝ] Plane) := by
  have he : physicalPullback k f = f ∘ angleScale k hk := by
    funext ⟨t,x⟩
    simp [physicalPullback, angleScale_apply]
  rw [he, (angleScale k hk).comp_right_fderiv, ← angleScale_apply k hk p.1 p.2]

theorem dt_physicalPullback {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℝ} (hk : 0 < k) (f : Plane → E) :
    dt (physicalPullback k f) = physicalPullback k (dt f) := by
  funext p
  simp [partialD, physicalPullback, fderiv_pullback hk, angleScale_apply]

theorem dx_physicalPullback {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℝ} (hk : 0 < k) (f : Plane → E) :
    dx (physicalPullback k f) = k • physicalPullback k (dx f) := by
  funext p
  simp only [partialD, fderiv_pullback hk, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, Pi.smul_apply, physicalPullback]
  norm_num
  have he : ((0,k) : Plane) = k • ((0,1) : Plane) := by ext <;> simp
  rw [angleScale_apply, mul_one, he, map_smul]

private theorem partial_const_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 2) (c : ℝ) (f : Plane → E) :
    partialD i (c • f) = c • partialD i f := by
  funext p
  simp [partialD, congrFun (fderiv_const_smul_of_field (𝕜 := ℝ) (f := f) c) p]

/-- The two columns containing one angular derivative pick up the frequency k. -/
theorem frameMatrix_physicalPullback {k : ℝ} (hk : 0 < k) (F : Surface) (p : Plane) :
    frameMatrix (physicalPullback k F) p =
      frameMatrix F (p.1,k*p.2) * Matrix.diagonal ![1,k,1,k] := by
  ext i j
  rw [Matrix.mul_diagonal]
  unfold frameMatrix
  simp only [dt_physicalPullback hk, dx_physicalPullback hk]
  rw [show dt (k • physicalPullback k (dx F)) =
      k • physicalPullback k (dt (dx F)) from
    (partial_const_smul 0 k _).trans (congrArg (k • ·) (dt_physicalPullback hk _))]
  fin_cases j <;> simp [physicalPullback, mul_comm, mul_left_comm]

/-- The physical frame determinant is k² times the fast frame determinant. -/
theorem frameDet_physicalPullback {k : ℝ} (hk : 0 < k) (F : Surface) (p : Plane) :
    (frameMatrix (physicalPullback k F) p).det =
      k^2 * (frameMatrix F (p.1,k*p.2)).det := by
  rw [frameMatrix_physicalPullback hk, Matrix.det_mul, Matrix.det_diagonal]
  simp [Fin.prod_univ_succ]
  ring

private theorem dt_scaledPullback {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℝ} (hk : 0 < k) (c : ℝ) (f : Plane → E) :
    dt (c • physicalPullback k f) = c • physicalPullback k (dt f) := by
  exact (partial_const_smul 0 c _).trans (congrArg (c • ·) (dt_physicalPullback hk f))

private theorem dx_scaledPullback {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℝ} (hk : 0 < k) (c : ℝ) (f : Plane → E) :
    dx (c • physicalPullback k f) = (c*k) • physicalPullback k (dx f) := by
  calc
    _ = c • dx (physicalPullback k f) := partial_const_smul 1 c _
    _ = _ := by rw [dx_physicalPullback hk, smul_smul]

/-- The first- and second-order coefficients of the normalized relation (5.15)
have respective weights (2,1,2,1). -/
theorem relation_physicalPullback {k : ℝ} (hk : 0 < k) (F : Surface) (i : Fin 4) :
    (fun p => relation (physicalPullback k F) p i) =
      ![k^2,k,k^2,k] i • physicalPullback k (fun p => relation F p i) := by
  have hinv : (Matrix.diagonal ![1,k,1,k])⁻¹ = Matrix.diagonal ![1,k⁻¹,1,k⁻¹] := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext l
    fin_cases l <;> simp [hk.ne']
  funext p
  have hrhs : (fun l => -dx (dx (physicalPullback k F)) p l) =
      k^2 • (fun l => -dx (dx F) (p.1,k*p.2) l) := by
    rw [dx_physicalPullback hk, dx_scaledPullback hk]
    ext l
    simp [physicalPullback, pow_two, PiLp.smul_apply]
  change (((frameMatrix (physicalPullback k F) p)⁻¹ *ᵥ _) i) = _
  rw [hrhs, frameMatrix_physicalPullback hk, Matrix.mul_inv_rev, hinv,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, Matrix.mulVec_diagonal]
  change ![1,k⁻¹,1,k⁻¹] i * (k ^ 2 * relation F (p.1,k*p.2) i) =
    ![k^2,k,k^2,k] i * relation F (p.1,k*p.2) i
  fin_cases i <;> simp <;> field_simp

/-- The determinant of the normalized relation transforms with weight two. -/
theorem detQ_physicalPullback {k : ℝ} (hk : 0 < k) (F : Surface) :
    detQ (physicalPullback k F) = k^2 • physicalPullback k (detQ F) := by
  funext p
  unfold detQ
  have hc (i : Fin 4) := congrFun (relation_physicalPullback hk F i) p
  rw [hc 2, hc 3]
  simp [physicalPullback]
  ring

/-- The numerator of the connection one-form has weights two and three. -/
theorem covectorNumerator_physicalPullback {k : ℝ} (hk : 0 < k) (F : Surface) (i : Fin 2) :
    (fun p => covectorNumerator (physicalPullback k F) p i) =
      ![k^2,k^3] i • physicalPullback k (fun p => covectorNumerator F p i) := by
  have hc (i : Fin 4) (p : Plane) := congrFun (relation_physicalPullback hk F i) p
  funext p
  fin_cases i <;>
    simp only [covectorNumerator, relation_physicalPullback hk, dt_scaledPullback hk,
      dx_scaledPullback hk] <;>
    simp [hc, physicalPullback] <;> ring

/-- The cleared curl in physical coordinates is the pullback of k⁵T. -/
theorem clearedCurl_physicalPullback {k : ℝ} (hk : 0 < k) (F : Surface) :
    clearedCurl (physicalPullback k F) = k^5 • physicalPullback k (clearedCurl F) := by
  funext p
  have hH (i : Fin 2) (p : Plane) := congrFun (covectorNumerator_physicalPullback hk F i) p
  simp only [clearedCurl, detQ_physicalPullback hk, covectorNumerator_physicalPullback hk,
    dt_scaledPullback hk, dx_scaledPullback hk]
  simp [physicalPullback, hH, clearedCurl]
  ring

/-- Each further physical angular derivative costs exactly one further factor of k. -/
theorem clearedCurl_angularJets_physicalPullback {k : ℝ} (hk : 0 < k) (F : Surface) (j : ℕ) :
    mixedD 0 j (clearedCurl (physicalPullback k F)) =
      k^(5+j) • physicalPullback k (mixedD 0 j (clearedCurl F)) := by
  rw [← DifferentialInverse.angularJet_eq_mixedD, ← DifferentialInverse.angularJet_eq_mixedD]
  induction j with
  | zero => exact clearedCurl_physicalPullback hk F
  | succ j ih =>
    change dx _ = _ • physicalPullback k (dx _)
    rw [ih, dx_scaledPullback hk]
    rw [show 5 + (j+1) = (5+j)+1 by omega, pow_succ]

/-- Under θ = kx the components of the connection one-form transform by (1,k). -/
theorem frameConnection_physicalPullback {k : ℝ} (hk : 0 < k) (F : Surface) (i : Fin 2) :
    DifferentialInverse.frameConnection (physicalPullback k F) i =
      ![1,k] i • physicalPullback k (DifferentialInverse.frameConnection F i) := by
  unfold DifferentialInverse.frameConnection
  rw [covectorNumerator_physicalPullback hk, detQ_physicalPullback hk]
  funext p
  fin_cases i <;> simp [physicalPullback, div_eq_mul_inv] <;> field_simp [hk.ne']

/-- The physical sum of squared angular jets dominates k¹⁰ times the fast sum. -/
theorem jetSum_physicalPullback_ge {k : ℝ} (hk : 1 ≤ k) (F : Surface) (J : ℕ) (p : Plane) :
    k^10 * DifferentialInverse.jetSum J (clearedCurl F) (p.1,k*p.2) ≤
      DifferentialInverse.jetSum J (clearedCurl (physicalPullback k F)) p := by
  have hk' : 0 < k := zero_lt_one.trans_le hk
  simp only [DifferentialInverse.jetSum, DifferentialInverse.angularJet_eq_mixedD,
    clearedCurl_angularJets_physicalPullback hk', Pi.smul_apply, smul_eq_mul,
    physicalPullback, Finset.mul_sum, mul_pow]
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← pow_mul]
  exact pow_le_pow_right₀ hk (by omega)

/-- For the concrete fast map defined using the cell frequency, pulling back recovers F
globally. This identity also applies at the frequency joins. -/
theorem physicalPullback_fastMap (F : Surface) {N : ℕ} (hN : 1 ≤ N) (cell : Cell) :
    physicalPullback (N * multiplier cell : ℕ) (fastMap F N cell) = F := by
  have hk : ((N * multiplier cell : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos hN (multiplier_pos cell)).ne'
  funext ⟨t,x⟩
  simp only [physicalPullback, fastMap, mul_div_cancel_left₀ _ hk]

/-- The fast-coordinate finite-type conclusion gives the stated physical lower bound
on every frequency interval, with the same order, constant and cutoffs. -/
theorem FiniteTypeConclusion.physical {F : Family} (hF : FiniteTypeConclusion F) :
    ∃ J : ℕ, ∃ η > (0 : ℝ), ∀ L ≥ 4, ∃ N₀ ≥ 1, ∀ N ≥ N₀, ∀ cell (p : Plane),
      belongs cell p.1 → η * ((N * multiplier cell : ℕ) : ℝ)^10 ≤
        DifferentialInverse.jetSum J (clearedCurl (F L N)) p := by
  obtain ⟨J,η,hη,h⟩ := hF
  refine ⟨J,η,hη,?_⟩
  intro L hL
  obtain ⟨N₀,hN₀,hfast⟩ := h L hL
  refine ⟨N₀,hN₀,?_⟩
  intro N hN cell p hp
  have hN' : 1 ≤ N := hN₀.trans hN
  let k : ℝ := (N * multiplier cell : ℕ)
  have hk : 1 ≤ k := by
    dsimp only [k]
    exact_mod_cast (show 1 ≤ N * multiplier cell from Nat.mul_pos hN' (multiplier_pos cell))
  have hbound : η ≤ DifferentialInverse.jetSum J (clearedCurl (fastMap (F L N) N cell))
      (p.1,k*p.2) := by
    simpa only [DifferentialInverse.jetSum, DifferentialInverse.angularJet_eq_mixedD] using
      hfast N hN cell (p.1,k*p.2) hp
  have hscale := jetSum_physicalPullback_ge hk (fastMap (F L N) N cell) J p
  rw [show physicalPullback k (fastMap (F L N) N cell) = F L N from
    physicalPullback_fastMap (F L N) hN' cell] at hscale
  calc
    η * k^10 = k^10 * η := mul_comm _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left hbound (pow_nonneg (zero_le_one.trans hk) _)).trans hscale

/-- The two fast determinant estimates from §5.1 give lower bounds of order a_c²
in physical coordinates. The sign of the relation determinant is preserved. -/
theorem determinants_physicalPullback_ge {k : ℝ} (hk : 0 < k) (F : Surface) (p : Plane)
    (a c₁ c₂ : ℝ)
    (hframe : c₁ * (a/k)^2 ≤ |(frameMatrix F (p.1,k*p.2)).det|)
    (hQ : c₂ * (a/k)^2 ≤ -detQ F (p.1,k*p.2)) :
    c₁ * a^2 ≤ |(frameMatrix (physicalPullback k F) p).det| ∧
      c₂ * a^2 ≤ -detQ (physicalPullback k F) p := by
  have he (c : ℝ) : c * a^2 = k^2 * (c * (a/k)^2) := by field_simp
  rw [frameDet_physicalPullback hk, abs_mul, abs_of_nonneg (sq_nonneg k),
    detQ_physicalPullback hk]
  change _ ∧ _ ≤ -(k^2 * detQ F (p.1,k*p.2))
  rw [← mul_neg, he c₁, he c₂]
  exact ⟨mul_le_mul_of_nonneg_left hframe (sq_nonneg k), mul_le_mul_of_nonneg_left hQ (sq_nonneg k)⟩

theorem belongs_cellMidpoint (cell : Cell) : belongs cell (cellMidpoint cell) := by
  cases cell with
  | center => simpa [belongs, cellMidpoint] using width_pos.le
  | positive n =>
    change _ ≤ ((n : ℝ) + 3/2) * width ∧ ((n : ℝ) + 3/2) * width ≤ _
    constructor <;> nlinarith [width_pos]
  | negative n =>
    simp only [cellMidpoint, belongs, neg_neg]
    constructor <;> nlinarith [width_pos]

/-- The two determinant estimates at the end of §5.1, with a common constant
below the two lower-bound constants. -/
def FastDeterminantBounds (F : Family) : Prop :=
  ∀ L ≥ 4, ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ cell (q : Plane), belongs cell q.1 →
    let k : ℝ := (N * multiplier cell : ℕ)
    let ε := Real.cosh (cellMidpoint cell) / k
    let G := fastMap (F L N) N cell
    c * ε^2 ≤ |(frameMatrix G q).det| ∧ c * ε^2 ≤ -detQ G q

/-- Combining §5.1 and the finite-type estimate of §5.2 supplies the three physical
margins used by the rational inverse compiler, with geometric loss exponent D = 0. -/
theorem physicalMargins_of_fastBounds {F : Family}
    (hdet : FastDeterminantBounds F) (htype : FiniteTypeConclusion F) :
    ∃ J, JetAlgebra.PhysicalMargins F J := by
  obtain ⟨J,η,hη,hjet⟩ := htype.physical
  refine ⟨J,0,le_rfl,?_⟩
  intro L hL
  obtain ⟨c,hc,N₁,hgeom⟩ := hdet L hL
  obtain ⟨N₂,hN₂,hsum⟩ := hjet L hL
  refine ⟨min c η,lt_min hc hη,max N₁ N₂,?_⟩
  intro N hN p
  obtain ⟨cell,hp⟩ := exists_cell p.1
  let k : ℝ := (N * multiplier cell : ℕ)
  let a := Real.cosh (cellMidpoint cell)
  have hN' : 1 ≤ N := hN₂.trans ((le_max_right ..).trans hN)
  have hk : 1 ≤ k := by
    dsimp only [k]
    exact_mod_cast (show 1 ≤ N * multiplier cell from Nat.mul_pos hN' (multiplier_pos cell))
  obtain ⟨h₁,h₂⟩ := hgeom N ((le_max_left ..).trans hN) cell (p.1,k*p.2) hp
  obtain ⟨hA,hQ⟩ := determinants_physicalPullback_ge (zero_lt_one.trans_le hk)
    (fastMap (F L N) N cell) p a c c h₁ h₂
  have he : physicalPullback k (fastMap (F L N) N cell) = F L N :=
    physicalPullback_fastMap _ hN' cell
  rw [he] at hA hQ
  have ha : 1 ≤ a^2 := one_le_pow₀ (Real.one_le_cosh _)
  have hca : min c η ≤ c * a^2 := (min_le_left ..).trans (le_mul_of_one_le_right hc.le ha)
  have hηk : min c η ≤ η * k^10 :=
    (min_le_right ..).trans (le_mul_of_one_le_right hη.le (one_le_pow₀ hk))
  simp only [neg_zero, Real.rpow_zero, mul_one]
  exact ⟨hca.trans hA,(hca.trans hQ).trans (neg_le_abs _),
    (hηk.trans (hsum N ((le_max_right ..).trans hN) cell p hp)).trans (le_abs_self _)⟩

/-- The common fast determinant estimates and finite-type conclusion for the same
smooth family suffice for the uniform rational metric inverse in Proposition 5.1. -/
theorem uniformInverse_of_fastBounds {F : Family}
    (hs : ∀ L ≥ 4, ∀ N ≥ 1, ContDiff ℝ ∞ (F L N))
    (hdet : FastDeterminantBounds F) (htype : FiniteTypeConclusion F) :
    HasUniformInverse F := by
  obtain ⟨J,hm⟩ := physicalMargins_of_fastBounds hdet htype
  exact JetAlgebra.uniformInverse_of_physicalMargins F J hs hm

end HyperbolicPlane.Profiles
