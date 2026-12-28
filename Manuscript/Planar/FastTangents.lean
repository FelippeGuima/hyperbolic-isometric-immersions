import Manuscript.Planar.ProfileInduction
import HyperbolicPlane.FastTangents

/-! Fast-coordinate derivatives for the new family, with each physical
coefficient evaluated on the actual closed strip. -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles.Planar
open HyperbolicPlane.Profiles.Planar.CollarRecursion

private abbrev coords := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)

/-- Both actual tails in the fast-coordinate velocity polynomials: the time error
is O(k⁻¹a²), and the unnormalized fast error is O(k⁻¹a⁴), with every profile derivative. -/
theorem velocity_tails (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (L j h : ℕ) :
    let coeff := fun cell => coefficients (inCell g cell) L
    let T := tangentTail (Finset.Icc 1 L) (fun i cell => y (coeff cell) i)
    let X := tangentTail (Finset.Ico 1 L) (fun i cell => x (coeff cell) i)
    ∃ C > (0:ℝ), ∀ N ≥ 1, ∀ cell (p : Plane), belongs cell p.1 →
      ‖mixedD j h (T N cell) p‖ ≤ C*(frequency N cell)⁻¹*Real.cosh p.1^2 ∧
      ‖mixedD j h (X N cell) p‖ ≤ C*(frequency N cell)⁻¹*Real.cosh p.1^4 := by
  let coeff := fun cell => coefficients (inCell g cell) L
  have hc := coefficients_growth g hg (leadingGrowth g hg) L
  have hT (i : ℕ) (hi : i ∈ Finset.Icc 1 L) := hc.slowVelocity i (Finset.mem_Icc.mp hi).1
    (Finset.mem_Icc.mp hi).2 ((Finset.mem_Icc.mp hi).2.trans (Nat.le_succ L))
  obtain ⟨B,hB,ht⟩ := tangentTail_bound (Finset.Icc 1 L) (fun i hi => (Finset.mem_Icc.mp hi).1)
    (fun i cell => y (coeff cell) i) (-1) (fun i hi => by simpa only [sub_eq_add_neg] using hT i hi) j h
  obtain ⟨D,hD,hx⟩ := tangentTail_bound (Finset.Ico 1 L) (fun i hi => (Finset.mem_Ico.mp hi).1)
    (fun i cell => x (coeff cell) i) 1 (fun i hi => hc.fastVelocity i (by have := (Finset.mem_Ico.mp hi).2; omega)) j h
  refine ⟨max B D,hB.trans_le (le_max_left ..),fun N hN cell p hp => ?_⟩
  have hk := (frequency_pos hN cell).le
  have ha := (Real.cosh_pos p.1).le
  have t := ht N hN cell p hp
  have z := hx N hN cell p hp
  rw [show (3+ -1:ℤ) = (2:ℕ) by decide,zpow_natCast] at t
  rw [show (3+1:ℤ) = (4:ℕ) by decide,zpow_natCast] at z
  constructor
  · exact t.trans (by gcongr; apply le_max_left)
  · exact z.trans (by gcongr; apply le_max_right)

def modelTangent (g : Geometry) (cell : Cell) : Plane → V 4 :=
  (Real.cosh (cellMidpoint cell))⁻¹ • fun p : Plane => fullX (inCell g cell) p.1 p.2

private theorem toFastMap (F : Surface) (N : ℕ) (cell : Cell) :
    fastMap F N cell = physicalPullback (frequency N cell)⁻¹ F := by
  funext p
  simp [fastMap,physicalPullback,frequency,div_eq_inv_mul]

theorem fast_tangent_identity (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L N : ℕ) (hL : 1 ≤ L) (hN : 1 ≤ N) (cell : Cell) (p : Plane) (ht : belongs cell p.1) :
    let F := (constructed g.seed g.speed g.c g.E).F L N
    let coeff := fun c => coefficients (inCell g c) L
    let ac := Real.cosh (cellMidpoint cell)
    timeTangent F N cell p = seedY g.seed g.c p.1 +
      tangentTail (Finset.Icc 1 L) (fun i c => y (coeff c) i) N cell p ∧
    normalizedTangent F N cell p = modelTangent g cell p +
      ac⁻¹ • tangentTail (Finset.Ico 1 L) (fun i c => x (coeff c) i) N cell p := by
  let F := (constructed g.seed g.speed g.c g.E).F L N
  let k := frequency N cell
  let ac := Real.cosh (cellMidpoint cell)
  let q : Plane := (p.1,k⁻¹*p.2)
  have hk : 0 < k := frequency_pos hN cell
  have h := physical_velocities (inCell g cell) hg L N hL hN q ht
  have hu : k*q.2 = p.2 := by dsimp [q]; field_simp
  let a := coefficients (inCell g cell) L
  change dt F q = WithLp.toLp 2 (seedY g.seed g.c q.1 + ∑ i ∈ Finset.Icc 1 L, k⁻¹^i • y a i (q.1,k*q.2)) ∧
    dx F q = WithLp.toLp 2 (fullX (inCell g cell) q.1 (k*q.2) + ∑ i ∈ Finset.Ico 1 L, k⁻¹^i • x a i (q.1,k*q.2)) at h
  rw [hu] at h
  constructor
  · unfold timeTangent; rw [toFastMap,dt_physicalPullback (inv_pos.mpr hk)]
    exact congrArg coords h.1
  · unfold normalizedTangent
    rw [toFastMap,dx_physicalPullback (inv_pos.mpr hk)]
    change (k/ac) • coords (k⁻¹ • dx F q) = _
    rw [map_smul,smul_smul,show k/ac*k⁻¹=ac⁻¹ by field_simp, h.2]
    change ac⁻¹ • (fullX (inCell g cell) q.1 p.2 + ∑ i ∈ Finset.Ico 1 L, k⁻¹^i • x a i p) = _
    rw [smul_add]; rfl

theorem fast_tangent_jet_bound (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L : ℕ) (hL : 1 ≤ L) (j h : ℕ) :
    ∃ C > (0:ℝ), ∀ N ≥ 1, ∀ cell (p : Plane), belongs cell p.1 →
      let F := (constructed g.seed g.speed g.c g.E).F L N
      let k := frequency N cell
      let ac := Real.cosh (cellMidpoint cell)
      ‖mixedD j h (timeTangent F N cell - fun q => seedY g.seed g.c q.1) p‖ ≤ C*k⁻¹*Real.cosh p.1^2 ∧
      ‖mixedD j h (normalizedTangent F N cell - modelTangent g cell) p‖ ≤ C*k⁻¹*Real.cosh p.1^4/ac := by
  obtain ⟨C,hC,H⟩ := velocity_tails g hg L j h
  refine ⟨C,hC,fun N hN cell p ht => ?_⟩
  let F := (constructed g.seed g.speed g.c g.E).F L N
  let k := frequency N cell
  let ac := Real.cosh (cellMidpoint cell)
  let G := inCell g cell
  let coeff := fun c => coefficients (inCell g c) L
  let T := tangentTail (Finset.Icc 1 L) (fun i c => y (coeff c) i) N cell
  let X := tangentTail (Finset.Ico 1 L) (fun i c => x (coeff c) i) N cell
  have hgrowth := leadingGrowth g hg
  have hcoeff := coefficients_growth g hg hgrowth L
  have hT : ContDiff ℝ ∞ T := ContDiff.sum (fun i hi => contDiff_const.smul ((hcoeff.slowVelocity i (Finset.mem_Icc.mp hi).1
    (Finset.mem_Icc.mp hi).2 ((Finset.mem_Icc.mp hi).2.trans (Nat.le_succ L))).smooth cell))
  have hX : ContDiff ℝ ∞ X := ContDiff.sum (fun i hi => contDiff_const.smul ((hcoeff.fastVelocity i
    (by have := (Finset.mem_Ico.mp hi).2; omega)).smooth cell))
  have hF := (constructed_expansion _ _ _ _ hg L N).smooth
  have hf : ContDiff ℝ ∞ (fastMap F N cell) := by rw [toFastMap]; exact hF.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  have hd (i : Fin 2) : ContDiff ℝ ∞ (partialD i (fastMap F N cell)) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have ht' : ContDiff ℝ ∞ (timeTangent F N cell - fun q => seedY g.seed g.c q.1) :=
    (coords.contDiff.comp (hd 0)).sub ((seedY_smooth _ hg.2.1 hg.2.2.1).comp contDiff_fst)
  have hx' : ContDiff ℝ ∞ (normalizedTangent F N cell - modelTangent g cell) :=
    (contDiff_const.smul (coords.contDiff.comp (hd 1))).sub (contDiff_const.smul (hgrowth.full.smooth cell))
  have h₁ := mixedD_eq_on_cell ht' hT cell (fun q hq => by
    change timeTangent F N cell q-seedY g.seed g.c q.1 = _
    rw [(fast_tangent_identity g hg L N hL hN cell q hq).1]; abel) j h p ht
  have h₂ := mixedD_eq_on_cell hx' (contDiff_const.smul hX : ContDiff ℝ ∞ (ac⁻¹ • X)) cell (fun q hq => by
    change normalizedTangent F N cell q-modelTangent g cell q = _
    rw [(fast_tangent_identity g hg L N hL hN cell q hq).2]; abel) j h p ht
  have hscale : mixedD j h (ac⁻¹ • X) = ac⁻¹ • mixedD j h X := by
    have he (f : Plane → V 4) : physicalPullback 1 f = f := by funext z; simp [physicalPullback]
    simpa only [he,one_pow,mul_one] using mixedD_scaledPullback zero_lt_one ac⁻¹ X j h
  obtain ⟨htail,hxtail⟩ := H N hN cell p ht
  refine ⟨h₁ ▸ htail,?_⟩
  change ‖mixedD j h (normalizedTangent F N cell-modelTangent g cell) p‖ ≤ _/ac
  rw [h₂]
  change ‖mixedD j h (ac⁻¹ • X) p‖ ≤ _
  rw [hscale,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (Real.cosh_pos _)),div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hxtail (inv_nonneg.mpr (Real.cosh_pos _).le)


end HyperbolicPlane.Profiles.Planar
