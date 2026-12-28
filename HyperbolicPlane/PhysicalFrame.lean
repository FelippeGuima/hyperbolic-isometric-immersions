import HyperbolicPlane.FrameDeterminant
import HyperbolicPlane.GaussFrameMargin
import HyperbolicPlane.ReferenceCurvature

/-! The actual fast and physical charts and the two simultaneous determinant margins. -/
noncomputable section
open Real
open scoped ContDiff Matrix
namespace HyperbolicPlane.Profiles

private abbrev coords := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)

def referenceChart (F : Surface) (cell : Cell) : Surface := physicalPullback (cosh (cellMidpoint cell))⁻¹ F

theorem fastMap_eq_reference (F : Surface) {N : ℕ} (hN : 1 ≤ N) (cell : Cell) :
    fastMap F N cell = physicalPullback (cosh (cellMidpoint cell)/frequency N cell) (referenceChart F cell) := by
  funext p
  change F (p.1,_) = F (p.1,_)
  congr 2
  simp [fastMap,referenceChart,physicalPullback,frequency,div_eq_mul_inv,(cosh_pos _).ne',mul_left_comm,mul_comm,mul_assoc]

private theorem physical_rows (F : Surface) {N : ℕ} (hN : 1 ≤ N) (cell : Cell) (p : Plane) :
    let ε := cosh (cellMidpoint cell)/frequency N cell
    let q := (p.1,ε*p.2)
    let H := referenceChart F cell
    let X := normalizedFrame F N cell p
    X 0 = coords (dt H q) ∧ X 1 = coords (dt (dt H) q) ∧ X 2 = coords (dx H q) := by
  let ε := cosh (cellMidpoint cell)/frequency N cell
  let H := referenceChart F cell
  let q := (p.1,ε*p.2)
  have hε : 0 < ε := div_pos (cosh_pos _) (frequency_pos hN cell)
  have hD : dt (timeTangent F N cell) p = coords (dt (dt (fastMap F N cell)) p) := by
    change fderiv ℝ (coords ∘ dt (fastMap F N cell)) p _ = _
    rw [coords.comp_fderiv]; rfl
  constructor
  · change coords (dt (fastMap F N cell) p) = _
    rw [fastMap_eq_reference F hN cell,dt_physicalPullback hε]; rfl
  constructor
  · change dt (timeTangent F N cell) p = _
    rw [hD,fastMap_eq_reference F hN cell,dt_physicalPullback hε,dt_physicalPullback hε]; rfl
  · change (frequency N cell/cosh (cellMidpoint cell)) • coords (dx (fastMap F N cell) p) = _
    rw [fastMap_eq_reference F hN cell,dx_physicalPullback hε]
    change _ • coords (ε • dx H q) = _
    rw [map_smul,smul_smul,show frequency N cell/cosh (cellMidpoint cell)*ε=1 by
      dsimp [ε]; field_simp [(cosh_pos _).ne',(frequency_pos hN cell).ne'],one_smul]

/-- The first three physical columns are bounded independently of the twist. The large
frequency threshold may depend on the twist, translation, frame and truncation. -/
theorem first_three_physical_bounds (s : Seed) (c : ℝ) :
    ∃ B > (0:ℝ), ∀ (g : Geometry), g.seed=s → g.c=c → Admissible g.seed g.speed g.c g.E →
      ∀ L ≥ 1, ∃ n ≥ 1, ∀ N ≥ n, ∀ cell (p : Plane), belongs cell p.1 →
        let F := (constructed g.seed g.speed g.c g.E).F L N
        let H := referenceChart F cell
        let q := (p.1,cosh (cellMidpoint cell)/frequency N cell*p.2)
        ‖dt H q‖ ≤ B ∧ ‖dx H q‖ ≤ B ∧ ‖dt (dt H) q‖ ≤ B := by
  have hseed (j : ℕ) : ∃ C > (0:ℝ), ∀ t, ‖iteratedDeriv j (seedY s c) t‖ ≤ C := by
    obtain ⟨C,hC,H⟩ := (seed_time_profile s c j).jets []
    exact ⟨C,hC,fun t => by simpa [orderedJet] using H (cellAt t) (t,0) (cellAt_spec t)⟩
  obtain ⟨B,hB,HB⟩ := hseed 0
  obtain ⟨D,hD,HD⟩ := hseed 1
  let K := ‖coords.symm.toContinuousLinearMap‖
  let R := 1+B+D+4
  refine ⟨(K+1)*R,by dsimp [K,R]; positivity,fun g hs hc hg L hL => ?_⟩
  obtain ⟨C,hC,H⟩ := normalizedFrame_error g hg L hL
  obtain ⟨m,hm⟩ := exists_nat_gt C
  refine ⟨max 1 m,le_max_left ..,fun N hN cell p ht => ?_⟩
  let F := (constructed g.seed g.speed g.c g.E).F L N
  let Hphys := referenceChart F cell
  let q := (p.1,cosh (cellMidpoint cell)/frequency N cell*p.2)
  let X := normalizedFrame F N cell p
  let Y := leadingRows g cell p
  have hN' := (le_max_left 1 m).trans hN
  have hn : (0:ℝ) < N := by exact_mod_cast (zero_lt_one.trans_le hN')
  have hmn : (m:ℝ) ≤ N := by exact_mod_cast (le_max_right 1 m).trans hN
  have htail : ‖X-Y‖ ≤ 1 := (H N hN' cell p ht).trans ((div_le_one hn).mpr (hm.le.trans hmn))
  have hrow (i : Fin 4) : ‖X i‖ ≤ 1+‖Y i‖ :=
    (norm_le_norm_sub_add (X i) (Y i)).trans (add_le_add_right ((norm_le_pi_norm (X-Y) i).trans htail) _)
  have h0 : ‖Y 0‖ ≤ B := by change ‖seedY g.seed g.c p.1‖ ≤ B; simpa [hs,hc] using HB p.1
  have h1 : ‖Y 1‖ ≤ D := by change ‖deriv (seedY g.seed g.c) p.1‖ ≤ D; simpa [hs,hc] using HD p.1
  have h2 : ‖Y 2‖ ≤ 4 := by
    let u := fullX (inCell g cell) p.1 p.2
    have hu := fullX_sq (g := inCell g cell) hg p.1 p.2
    have hv : ‖u‖ ≤ cosh p.1 := (pi_norm_le_iff_of_nonneg (cosh_pos _).le).mpr fun i => by
      have h := Finset.single_le_sum (f := fun j => u j*u j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
      change _ ≤ dot u u at h
      rw [Real.norm_eq_abs,← sq_le_sq₀ (abs_nonneg _) (cosh_pos _).le,sq_abs]
      simpa only [sq] using h.trans_eq hu
    change ‖(cosh (cellMidpoint cell))⁻¹ • u‖ ≤ 4
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (cosh_pos _)),← div_eq_inv_mul,div_le_iff₀ (cosh_pos _)]
    exact hv.trans (cell_cosh_comparable cell ht (belongs_cellMidpoint cell))
  have hrow' (i : Fin 4) (v : Ambient) (hv : X i = coords v) (hy : ‖Y i‖ ≤ R-1) : ‖v‖ ≤ (K+1)*R := by
    have he := coords.symm.toContinuousLinearMap.le_opNorm (coords v)
    change ‖coords.symm (coords v)‖ ≤ K*‖coords v‖ at he
    rw [coords.symm_apply_apply,← hv] at he
    exact he.trans (mul_le_mul (by linarith) (by linarith [hrow i]) (norm_nonneg _) (by dsimp [K]; positivity))
  obtain ⟨h₀,h₁,h₂⟩ := physical_rows F hN' cell p
  exact ⟨hrow' 0 _ h₀ (by dsimp [R]; linarith),hrow' 2 _ h₂ (by dsimp [R]; linarith),
    hrow' 1 _ h₁ (by dsimp [R]; linarith)⟩

/-- Both fast determinant margins in §5.1 hold for the same parameters and every L ≥ 4. -/
theorem constructed_fast_determinants (s : Seed) (frames : FrameChoice s) :
    WithParameters s frames FastDeterminantBounds := by
  obtain ⟨c,hc,hc',H⟩ := fast_frame_margin s frames
  obtain ⟨B,hB,HB⟩ := first_three_physical_bounds s c
  obtain ⟨K,hK,HK⟩ := Gauss.negative_det_of_frame B hB
  obtain ⟨speed,hg,Hframe⟩ := H K hK
  let g : Geometry := ⟨s,speed,c,frames.frameAt c,.center⟩
  let A := constructed s speed c (frames.frameAt c)
  refine ⟨speed,c,hg,?_⟩
  intro L hL
  have hL₁ : 1 ≤ L := by omega
  obtain ⟨n₁,hn₁,H₁⟩ := Hframe L hL₁
  obtain ⟨n₂,hn₂,H₂⟩ := HB g rfl rfl hg L hL₁
  have hb := (constructed_approximates _ _ _ _ hg L (by omega)).2
  have hs (N : ℕ) : ContDiff ℝ ∞ (A.F L N) := (constructed_expansion _ _ _ _ hg L N).smooth
  obtain ⟨n₃,hn₃,H₃⟩ := reference_curvature_uniform hb hL (fun N _ => hs N) zero_lt_one
  refine ⟨min K (2/B^2),lt_min hK (by positivity),max n₁ (max n₂ n₃),fun N hN cell p ht => ?_⟩
  have hN₁ : n₁ ≤ N := by omega
  have hN₂ : n₂ ≤ N := by omega
  have hN₃ : n₃ ≤ N := by omega
  have hN' := hn₁.trans hN₁
  let F := A.F L N
  let ε := cosh (cellMidpoint cell)/frequency N cell
  let q := (p.1,ε*p.2)
  let P := referenceChart F cell
  have hε : 0 < ε := div_pos (cosh_pos _) (frequency_pos hN' cell)
  have ha := H₁ N hN₁ cell p ht
  change K*ε^2 ≤ |(frameMatrix (fastMap F N cell) p).det| at ha
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left K (2/B^2)) (sq_nonneg ε)
  have hf : fastMap F N cell = physicalPullback ε P := fastMap_eq_reference F hN' cell
  have hscale : |(frameMatrix (fastMap F N cell) p).det| = ε^2 * |(frameMatrix P q).det| := by
    rw [hf,frameDet_physicalPullback hε,abs_mul,abs_of_nonneg (sq_nonneg ε)]
  rw [hscale,mul_comm K] at ha
  have hdet := le_of_mul_le_mul_left ha (sq_pos_of_pos hε)
  obtain ⟨hx,hy,hc₂⟩ := H₂ N hN₂ cell p ht
  obtain ⟨hd,hcurv⟩ := H₃ N hN₃ cell q ht
  have hratio : cosh p.1^2/cosh (cellMidpoint cell)^2 ≤ 16 := by
    rw [div_le_iff₀ (sq_pos_of_pos (cosh_pos _))]
    nlinarith only [pow_le_pow_left₀ (cosh_pos _).le (cell_cosh_comparable cell ht (belongs_cellMidpoint cell)) 2]
  have hr₀ : 0 ≤ cosh p.1^2/cosh (cellMidpoint cell)^2 := by positivity
  change |Gauss.curvatureNumerator (Gauss.induced P) q + cosh p.1^2/cosh (cellMidpoint cell)^2| ≤ 1 at hcurv
  have hcurv' : |Gauss.curvatureNumerator (Gauss.induced P) q| ≤ 17 := by
    rw [abs_le] at hcurv ⊢; constructor <;> linarith only [hcurv.1,hcurv.2,hratio,hr₀]
  have hP : ContDiff ℝ ∞ P := (hs N).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  have hd' : Gauss.det (Gauss.induced P) q ≠ 0 := (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/32) hd).ne'
  have hrel := HK P q hP hd' hx hy hc₂ hcurv' hdet
  have hdq : detQ (fastMap F N cell) p = ε^2*detQ P q := by rw [hf,detQ_physicalPullback hε]; rfl
  suffices hboth : min K (2/B^2)*ε^2 ≤ |(frameMatrix (fastMap F N cell) p).det| ∧
      min K (2/B^2)*ε^2 ≤ -detQ (fastMap F N cell) p by simpa [ε,frequency] using hboth
  refine ⟨h₁.trans (H₁ N hN₁ cell p ht),?_⟩
  rw [hdq,← mul_neg,mul_comm (min ..)]
  exact mul_le_mul_of_nonneg_left ((min_le_right ..).trans hrel.le) (sq_nonneg ε)

end HyperbolicPlane.Profiles
