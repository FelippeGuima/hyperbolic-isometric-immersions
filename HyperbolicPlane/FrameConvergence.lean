import HyperbolicPlane.LeadingDeterminant

/-! Uniform convergence of the actual normalized frame in the fast coordinates. -/
noncomputable section
open Real
open scoped ContDiff Matrix
namespace HyperbolicPlane.Profiles

abbrev FrameRows := Fin 4 → V 4

def leadingRows (g : Geometry) (cell : Cell) (p : Plane) : FrameRows :=
  fun i => leadingFrame g cell p.1 p.2 i

def normalizedFrame (F : Surface) (N : ℕ) (cell : Cell) (p : Plane) : FrameRows :=
  let T := timeTangent F N cell
  let U := normalizedTangent F N cell
  ![T p,dt T p,U p,dt U p]

theorem modelTangent_growth (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) :
    ProfileGrowth 0 (modelTangent g) := by
  have h := leadingGrowth_of_frame g hg (parallel_frame_growth g.seed hg.2.1 hg.2.2.2.1)
  exact midpoint_inverse_growth.smul h.full

private theorem timeSlice {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : Plane → X}
    (hf : ContDiff ℝ ∞ f) (p : Plane) : deriv (fun u => f (u,p.2)) p.1 = dt f p :=
  ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv

private theorem leadingFrame_rows (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (cell : Cell) (p : Plane) :
    let Y := fun q : Plane => seedY g.seed g.c q.1
    let U := modelTangent g cell
    leadingRows g cell p = ![Y p,dt Y p,U p,dt U p] := by
  have hY := (seedY_smooth g.seed g.c).comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Plane → ℝ))
  have hU := (modelTangent_growth g hg).smooth cell
  unfold leadingRows leadingFrame
  rw [timeSlice hU p]
  exact congrArg (fun x => ![seedY g.seed g.c p.1,x,modelTangent g cell p,
    dt (modelTangent g cell) p]) (timeSlice hY p)

private theorem tangent_smooth {F : Surface} (hf : ContDiff ℝ ∞ F) (N : ℕ) (cell : Cell) :
    ContDiff ℝ ∞ (timeTangent F N cell) ∧ ContDiff ℝ ∞ (normalizedTangent F N cell) := by
  have hs : ContDiff ℝ ∞ (fastMap F N cell) := hf.comp (contDiff_fst.prodMk (contDiff_snd.div_const _))
  have hd (i : Fin 2) : ContDiff ℝ ∞ (partialD i (fastMap F N cell)) := (hs.fderiv_right (by simp)).clm_apply contDiff_const
  let coords := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  exact ⟨coords.contDiff.comp (hd 0),contDiff_const.smul (coords.contDiff.comp (hd 1))⟩

theorem fast_tangent_uniform (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L : ℕ) (hL : 1 ≤ L) (j h : ℕ) : ∃ C > (0:ℝ), ∀ N ≥ 1, ∀ cell (p : Plane), belongs cell p.1 →
      let F := (constructed g.seed g.speed g.c g.E).F L N
      ‖mixedD j h (timeTangent F N cell - fun q => seedY g.seed g.c q.1) p‖ ≤ C/N ∧
      ‖mixedD j h (normalizedTangent F N cell - modelTangent g cell) p‖ ≤ C/N := by
  obtain ⟨C,hC,H⟩ := fast_tangent_jet_bound g hg L hL j h
  refine ⟨4*C,by positivity,fun N hN cell p ht => ?_⟩
  let a := cosh p.1
  let k := frequency N cell
  have hn : (0:ℝ) < N := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hk := frequency_pos hN cell
  have hpow (n : ℕ) (hn' : n ≤ 8) : k⁻¹*a^n ≤ 4/N := by
    have he := (pow_le_pow_right₀ (one_le_cosh p.1) hn').trans (cell_frequency_bounds cell p.1 ht).1
    rw [← div_eq_inv_mul,div_le_div_iff₀ hk hn]
    calc
      a^n*(N:ℝ) ≤ (4*multiplier cell)*N := mul_le_mul_of_nonneg_right he hn.le
      _ = 4*k := by dsimp [k,frequency]; ring
  have bound (d : ℕ) (hd : d ≤ 8) : C*k⁻¹*a^d ≤ 4*C/N := by
    calc
      _ = C*(k⁻¹*a^d) := mul_assoc ..
      _ ≤ C*(4/N) := mul_le_mul_of_nonneg_left (hpow d hd) hC.le
      _ = _ := by ring
  obtain ⟨hy,hu⟩ := H N hN cell p ht
  exact ⟨hy.trans (bound 2 (by decide)),hu.trans ((div_le_self (by positivity) (one_le_cosh _)).trans (bound 4 (by decide)))⟩

theorem normalizedFrame_error (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (L : ℕ) (hL : 1 ≤ L) :
    ∃ C > (0:ℝ), ∀ N ≥ 1, ∀ cell (p : Plane), belongs cell p.1 →
      let F := (constructed g.seed g.speed g.c g.E).F L N
      ‖normalizedFrame F N cell p - leadingRows g cell p‖ ≤ C/N := by
  obtain ⟨B,hB,HB⟩ := fast_tangent_uniform g hg L hL 0 0
  obtain ⟨D,hD,HD⟩ := fast_tangent_uniform g hg L hL 1 0
  refine ⟨B+D,by positivity,fun N hN cell p ht => ?_⟩
  let F := (constructed g.seed g.speed g.c g.E).F L N
  obtain ⟨hT,hU⟩ := tangent_smooth (constructed_expansion _ _ _ _ hg L N).smooth N cell
  have hY := (seedY_smooth g.seed g.c).comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Plane → ℝ))
  have hX := (modelTangent_growth g hg).smooth cell
  have sub {f v : Plane → V 4} (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v) :
      mixedD 1 0 (f-v) p = dt f p-dt v p := by
    change partialD 0 (f-v) p = _
    simp only [partialD,fderiv_sub (hf.differentiable (by simp) p) (hv.differentiable (by simp) p),ContinuousLinearMap.sub_apply]
  obtain ⟨hy,hu⟩ := HB N hN cell p ht
  obtain ⟨hy',hu'⟩ := HD N hN cell p ht
  change ContDiff ℝ ∞ (fun q : Plane => seedY g.seed g.c q.1) at hY
  rw [sub hT hY] at hy'
  rw [sub hU hX] at hu'
  have h₀ : B/N ≤ (B+D)/N := div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
  have h₁ : D/N ≤ (B+D)/N := div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
  rw [leadingFrame_rows g hg cell p]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · exact hy.trans h₀
  · exact hy'.trans h₁
  · exact hu.trans h₀
  · exact hu'.trans h₁

private theorem zero_order {f : Cell → Plane → V 4} (h : ProfileGrowth 0 f) :
    ∃ B > (0:ℝ), ∀ cell (p : Plane), belongs cell p.1 → ‖f cell p‖ ≤ B := by
  obtain ⟨B,hB,H⟩ := h.jets []
  exact ⟨B,hB,fun cell p hp => by simpa [orderedJet] using H cell p hp⟩

theorem leadingFrame_bound (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) :
    ∃ B > (0:ℝ), ∀ cell (p : Plane), belongs cell p.1 → ‖leadingRows g cell p‖ ≤ B := by
  have hY := seed_time_profile g.seed g.c 0
  simp only [iteratedDeriv_zero] at hY
  have hU := modelTangent_growth g hg
  obtain ⟨B,hB,HB⟩ := zero_order hY
  obtain ⟨C,hC,HC⟩ := zero_order (hY.derivAxis 0)
  obtain ⟨D,hD,HD⟩ := zero_order hU
  obtain ⟨K,hK,HK⟩ := zero_order (hU.derivAxis 0)
  refine ⟨B+C+D+K,by positivity,fun cell p ht => ?_⟩
  rw [leadingFrame_rows g hg cell p,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  fin_cases i
  · exact (HB cell p ht).trans (by linarith)
  · exact (HC cell p ht).trans (by linarith)
  · exact (HD cell p ht).trans (by linarith)
  · exact (HK cell p ht).trans (by linarith)

end HyperbolicPlane.Profiles
