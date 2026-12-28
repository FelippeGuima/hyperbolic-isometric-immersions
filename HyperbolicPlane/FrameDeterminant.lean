import HyperbolicPlane.FrameConvergence
import HyperbolicPlane.CurvatureJets

/-! Stability and exact ε² scaling of the actual fast frame determinant. -/
noncomputable section
open Real
open scoped ContDiff Matrix
namespace HyperbolicPlane.Profiles

theorem normalizedFrame_det_close (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (L : ℕ)
    (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε) : ∃ N₀ ≥ 1, ∀ N ≥ N₀, ∀ cell (p : Plane), belongs cell p.1 →
      let F := (constructed g.seed g.speed g.c g.E).F L N
      |Matrix.det (normalizedFrame F N cell p) - (leadingFrame g cell p.1 p.2).det| ≤ ε := by
  obtain ⟨B,hB,HB⟩ := leadingFrame_bound g hg
  obtain ⟨C,hC,HC⟩ := normalizedFrame_error g hg L hL
  have hf : Continuous (fun X : FrameRows => Matrix.det X) := continuous_id.matrix_det
  obtain ⟨δ,hδ,H⟩ := Gauss.uniform_observation_change _ hf hε (K := B)
  obtain ⟨m,hm⟩ := exists_nat_gt (C/δ)
  refine ⟨max 1 m,le_max_left ..,fun N hN cell p ht => ?_⟩
  apply H (leadingRows g cell p) _ (HB cell p ht)
  apply (HC N ((le_max_left ..).trans hN) cell p ht).trans
  have hn : (0:ℝ) < N := by exact_mod_cast (zero_lt_one.trans_le ((le_max_left ..).trans hN))
  have hm' : (m:ℝ) ≤ N := by exact_mod_cast (le_max_right 1 m).trans hN
  rw [div_le_iff₀ hn]
  exact ((div_lt_iff₀' hδ).mp hm).le.trans (mul_le_mul_of_nonneg_left hm' hδ.le)

theorem fastFrame_det_scale (F : Surface) {N : ℕ} (hN : 1 ≤ N) (cell : Cell) (p : Plane) :
    let ε := cosh (cellMidpoint cell)/frequency N cell
    |(frameMatrix (fastMap F N cell) p).det| = 2*ε^2*|Matrix.det (normalizedFrame F N cell p)| := by
  let G := fastMap F N cell
  let ac := cosh (cellMidpoint cell)
  let k := frequency N cell
  let ε := ac/k
  let d := k/ac
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  have hk : 0 < k := frequency_pos hN cell
  have ha : 0 < ac := cosh_pos _
  have he : ε*d=1 := by dsimp [ε,d]; field_simp
  have hd (f : Surface) : dt (L ∘ f) p = L (dt f p) := by
    change fderiv ℝ (L ∘ f) p (1,0) = L (fderiv ℝ f p (1,0))
    rw [L.comp_fderiv]; rfl
  have ht : dt (timeTangent F N cell) p = L (dt (dt G) p) := hd _
  have hx : dt (normalizedTangent F N cell) p = d • L (dt (dx G) p) := by
    change partialD 0 (d • (L ∘ dx G)) p = _
    unfold partialD
    rw [congrFun (fderiv_const_smul_of_field (𝕜 := ℝ) (f := L ∘ dx G) d) p]
    exact congrArg (d • ·) (hd (dx G))
  let A : Matrix (Fin 4) (Fin 4) ℝ := normalizedFrame F N cell p
  let σ := Equiv.swap (1:Fin 4) 2
  let S : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1,ε,1,2*ε]
  have hmat : (frameMatrix G p).transpose = S * A.submatrix σ id := by
    ext i j
    change _ = (Matrix.diagonal ![(1:ℝ),ε,1,2*ε] * A.submatrix σ id) i j
    rw [Matrix.diagonal_mul]
    fin_cases i
    · change dt G p j = 1 * dt G p j; ring
    · change dx G p j = ε*(d*dx G p j)
      rw [← mul_assoc,he,one_mul]
    · change dt (dt G) p j = 1*(dt (timeTangent F N cell) p) j
      rw [one_mul,ht]; rfl
    · change 2*dt (dx G) p j = (2*ε)*(dt (normalizedTangent F N cell) p) j
      rw [hx]
      change 2*dt (dx G) p j = (2*ε)*(d*dt (dx G) p j)
      linear_combination -2 * (dt (dx G) p j) * he
  have hdet := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => |M.det|) hmat
  have hp : 0 < ε := div_pos ha hk
  have hs : S.det = 2*ε^2 := by simp [S,Matrix.det_diagonal,Fin.prod_univ_succ]; ring
  simpa only [Matrix.det_transpose,Matrix.det_mul,abs_mul,hs,abs_of_nonneg (by positivity : 0 ≤ 2*ε^2),
    show |(A.submatrix σ id).det| = |A.det| from Matrix.abs_det_submatrix_equiv_equiv σ (Equiv.refl _) A] using hdet

/-- The first of the two determinant margins required by Proposition 5.1. -/
theorem fast_frame_margin (s : Seed) (frames : FrameChoice s) :
    ∃ c > (0:ℝ), c ≤ 1/8 ∧ ∀ M > (0:ℝ), ∃ speed : ℝ, Admissible s speed c (frames.frameAt c) ∧
      ∀ L ≥ 1, ∃ N₀ ≥ 1, ∀ N ≥ N₀, ∀ cell (p : Plane), belongs cell p.1 →
        let ε := cosh (cellMidpoint cell)/frequency N cell
        let F := (constructed s speed c (frames.frameAt c)).F L N
        M*ε^2 ≤ |(frameMatrix (fastMap F N cell) p).det| := by
  obtain ⟨c,hc,hc',H⟩ := leadingFrame_margin s frames
  refine ⟨c,hc,hc',fun M hM => ?_⟩
  obtain ⟨speed,hg,HM⟩ := H (M+1) (by linarith)
  refine ⟨speed,hg,fun L hL => ?_⟩
  let g : Geometry := ⟨s,speed,c,frames.frameAt c,.center⟩
  obtain ⟨m,hm,Hm⟩ := normalizedFrame_det_close g hg L hL zero_lt_one
  refine ⟨m,hm,fun N hN cell p ht => ?_⟩
  let F := (constructed s speed c (frames.frameAt c)).F L N
  let A := Matrix.det (normalizedFrame F N cell p)
  let B := (leadingFrame g cell p.1 p.2).det
  have hA : |A-B| ≤ 1 := Hm N hN cell p ht
  have hB : M+1 ≤ |B| := HM cell p.1 ht p.2
  have hAB := abs_sub_abs_le_abs_sub B A
  rw [abs_sub_comm B A] at hAB
  have hlow : M ≤ 2*|A| := by linarith [abs_nonneg A]
  change M*(cosh (cellMidpoint cell)/frequency N cell)^2 ≤ |(frameMatrix (fastMap F N cell) p).det|
  rw [fastFrame_det_scale F (hm.trans hN) cell p]
  change M*_ ≤ 2*_*|A|
  nlinarith only [mul_le_mul_of_nonneg_right hlow (sq_nonneg (cosh (cellMidpoint cell)/frequency N cell))]

end HyperbolicPlane.Profiles
