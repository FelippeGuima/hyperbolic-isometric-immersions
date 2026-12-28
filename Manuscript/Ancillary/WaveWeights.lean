import HyperbolicSpace.Definitions
import Manuscript.Ancillary.WaveError

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! §4.  The projection kills the entire first wave. Each higher term
has derivative bounded by a constant times 1/(N a⁴), with an additional
factor of 1/k for the time derivative. -/
noncomputable section

namespace IndependentApproximation

variable {c Ω : ℝ} {χ lam : ℝ → ℝ} {L N i : ℕ} {P : Expansion} {b : Strip} {t : ℝ}

theorem firstWave_project (hL : 2 ≤ L) (ha : ansatz c Ω χ lam L N P)
    (ht : onStrip b t) (x : ℝ) :
    IndependentGraph.project (firstWave c N P b (t,x)) =
      IndependentGraph.project (seedMap c (t,x)) := by
  have h := project_first_profile hL ha ht (k N b*x)
  have h₀ : P.U b 1 (t,k N b*x) 0 = 0 := congrArg Prod.fst h
  have h₁ : P.U b 1 (t,k N b*x) 1 = 0 := congrArg Prod.snd h
  simp [firstWave, IndependentGraph.project, h₀, h₁]

private theorem higher_weight {C : ℝ} (hC : 0 < C) (hi : 2 ≤ i) (hN : 1 ≤ N)
    (ht : onStrip b t) :
    z N b ^ (i-1) * (C * a t ^ (3*i-2)) ≤ C * 4 ^ (i-1) / (N * a t ^ 4) := by
  have hp := a_pos t
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn' := zero_lt_one.trans_le hn
  have hz : 0 < z N b := inv_pos.mpr (positive_k hN b)
  have he : z N b * (4 * d b) = 4 / N := by
    have hd : 0 < d b := by cases b <;> simp [d]
    unfold z k
    field_simp
  rw [← div_div, le_div_iff₀ (by positivity : 0 < a t ^ 4)]
  calc
    _ = C * (z N b ^ (i-1) * a t ^ (3*i-2+4)) := by rw [pow_add]; ring
    _ ≤ C * (z N b ^ (i-1) * (4 * d b) ^ (i-1)) := by
      gcongr
      calc
        _ ≤ a t ^ (8*(i-1)) := pow_le_pow_right₀ (a_ge_one t) (by omega)
        _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (strip_frequency ht) _
    _ = C * 4 ^ (i-1) / (N : ℝ) ^ (i-1) := by rw [← mul_pow, he, div_pow, mul_div_assoc]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      simpa using pow_le_pow_right₀ hn (show 1 ≤ i-1 by omega)

theorem higherWave_bound {P : ℕ → Expansion}
    (ha : ∀ N : ℕ, 1 ≤ N → ansatz c Ω χ lam L N (P N)) (hp : profileBounds L P) :
    ∃ C > (0:ℝ), ∀ N : ℕ, 1 ≤ N → ∀ b t, onStrip b t → ∀ i ∈ Finset.Icc 2 L, ∀ x,
      let B := C / (N * a t ^ 4)
      boundedBy (partialCoord 1 (higherWave N (P N) b i) (t,x)) B ∧
      boundedBy (partialCoord 0 (higherWave N (P N) b i) (t,x)) (z N b * B) := by
  obtain ⟨C,hC,hp⟩ := hp 1
  refine ⟨C * 4 ^ L,by positivity,?_⟩
  intro N hN b t ht i hi x
  obtain ⟨hi₂,hiL⟩ := Finset.mem_Icc.mp hi
  have hm : i ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨by omega,hiL⟩
  have hU := ((ha N hN).2.2.2 b t ht).2.2.1 i hm
  let θ := k N b*x
  have hd := ((hU.2.2.1 θ).differentiableAt (by simp))
  have hθ : HasDerivAt (fun y => (P N).U b i (t,y))
      (profileAngle (P N) b i t θ) θ :=
    (hd.comp θ ((differentiableAt_const t).prodMk differentiableAt_id)).hasDerivAt
  have ht' : HasDerivAt (fun y => (P N).U b i (y,θ))
      (profileTime (P N) b i t θ) t :=
    (hd.comp t (differentiableAt_id.prodMk (differentiableAt_const θ))).hasDerivAt
  have hk := positive_k hN b
  have hz : 0 < z N b := inv_pos.mpr hk
  have hz' : z N b ^ i = z N b * z N b ^ (i-1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ i)]
  have hx := (hθ.scomp x ((hasDerivAt_id' x).const_mul (k N b))).fun_const_smul (z N b ^ i)
  rw [mul_one, smul_smul, show z N b ^ i * k N b = z N b ^ (i-1) by
    rw [hz', mul_right_comm, show z N b * k N b = 1 from inv_mul_cancel₀ hk.ne', one_mul]] at hx
  have dx : partialCoord 1 (higherWave N (P N) b i) (t,x) =
      z N b ^ (i-1) • profileAngle (P N) b i t θ := hx.deriv
  have dt : partialCoord 0 (higherWave N (P N) b i) (t,x) =
      z N b ^ i • profileTime (P N) b i t θ := (ht'.fun_const_smul _).deriv
  let B := C * 4 ^ L / (N * a t ^ 4)
  have hw : z N b ^ (i-1) * (C * a t ^ (3*i-2)) ≤ B := by
    refine (higher_weight hC hi₂ hN ht).trans ?_
    have h := a_pos t
    unfold B
    gcongr
    · norm_num
    · omega
  have hb (w : Space) (hw' : boundedBy w (C * a t ^ (3*i-2))) :
      boundedBy (z N b ^ (i-1) • w) B := by
    intro l
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (pow_pos hz (i-1))]
    exact (mul_le_mul_of_nonneg_left (hw' l) (by positivity)).trans hw
  have hprof := (hp N hN b t ht i hm).1
  rw [dx,dt,hz',← smul_smul]
  constructor
  · exact hb _ (by simpa [mixed,profileAngle] using hprof 0 1 le_rfl θ)
  · have hbt := hb (profileTime (P N) b i t θ)
      (by simpa [mixed,profileTime] using hprof 1 0 le_rfl θ)
    intro l
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hz]
    exact mul_le_mul_of_nonneg_left (hbt l) hz.le

end IndependentApproximation
