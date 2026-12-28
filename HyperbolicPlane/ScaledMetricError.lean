import HyperbolicPlane.Approximation
import HyperbolicPlane.PhysicalScaling

/-! Metric errors in the frozen coordinate y=a_c x, including physical and profile derivatives (5.5). -/
noncomputable section
namespace HyperbolicPlane.Profiles

/-- The dyadic comparison at a point and at its cell midpoint bounds both ratios a/a_c. -/
theorem cell_cosh_comparable (cell : Cell) {t u : ℝ} (ht : belongs cell t) (hu : belongs cell u) :
    Real.cosh t ≤ 4*Real.cosh u := by
  have h₁ := (cell_frequency_bounds cell t ht).1
  have h₂ := (cell_frequency_bounds cell u hu).2
  apply (pow_le_pow_iff_left₀ (Real.cosh_pos _).le (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
  rw [mul_pow]
  linarith only [h₁,h₂,pow_nonneg (Real.cosh_pos u).le 8]

/-- Tensor entries in the rescaled coordinates, with the second input of the functions
already written as the angle θ. The factors are 1, 1/a_c, 1/a_c² for tt, ty, yy. -/
def scaledMetricError (s : Seed) (c : ℝ) (F : Surface) (N : ℕ) (cell : Cell) (i : Fin 3) : Plane → ℝ :=
  let ac := Real.cosh (cellMidpoint cell)
  let k : ℝ := N*(multiplier cell : ℝ)
  (ac⁻¹^i.val) • physicalPullback k⁻¹ (fun u => metricEntries F u i - target s c u i)

theorem metricEntries_pullback {b : ℝ} (hb : 0 < b) (F : Surface) (p : Plane) (i : Fin 3) :
    metricEntries (physicalPullback b F) p i = b^i.val * metricEntries F (p.1,b*p.2) i := by
  unfold metricEntries
  change ![inner ℝ (dt (physicalPullback b F) p) (dt (physicalPullback b F) p),
    inner ℝ (dt (physicalPullback b F) p) (dx (physicalPullback b F) p),
    inner ℝ (dx (physicalPullback b F) p) (dx (physicalPullback b F) p)] i = _
  rw [dt_physicalPullback hb,dx_physicalPullback hb]
  fin_cases i <;> simp [physicalPullback,dt,dx,real_inner_smul_left,real_inner_smul_right] <;> ring

theorem scaledMetricError_eq (s : Seed) (c : ℝ) (F : Surface) {N : ℕ} (hN : 1 ≤ N) (cell : Cell)
    (i : Fin 3) (p : Plane) :
    let ac := Real.cosh (cellMidpoint cell)
    let k : ℝ := N*(multiplier cell : ℝ)
    scaledMetricError s c F N cell i p = metricEntries (physicalPullback ac⁻¹ F) (p.1,ac/k*p.2) i -
      ac⁻¹^i.val * target s c (p.1,k⁻¹*p.2) i := by
  let ac := Real.cosh (cellMidpoint cell)
  let k : ℝ := N*(multiplier cell : ℝ)
  have ha : 0 < ac := Real.cosh_pos _
  have hk : 0 < k := mul_pos (by exact_mod_cast (zero_lt_one.trans_le hN)) (by exact_mod_cast multiplier_pos cell)
  change ac⁻¹^i.val * (metricEntries F _ i - _) = _-_
  rw [metricEntries_pullback (inv_pos.mpr ha)]
  have he : ac⁻¹*(ac/k*p.2) = k⁻¹*p.2 := by field_simp
  change _ = ac⁻¹^i.val * metricEntries F (p.1,ac⁻¹*(ac/k*p.2)) i - _
  rw [he,mul_sub]

private theorem profile_frequency_factor (N : ℕ) (hN : 1 ≤ N) (cell : Cell) {t : ℝ}
    (ht : belongs cell t) (L r : ℕ) :
    let k : ℝ := N*(multiplier cell : ℝ)
    k⁻¹^r*((N:ℝ)^((r:ℤ)-L)*Real.cosh t^(8*(r:ℤ)+2-5*L)) ≤
      4^r*((N:ℝ)^(-(L:ℤ))*Real.cosh t^(2-5*(L:ℤ))) := by
  let a := Real.cosh t
  let k : ℝ := N*(multiplier cell : ℝ)
  let d : ℝ := multiplier cell
  have hn : (0:ℝ) < N := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hd : 0 < d := by dsimp [d]; exact_mod_cast multiplier_pos cell
  have hk : 0 < k := mul_pos hn hd
  have ha : 0 < a := Real.cosh_pos _
  have hlow : k⁻¹*((N:ℝ)*a^8) ≤ 4 := by
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ hk).mpr
    have h := mul_le_mul_of_nonneg_left (cell_frequency_bounds cell t ht).1 hn.le
    dsimp [k,a]; linarith only [h]
  have hn' : (N:ℝ)^((r:ℤ)-L) = (N:ℝ)^r * (N:ℝ)^(-(L:ℤ)) := by rw [sub_eq_add_neg,zpow_add₀ hn.ne',zpow_natCast]
  have ha' : a^(8*(r:ℤ)+2-5*L) = (a^8)^r*a^(2-5*(L:ℤ)) := by
    rw [show 8*(r:ℤ)+2-5*L = (8*r:ℕ)+(2-5*(L:ℤ)) by push_cast; ring,zpow_add₀ ha.ne',zpow_natCast,pow_mul]
  change k⁻¹^r*((N:ℝ)^((r:ℤ)-L)*a^(8*(r:ℤ)+2-5*L)) ≤ _
  rw [hn',ha']
  calc
    _ = (k⁻¹*((N:ℝ)*a^8))^r*((N:ℝ)^(-(L:ℤ))*a^(2-5*(L:ℤ))) := by simp only [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlow r) (by positivity)

/-- After rescaling all angular derivatives of the actual metric error satisfy the
same bound. The constant can depend on the two derivative orders and on L. -/
theorem scaledMetricError_profile {s : Seed} {c : ℝ} {A : Approximation} {L : ℕ} (h : Bounds s c A L)
    (j r : ℕ) : ∃ C > (0:ℝ), ∀ (N : ℕ), N ≥ 1 → ∀ cell (p : Plane) i, belongs cell p.1 →
      |mixedD j r (scaledMetricError s c (A.F L N) N cell i) p| ≤
        C*(N:ℝ)^(-(L:ℤ))*Real.cosh p.1^(2-5*(L:ℤ)) := by
  obtain ⟨K,hK,H⟩ := h.defect j r
  refine ⟨K*4^r,by positivity,fun N hN cell p i ht => ?_⟩
  let ac := Real.cosh (cellMidpoint cell)
  let k : ℝ := N*(multiplier cell : ℝ)
  let f := fun u => metricEntries (A.F L N) u i - target s c u i
  have hn : (0:ℝ) < N := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hk : 0 < k := mul_pos hn (by exact_mod_cast multiplier_pos cell)
  have hac : 1 ≤ ac := Real.one_le_cosh _
  have hs : ac⁻¹^i.val ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hac)
  have he := H N hN (p.1,k⁻¹*p.2) i
  change |mixedD j r (ac⁻¹^i.val • physicalPullback k⁻¹ f) p| ≤ _
  rw [mixedD_scaledPullback (inv_pos.mpr hk),Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ac⁻¹^i.val*(k⁻¹)^r)]
  calc
    _ ≤ k⁻¹^r*|mixedD j r f (p.1,k⁻¹*p.2)| := mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ k⁻¹^r)) (abs_nonneg _)
    _ ≤ k⁻¹^r*(K*(N:ℝ)^((r:ℤ)-L)*Real.cosh p.1^(8*(r:ℤ)+2-5*L)) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = K*(k⁻¹^r*((N:ℝ)^((r:ℤ)-L)*Real.cosh p.1^(8*(r:ℤ)+2-5*L))) := by ring
    _ ≤ _ := by simpa only [← mul_assoc] using mul_le_mul_of_nonneg_left (profile_frequency_factor N hN cell ht L r) hK.le

/-- Each physical y derivative costs k/a_c. For up to two such derivatives, any
additional fixed profile differentiation preserves the error rate in (5.5). -/
theorem scaledMetricError_physicalJets {s : Seed} {c : ℝ} {A : Approximation} {L : ℕ}
    (hb : Bounds s c A L) (j r h : ℕ) (hh : h ≤ 2) :
    ∃ C > (0:ℝ), ∀ (N : ℕ), N ≥ 1 → ∀ cell (p : Plane) i, belongs cell p.1 →
      let k : ℝ := N*(multiplier cell : ℝ)
      let ac := Real.cosh (cellMidpoint cell)
      (k/ac)^h*|mixedD j (r+h) (scaledMetricError s c (A.F L N) N cell i) p| ≤
        C*(N:ℝ)^(2-(L:ℤ))*Real.cosh p.1^(16-5*(L:ℤ)) := by
  obtain ⟨K,hK,H⟩ := scaledMetricError_profile hb j (r+h)
  refine ⟨1024^2*K,by positivity,fun N hN cell p i ht => ?_⟩
  let ac := Real.cosh (cellMidpoint cell)
  let a := Real.cosh p.1
  let k : ℝ := N*(multiplier cell : ℝ)
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hnp : (0:ℝ) < N := zero_lt_one.trans_le hn
  have hac : 0 < ac := Real.cosh_pos _
  have ha : 1 ≤ a := Real.one_le_cosh _
  have hap : 0 < a := Real.cosh_pos _
  have hf : k ≤ 256*N*a^8 := by
    have he := mul_le_mul_of_nonneg_left (cell_frequency_bounds cell p.1 ht).2 hnp.le
    dsimp [k,a]; linarith only [he]
  have hratio : a ≤ 4*ac := cell_cosh_comparable cell ht (belongs_cellMidpoint cell)
  have hk : k/ac ≤ 1024*N*a^7 := (div_le_iff₀ hac).mpr (hf.trans (by
    nlinarith only [mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ 256*(N:ℝ)*a^7)]))
  have h₁ : (1:ℝ) ≤ 1024*N*a^7 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hn) (one_le_pow₀ ha)
  have hh' := (pow_le_pow_left₀ (by dsimp [k,ac]; positivity) hk h).trans (pow_le_pow_right₀ h₁ hh)
  have he := mul_le_mul hh' (H N hN cell p i ht) (abs_nonneg _) (by positivity)
  change _ ≤ 1024^2*K*(N:ℝ)^(2-(L:ℤ))*a^(16-5*(L:ℤ))
  apply he.trans_eq
  change (1024*N*a^7)^2*(K*(N:ℝ)^(-(L:ℤ))*a^(2-5*(L:ℤ))) = _
  have hpn : (N:ℝ)^(2-(L:ℤ)) = (N:ℝ)^2*(N:ℝ)^(-(L:ℤ)) := by
    rw [sub_eq_add_neg,zpow_add₀ hnp.ne']; exact congrArg (fun x : ℝ => x*(N:ℝ)^(-(L:ℤ))) (zpow_natCast (N:ℝ) 2)
  have hpa : a^(16-5*(L:ℤ)) = a^14*a^(2-5*(L:ℤ)) := by
    rw [show 16-5*(L:ℤ) = 14+(2-5*(L:ℤ)) by ring,zpow_add₀ hap.ne']; exact congrArg (fun x : ℝ => x*a^(2-5*(L:ℤ))) (zpow_natCast a 14)
  rw [hpn,hpa]; ring

end HyperbolicPlane.Profiles
