import Manuscript.Ancillary.SharpDeterminant

/-! The two weighted derivative estimates immediately after (iv-scaled). -/

noncomputable section
open Real
namespace HyperbolicPlane.Profiles.Planar

private theorem physical_tangents (F : Surface) {n : ℕ} (hn : 1 ≤ n) (c : Cell) (p : Plane) :
    timeTangent F n c p = (dt F (physicalPoint n c p)).ofLp ∧
    normalizedTangent F n c p =
      (cosh (cellMidpoint c))⁻¹ • (dx F (physicalPoint n c p)).ofLp := by
  obtain ⟨h₀,_,h₁,_⟩ := physical_columns F hn c (physicalPoint n c p)
  have hp : physicalDatum F n c (physicalPoint n c p) = actualDatum F n c p := by
    simp [physicalDatum,physicalPoint,(frequency_pos hn c).ne']
  rw [hp] at h₀ h₁
  exact ⟨h₀,h₁⟩

private theorem mixed_smul (b : ℝ) (f : Plane → V 4) (j h : ℕ) :
    mixedD j h (b • f) = b • mixedD j h f := by
  have e (f' : Plane → V 4) : physicalPullback 1 f' = f' := by funext q; simp [physicalPullback]
  simpa only [e,one_pow,mul_one] using mixedD_scaledPullback zero_lt_one b f j h

theorem paper_tangent_bounds (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L : ℕ) (hL : 1 ≤ L) (j h : ℕ) :
    let F := (constructed g.seed g.speed g.c g.E).F L
    ∃ C > (0:ℝ), ∀ n : ℕ, 1 ≤ n → ∀ c (p : Plane), belongs c p.1 →
      ‖mixedD j h (fun q => (dt (F n) (physicalPoint n c q)).ofLp -
        seedY g.seed g.c q.1) p‖ ≤ C / (n * cosh p.1 ^ 6) ∧
      ‖mixedD j h (fun q => (dx (F n) (physicalPoint n c q)).ofLp -
        modelX (inCell g c) q) p‖ ≤ C / (n * cosh p.1 ^ 4) := by
  let F := (constructed g.seed g.speed g.c g.E).F L
  obtain ⟨C,hC,H⟩ := fast_tangent_jet_bound g hg L hL j h
  refine ⟨4*C,by positivity,fun n hn c p hp => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hc := cosh_pos p.1
  have ha := cosh_pos (cellMidpoint c)
  have hk := frequency_pos hn c
  have hbound (d m : ℕ) (he : d+m=8) :
      C*(frequency n c)⁻¹ * cosh p.1 ^ d ≤ 4*C / (n * cosh p.1 ^ m) := by
    rw [le_div_iff₀ (by positivity : 0 < (n : ℝ) * cosh p.1 ^ m)]
    calc
      _ = C*(frequency n c)⁻¹ * (n:ℝ) * cosh p.1 ^ 8 := by rw [← he,pow_add]; ring
      _ ≤ C*(frequency n c)⁻¹ * (n:ℝ) * (4 * multiplier c) :=
        mul_le_mul_of_nonneg_left (cell_frequency_bounds c p.1 hp).1 (by positivity)
      _ = 4*C := by
        rw [show C*(frequency n c)⁻¹ * (n:ℝ) * (4*multiplier c) =
          4*C*((frequency n c)⁻¹*frequency n c) by unfold frequency; ring,
          inv_mul_cancel₀ hk.ne',mul_one]
  let T := fun q => (dt (F n) (physicalPoint n c q)).ofLp - seedY g.seed g.c q.1
  let X := fun q => (dx (F n) (physicalPoint n c q)).ofLp - modelX (inCell g c) q
  have hT : timeTangent (F n) n c - (fun q => seedY g.seed g.c q.1) = T := by
    funext q
    rw [Pi.sub_apply,(physical_tangents (F n) hn c q).1]
  have hX : normalizedTangent (F n) n c - modelTangent g c =
      (cosh (cellMidpoint c))⁻¹ • X := by
    funext q
    rw [Pi.sub_apply,(physical_tangents (F n) hn c q).2,Pi.smul_apply]
    unfold X
    rw [smul_sub]
    rfl
  obtain ⟨ht,hx⟩ := H n hn c p hp
  rw [hT] at ht
  rw [hX,mixed_smul,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),
    ← div_eq_inv_mul] at hx
  exact ⟨ht.trans (hbound 2 6 rfl),
    ((div_le_div_iff_of_pos_right ha).mp hx).trans (hbound 4 4 rfl)⟩

end HyperbolicPlane.Profiles.Planar
