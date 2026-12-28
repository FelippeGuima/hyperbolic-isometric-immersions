import HyperbolicPlane.LinearGrowth

/-! Uniform control of derivatives of nonsingular Gram matrix inverses. -/
noncomputable section
open scoped ContDiff Matrix
namespace HyperbolicPlane.Profiles.ProfileGrowth

private theorem append_axis (w : List (Fin 2)) (i : Fin 2) (f : Plane → ℝ) :
    orderedJet (w++[i]) f = partialD i (orderedJet w f) := by
  induction w generalizing f with
  | nil => rfl
  | cons j w ih => exact ih (partialD j f)

private theorem ordered_smooth (w : List (Fin 2)) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (orderedJet w f) := by
  induction w generalizing f with
  | nil => exact hf
  | cons i w ih => exact ih ((hf.fderiv_right (by simp)).clm_apply contDiff_const)

private theorem pd_product {f g : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 2) (p : Plane) :
    partialD i (f*g) p = f p*partialD i g p + g p*partialD i f p := by
  simp [partialD,fderiv_mul (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]

private theorem pd_power {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (i : Fin 2) (p : Plane) :
    partialD i (f^(n+1)) p = ((n+1:ℕ):ℝ)*f p^n*partialD i f p := by
  unfold partialD
  change (fderiv ℝ (fun z => f z^(n+1)) p) _ = _
  rw [fderiv_fun_pow (n+1) (hf.differentiable (by simp) p)]
  simp [mul_assoc]

/-- A uniformly positive absolute lower bound on the cells and pointwise nonsingularity
of a smooth extension imply bounded derivatives of every order for its reciprocal. -/
theorem inv_bounded {f : Cell → Plane → ℝ} (H : ProfileGrowth 0 f) (hn : ∀ c p, f c p ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) (hm : ∀ c p, belongs c p.1 → δ ≤ |f c p|) :
    ProfileGrowth 0 (fun c p => (f c p)⁻¹) := by
  let g := fun c (p : Plane) => (f c p)⁻¹
  have hg (c : Cell) : ContDiff ℝ ∞ (g c) := (H.smooth c).inv (hn c)
  have hnum (w : List (Fin 2)) : ∃ A : Cell → Plane → ℝ, ProfileGrowth 0 A ∧
      ∀ c p, (f c p)^(w.length+1)*orderedJet w (g c) p = A c p := by
    induction w using List.reverseRecOn with
    | nil =>
      exact ⟨fun _ _ => 1, const 1,fun c p => by simp [orderedJet,g,hn c p]⟩
    | append_singleton w i ih =>
      obtain ⟨A,hA,he⟩ := ih
      let n := w.length
      let B := fun c p => f c p * partialD i (A c) p - ((n+1:ℕ):ℝ)*partialD i (f c) p * A c p
      have hB : ProfileGrowth 0 B := (H.mul (hA.derivAxis i)).sub
        (((H.derivAxis i).const_smul ((n+1:ℕ):ℝ)).mul hA)
      refine ⟨B,hB,fun c p => ?_⟩
      have e : f c^(n+1) * orderedJet w (g c) = A c := funext (he c)
      have hd := congrArg (fun F : Plane → ℝ => partialD i F p) e
      change partialD i (f c^(n+1) * orderedJet w (g c)) p = partialD i (A c) p at hd
      rw [pd_product (f := f c^(n+1)) ((H.smooth c).pow (n+1)) (ordered_smooth _ (hg c)),pd_power (H.smooth c)] at hd
      simp only [Pi.pow_apply] at hd
      simp only [List.length_append,List.length_singleton,append_axis]
      change f c p^(n+1+1)*partialD i (orderedJet w (g c)) p =
        f c p*partialD i (A c) p - ((n+1:ℕ):ℝ)*partialD i (f c) p * A c p
      rw [← he c p,← hd,pow_succ (f c p) (n+1),pow_succ (f c p) n]
      ring
  refine ⟨hg,fun w => ?_⟩
  obtain ⟨A,hA,he⟩ := hnum w
  obtain ⟨C,hC,hb⟩ := hA.jets []
  refine ⟨C/δ^(w.length+1),by positivity,fun c p hp => ?_⟩
  have hh : |A c p| ≤ C := by simpa [orderedJet,Real.norm_eq_abs] using hb c p hp
  have hd := pow_le_pow_left₀ hδ.le (hm c p hp) (w.length+1)
  have hl := mul_le_mul_of_nonneg_right hd (abs_nonneg (orderedJet w (g c) p))
  rw [← abs_pow, ← abs_mul, he c p] at hl
  simpa [Real.norm_eq_abs] using (le_div_iff₀ (pow_pos hδ (w.length+1))).2
    ((mul_comm ..).trans_le (hl.trans hh))

end HyperbolicPlane.Profiles.ProfileGrowth
