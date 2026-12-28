import Review.RecursionProjection

/-! Uniqueness of a centered primitive and of the tangential part
of the next coefficient, including the radial derivative on the closed
strips. Equality of the two prescribed pairings determines the first
pair of coordinates by the planar determinant of §3. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Filter Set Topology
open scoped ContDiff Real RealInnerProductSpace Matrix
open HyperbolicPlane.Profiles
open HyperbolicPlane.Profiles.Planar
namespace IndependentInverse.Recursion
variable {c Ω : ℝ} {χ root : ℝ → ℝ} {b L i N : ℕ} {t : ℝ}



theorem unique_strip (b : ℕ) : UniqueDiffOn ℝ {s | onStrip b s} := by
  intro t ht
  have hw := width_pos
  cases b with
  | zero =>
    exact (uniqueDiffOn_Icc (neg_lt_self hw) _ (abs_le.mp ht)).mono
      (fun _ hs => abs_le.mpr hs)
  | succ n =>
    have hs : ((n:ℝ)+1)*width < ((n:ℝ)+2)*width := by linarith
    rcases (onStrip_ends n t).mp ht with h|h
    · exact (uniqueDiffOn_Icc hs _ h).mono fun _ hx => (onStrip_ends n _).mpr (.inl hx)
    · exact (uniqueDiffOn_Icc (neg_lt_neg hs) t ⟨neg_le.mp h.2,le_neg.mp h.1⟩).mono
        fun _ hx => (onStrip_ends n _).mpr (.inr ⟨le_neg.mpr hx.2,neg_le.mpr hx.1⟩)

section Derivatives
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {d e : E}

theorem deriv_uniq (ht : onStrip b t) (hf : HasDerivAt f d t) (hg : HasDerivAt g e t)
    (he : ∀ s, onStrip b s → f s = g s) : d = e := by
  have hu := unique_strip b t ht
  exact ((hf.hasDerivWithinAt.derivWithin hu).symm.trans
    (derivWithin_congr (fun x hx => he x hx) (he t ht))).trans
      (hg.hasDerivWithinAt.derivWithin hu)

theorem same_derivative (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (he : ∀ x, deriv f x = deriv g x) (x : ℝ) :
    f x - g x = f 0 - g 0 := by
  have hd (u : ℝ) : deriv (f-g) u = 0 := by
    rw [deriv_sub (hf u) (hg u),he u,sub_self]
  exact is_const_of_deriv_eq_zero (hf.sub hg) hd x 0

theorem centered_unique [CompleteSpace E] (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hfm : average f = 0) (hgm : average g = 0)
    (he : ∀ x, deriv f x = deriv g x) (x : ℝ) : f x = g x := by
  have hc : f - g = fun _ => f 0 - g 0 := funext (same_derivative hf hg he)
  have hz : mean (f-g) = 0 := (mean_sub hf.continuous hg.continuous).trans
    (by rw [show mean f = 0 from hfm,show mean g = 0 from hgm,sub_zero])
  rw [hc,mean_const] at hz
  exact sub_eq_zero.mp ((same_derivative hf hg he x).trans hz)

end Derivatives

def regular_on (b : ℕ) (U : Surface) : Prop :=
  ∀ t, onStrip b t → (∀ θ, ContDiffAt ℝ ∞ U (t,θ)) ∧
    average (fun θ => U (t,θ)) = 0

variable {U W : Surface}

theorem regular_on.time (h : regular_on b U) (ht : onStrip b t) (θ : ℝ) :
    HasDerivAt (fun s => U (s,θ)) (Dt U (t,θ)) t :=
  ((h t ht).1 θ |>.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t θ))

theorem regular_on.angle (h : regular_on b U) (ht : onStrip b t) (θ : ℝ) :
    HasDerivAt (fun x => U (t,x)) (Dx U (t,θ)) θ :=
  ((h t ht).1 θ |>.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt θ
    ((hasDerivAt_const θ t).prodMk (hasDerivAt_id' θ))

theorem first_unique (hu : regular_on b U) (hw : regular_on b W) (ht : onStrip b t)
    (he : ∀ θ, Dx U (t,θ) = Dx W (t,θ)) :
    ∀ θ, U (t,θ) = W (t,θ) :=
  centered_unique (fun θ => (hu.angle ht θ).differentiableAt)
    (fun θ => (hw.angle ht θ).differentiableAt) (hu t ht).2 (hw t ht).2 fun θ =>
      (hu.angle ht θ).deriv.trans ((he θ).trans (hw.angle ht θ).deriv.symm)

theorem projected_unique (hu : regular_on b U) (hw : regular_on b W) (ht : onStrip b t)
    (v : Ambient) (he : ∀ θ, ⟪v,Dx U (t,θ)⟫ = ⟪v,Dx W (t,θ)⟫) :
    ∀ θ, ⟪v,U (t,θ)⟫ = ⟪v,W (t,θ)⟫ := by
  let A := innerSL ℝ v
  have hu' (θ : ℝ) := A.hasFDerivAt.comp_hasDerivAt θ (hu.angle ht θ)
  have hw' (θ : ℝ) := A.hasFDerivAt.comp_hasDerivAt θ (hw.angle ht θ)
  have hm {Z : Surface} (h : regular_on b Z) :
      average (A ∘ (fun θ => Z (t,θ))) = 0 := by
    have hc : Continuous (fun θ => Z (t,θ)) :=
      continuous_iff_continuousAt.mpr fun θ => (h.angle ht θ).continuousAt
    exact (mean_linear A hc).trans ((congrArg A (h t ht).2).trans (map_zero A))
  exact centered_unique (fun θ => (hu' θ).differentiableAt)
    (fun θ => (hw' θ).differentiableAt) (hm hu) (hm hw) fun θ =>
      (hu' θ).deriv.trans ((he θ).trans (hw' θ).deriv.symm)

theorem tangent_coordinates (hc : 0 < c) (hc1 : c < 1) {v w : Ambient}
    (hy : ⟪Y c t,v⟫ = ⟪Y c t,w⟫)
    (hd : ⟪deriv (Y c) t,v⟫ = ⟪deriv (Y c) t,w⟫) :
    v 0 = w 0 ∧ v 1 = w 1 := by
  have hn : IndependentApproximation.planeDet (Y c t) (deriv (Y c) t) ≠ 0 := by
    have hq := IndependentApproximation.q_pos hc hc1 t
    have ha := IndependentApproximation.a_pos t
    rw [funext (Y_agrees c),IndependentApproximation.seed_det hc hc1]
    exact neg_ne_zero.mpr (by positivity)
  rw [IndependentApproximation.planeDet] at hn
  have hy0 : Y c t 2 = 0 ∧ Y c t 3 = 0 := by rw [Y_agrees]; exact IndependentApproximation.Y_planar c t
  have hd0 : deriv (Y c) t 2 = 0 ∧ deriv (Y c) t 3 = 0 := by
    rw [funext (Y_agrees c)]
    exact IndependentApproximation.deriv_Y_planar hc hc1 t
  simp only [PiLp.inner_apply,Fin.sum_univ_four,hy0.1,hy0.2,hd0.1,hd0.2,
    RCLike.inner_apply,conj_trivial,mul_zero,add_zero] at hy hd
  constructor
  · apply mul_left_cancel₀ hn
    linear_combination deriv (Y c) t 1 * hy - Y c t 1 * hd
  · apply mul_left_cancel₀ hn
    linear_combination Y c t 0 * hd - deriv (Y c) t 0 * hy

theorem tangent_unique (hc : 0 < c) (hc1 : c < 1) (hu : regular_on b U) (hw : regular_on b W)
    (hx : ∀ t, onStrip b t → ∀ θ, ⟪Y c t,Dx U (t,θ)⟫ = ⟪Y c t,Dx W (t,θ)⟫)
    (hs : ∀ t, onStrip b t → ∀ θ, ⟪Y c t,Dt U (t,θ)⟫ = ⟪Y c t,Dt W (t,θ)⟫)
    (ht : onStrip b t) (θ : ℝ) : U (t,θ) 0 = W (t,θ) 0 ∧ U (t,θ) 1 = W (t,θ) 1 := by
  have he (s : ℝ) (hs : onStrip b s) := projected_unique hu hw hs (Y c s) (hx s hs) θ
  have hd : HasDerivAt (Y c) (deriv (Y c) t) t := by
    rw [funext (Y_agrees c)]
    exact ((IndependentApproximation.contDiff_Y hc hc1).differentiable (by simp) t).hasDerivAt
  have hu' := hd.inner ℝ (hu.time ht θ)
  have hw' := hd.inner ℝ (hw.time ht θ)
  have hh := deriv_uniq ht hu' hw' he
  rw [hs t ht θ] at hh
  exact tangent_coordinates hc hc1 (he t ht) (add_left_cancel hh)

end IndependentInverse.Recursion
