import Mathlib

/-! §3.  Lifting the angular velocity homotopy and the obstruction to varying
the frequency on a ruling. -/

noncomputable section
open Set
namespace IndependentApproximation

theorem frequency_obstruction {K : ℝ → ℝ} {t : ℝ} (h : deriv K t ≠ 0)
    (B : ℝ) : ∃ x : ℝ, B < |deriv (fun u => K u * x) t| := by
  refine ⟨(B+1) / deriv K t, ?_⟩
  rw [((differentiableAt_of_deriv_ne_zero h).hasDerivAt.mul_const _).deriv,
    mul_div_cancel₀ _ h]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- The local inverse near each point gives a product neighborhood, with
all branches indexed by the discrete subgroup of arguments of one. -/
theorem covering_circle_exp : IsCoveringMap Circle.exp := by
  let D : Set ℝ := Circle.exp ⁻¹' {1}
  have hi : Circle.exp '' D = {1} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · rintro (rfl : y = 1)
      exact ⟨0, Circle.exp_zero, Circle.exp_zero⟩
  haveI : DiscreteTopology (Circle.exp '' D) := by rw [hi]; infer_instance
  have hD : DiscreteTopology D :=
    isLocalHomeomorph_circleExp.isLocalHomeomorphOn.discreteTopology_of_image
  intro y
  obtain ⟨e, he, h⟩ := isLocalHomeomorph_circleExp (Complex.arg y)
  have hy := e.map_source he
  rw [← h, Circle.exp_arg] at hy
  let U := e.target
  let g : U → ℝ := fun z => e.symm z
  have hg : Continuous g := continuousOn_iff_continuous_restrict.mp e.continuousOn_invFun
  have hr (z : U) : Circle.exp (g z) = z := by rw [h]; exact e.right_inv z.2
  let A := Circle.exp ⁻¹' U
  let π : A → U := fun t => ⟨Circle.exp t, t.2⟩
  have hc : Continuous π := (Circle.exp.continuous.comp continuous_subtype_val).subtype_mk _
  let δ : A → D := fun t => ⟨(t : ℝ) - g (π t), by
    change Circle.exp _ = 1
    rw [Circle.exp_sub, hr]
    exact div_self' _⟩
  have hd : Continuous δ := (continuous_subtype_val.sub (hg.comp hc)).subtype_mk _
  let inv : U × D → A := fun z => ⟨g z.1 + z.2, by
    change Circle.exp _ ∈ U
    rw [Circle.exp_add, hr, show Circle.exp z.2 = 1 from z.2.2, mul_one]
    exact z.1.2⟩
  have hπ (z : U × D) : π (inv z) = z.1 := by
    ext1
    change Circle.exp (g z.1 + z.2) = _
    rw [Circle.exp_add, hr, show Circle.exp z.2 = 1 from z.2.2, mul_one]
  let H : A ≃ₜ U × D :=
    { toFun := fun t => (π t, δ t)
      invFun := inv
      left_inv := fun t => Subtype.ext (add_sub_cancel _ _)
      right_inv := fun z => Prod.ext (hπ z) (by
        ext1
        change g z.1 + (z.2 : ℝ) - g (π (inv z)) = _
        rw [hπ, add_sub_cancel_left])
      continuous_toFun := hc.prodMk hd
      continuous_invFun := ((hg.comp continuous_fst).add
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := D)
  exact ⟨hD, U, hy, e.open_target, e.open_target.preimage Circle.exp.continuous, H, fun _ => rfl⟩

private theorem lift_difference {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ x, Circle.exp (f x) = Circle.exp (g x)) (x y : X) :
    f x - g x = f y - g y := by
  have h : Circle.exp ∘ (fun z => f z - g z) = Circle.exp ∘ (fun _ => f y - g y) := by
    ext1 z
    simp [Circle.exp_sub, he]
  exact congrFun (covering_circle_exp.eq_of_comp_eq (hf.sub hg) continuous_const h y rfl) x

/-- A continuous family of loops admits a simultaneous lift. Its angular
increment is a single integer multiple of 2π, independent of the loop. -/
theorem winding_constant {H : Icc (0 : ℝ) 1 × ℝ → Circle} (hc : Continuous H)
    (hp : ∀ s, Function.Periodic (fun t => H (s,t)) (2*Real.pi)) :
    ∃ (g : Icc (0 : ℝ) 1 × ℝ → ℝ) (n : ℤ), Continuous g ∧
      (∀ p, Circle.exp (g p) = H p) ∧
      ∀ s t, g (s,t + 2*Real.pi) - g (s,t) = n * (2*Real.pi) := by
  let F : C(ℝ × ℝ, Circle) :=
    ⟨fun p => H (projIcc 0 1 zero_le_one p.1,p.2),
      hc.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)⟩
  obtain ⟨G, ⟨_,hG⟩, _⟩ := covering_circle_exp.existsUnique_continuousMap_lifts
    F 0 (Complex.arg (F 0)) (Circle.exp_arg _)
  let g := fun p : Icc (0 : ℝ) 1 × ℝ => G (p.1,p.2)
  have hg : Continuous g := G.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have he (p : Icc (0 : ℝ) 1 × ℝ) : Circle.exp (g p) = H p := by
    have hh := congrFun hG (p.1,p.2)
    change Circle.exp (g p) = H (projIcc 0 1 zero_le_one p.1,p.2) at hh
    rwa [projIcc_of_mem zero_le_one p.1.2] at hh
  let T := 2 * Real.pi
  let g' := fun p : Icc (0 : ℝ) 1 × ℝ => g (p.1,p.2 + T)
  have hg' : Continuous g' := hg.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
  have he' (p) : Circle.exp (g' p) = Circle.exp (g p) := by
    unfold g'
    rw [he, he]
    exact hp p.1 p.2
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp
    (show Circle.exp (g' (0,0) - g (0,0)) = 1 by rw [Circle.exp_sub, he', div_self'])
  exact ⟨g, n, hg, he, fun s t => (lift_difference hg' hg he' (s,t) (0,0)).trans hn⟩

/-- Doubling a loop doubles its angular increment, so a deformation
into the double traversal forces zero winding. -/
theorem winding_zero {H : Icc (0 : ℝ) 1 × ℝ → Circle} (hc : Continuous H)
    (hp : ∀ s, Function.Periodic (fun t => H (s,t)) (2*Real.pi))
    (hd : ∀ t, H (1,t) = H (0,2*t)) :
    ∃ g : Icc (0 : ℝ) 1 × ℝ → ℝ, Continuous g ∧ (∀ p, Circle.exp (g p) = H p) ∧
      ∀ s, Function.Periodic (fun t => g (s,t)) (2*Real.pi) := by
  obtain ⟨g,n,hg,he,hg'⟩ := winding_constant hc hp
  let T := 2*Real.pi
  have hi := lift_difference (f := fun t => g (1,t)) (g := fun t => g (0,2*t))
    (by fun_prop) (by fun_prop) (fun t => by rw [he, he, hd]) T 0
  rw [mul_zero, two_mul] at hi
  have hs (s) : g (s,T) - g (s,0) = n * T := by simpa [T] using hg' s 0
  have hT : g (0,T+T) - g (0,T) = n * T := hg' 0 T
  have hzero : (n : ℝ) * T = 0 := by linarith [hs 0, hs 1]
  exact ⟨g,hg,he,fun s t => sub_eq_zero.mp ((hg' s t).trans hzero)⟩

end IndependentApproximation
