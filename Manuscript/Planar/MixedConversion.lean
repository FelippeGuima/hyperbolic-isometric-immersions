import Manuscript.Planar.Data

/-! Conversion between the coordinate derivatives in the statement of
Proposition 3.1 and the iterated partials used for the series algebra. -/
noncomputable section
open scoped ContDiff Topology
namespace HyperbolicPlane.Profiles.Planar

variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {p : Plane} {f : Plane → E}

/-- Along an affine coordinate line the two iterations of differentiation
agree. Only finitely many derivatives in the ambient plane are required. -/
private theorem line_iter (i : Fin 2) (l : ℝ → Plane) (x : ℝ)
    (hl : ∀ y, HasDerivAt l (if i = 0 then (1,0) else (0,1)) y)
    (n : ℕ) (hf : ContDiffAt ℝ n f (l x)) :
    iteratedDeriv n (f ∘ l) x = (partialD i)^[n] f (l x) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have he : deriv (f ∘ l) =ᶠ[𝓝 x] partialD i f ∘ l := by
      filter_upwards [(hl x).continuousAt.eventually (hf.eventually (by simp))] with y hy
      exact ((hy.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y (hl y)).deriv
    rw [iteratedDeriv_succ', he.iteratedDeriv_eq n, Function.iterate_succ_apply]
    exact ih ((hf.fderiv_right (by simp)).clm_apply contDiffAt_const)

private theorem iter_smooth (hf : ContDiffAt ℝ ∞ f p) (i : Fin 2) (n : ℕ) :
    ContDiffAt ℝ ∞ ((partialD i)^[n] f) p := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem mixed_eq_mixedD (hf : ContDiffAt ℝ ∞ f p) (j h : ℕ) :
    IndependentApproximation.mixed j h f p = mixedD j h f p := by
  let T := fun t : ℝ => (t,p.2)
  have hT (t : ℝ) : HasDerivAt T (1,0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t p.2)
  have hx : (fun t => iteratedDeriv h (fun x => f (t,x)) p.2) =ᶠ[𝓝 p.1]
      ((partialD 1)^[h] f) ∘ T := by
    have hs : ContDiffAt ℝ h f (T p.1) := contDiffAt_infty.mp hf h
    filter_upwards [(hT p.1).continuousAt.eventually (hs.eventually (by simp))] with t ht
    exact line_iter 1 (fun x : ℝ => (t,x)) p.2
      (fun x => (hasDerivAt_const x t).prodMk (hasDerivAt_id' x)) h ht
  unfold IndependentApproximation.mixed
  rw [hx.iteratedDeriv_eq j]
  exact line_iter 0 T p.1 hT j (contDiffAt_infty.mp (iter_smooth hf 1 h) j)

theorem mixed_congr {g : Plane → E} (he : f =ᶠ[𝓝 p] g) (j h : ℕ) :
    IndependentApproximation.mixed j h f p = IndependentApproximation.mixed j h g p := by
  unfold IndependentApproximation.mixed
  apply Filter.EventuallyEq.iteratedDeriv_eq
  have hT : Continuous (fun t : ℝ => (t,p.2)) := continuous_id.prodMk continuous_const
  filter_upwards [(hT.continuousAt (x := p.1)).eventually (eventually_eventually_nhds.mpr he)]
    with t ht
  have hx : Continuous (fun x : ℝ => (t,x)) := continuous_const.prodMk continuous_id
  exact Filter.EventuallyEq.iteratedDeriv_eq h ((hx.continuousAt (x := p.2)).eventually ht)

theorem iteratedDeriv_linear (L : E →L[ℝ] D) {u : ℝ → E} {t : ℝ}
    (hu : ContDiffAt ℝ ∞ u t) (j : ℕ) :
    iteratedDeriv j (L ∘ u) t = L (iteratedDeriv j u t) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left (contDiffAt_infty.mp hu j) le_rfl]
  rfl

theorem mixed_linear (L : E →L[ℝ] D) (hf : ContDiffAt ℝ ∞ f p) (j h : ℕ) :
    IndependentApproximation.mixed j h (L ∘ f) p = L (mixedD j h f p) := by
  let T := fun t : ℝ => (t,p.2)
  have hT : ContDiff ℝ ∞ T := contDiff_id.prodMk contDiff_const
  have hx : (fun t => iteratedDeriv h (fun x => L (f (t,x))) p.2) =ᶠ[𝓝 p.1]
      L ∘ ((partialD 1)^[h] f) ∘ T := by
    have hs : ContDiffAt ℝ h f (T p.1) := contDiffAt_infty.mp hf h
    filter_upwards [hT.continuous.continuousAt.eventually (hs.eventually (by simp))] with t ht
    let X := fun x : ℝ => (t,x)
    have hd : ContDiffAt ℝ h (f ∘ X) p.2 :=
      ht.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
    have he : iteratedDeriv h (L ∘ f ∘ X) p.2 = L (iteratedDeriv h (f ∘ X) p.2) := by
      rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
        L.iteratedFDeriv_comp_left hd le_rfl]
      rfl
    exact he.trans (congrArg L (line_iter 1 X p.2
      (fun x => (hasDerivAt_const x t).prodMk (hasDerivAt_id' x)) h ht))
  have hs : ContDiffAt ℝ ∞ (((partialD 1)^[h] f) ∘ T) p.1 :=
    (iter_smooth hf 1 h).comp p.1 hT.contDiffAt
  refine (hx.iteratedDeriv_eq j).trans ((iteratedDeriv_linear L hs j).trans ?_)
  exact congrArg L (line_iter 0 T p.1
    (fun t => (hasDerivAt_id' t).prodMk (hasDerivAt_const t p.2)) j
    (contDiffAt_infty.mp (iter_smooth hf 1 h) j))

end HyperbolicPlane.Profiles.Planar
