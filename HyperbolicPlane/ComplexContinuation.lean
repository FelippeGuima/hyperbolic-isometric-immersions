import HyperbolicPlane.Operators
/-! Holomorphic continuation of identities from the real plane to a complex product
of strips, as used in the polynomial reproduction argument in §6. -/
noncomputable section
open Complex Filter Set
open scoped Topology
namespace HyperbolicPlane

def horizontalStrip (ρ : ℝ) := {z : ℂ | |z.im| < ρ}

private theorem real_slice_identity {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set ℂ} (hD : IsPreconnected D) (h₀ : (0:ℂ) ∈ D)
    {f g : ℂ → E} (hf : AnalyticOnNhd ℂ f D) (hg : AnalyticOnNhd ℂ g D)
    (h : ∀ x : ℝ, f x = g x) : EqOn f g D := by
  apply hf.eqOn_of_preconnected_of_frequently_eq hg hD h₀
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := ({0}:Set ℝ)ᶜ)] with x hx
      simpa using hx
  exact ht.frequently (Filter.Eventually.of_forall h).frequently

/-- Equality on all real centers determines a holomorphic identity on the whole
product of connected complex coordinate domains containing the real axes. -/
theorem continuation_from_real_plane {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D U : Set ℂ} (hD : IsPreconnected D) (hU : IsPreconnected U) (hℝ : ∀ x : ℝ, (x : ℂ) ∈ D)
    (hℝ' : ∀ x : ℝ, (x : ℂ) ∈ U) {f g : ℂ × ℂ → E}
    (hf : AnalyticOnNhd ℂ f (D ×ˢ U)) (hg : AnalyticOnNhd ℂ g (D ×ˢ U))
    (h : ∀ x y : ℝ, f (x,y) = g (x,y)) : EqOn f g (D ×ˢ U) := by
  have hD₀ : (0:ℂ) ∈ D := by simpa using hℝ 0
  have hU₀ : (0:ℂ) ∈ U := by simpa using hℝ' 0
  have h₁ (y : ℝ) : EqOn (fun x : ℂ => f (x,y)) (fun x : ℂ => g (x,y)) D := by
    apply real_slice_identity hD hD₀ _ _ (fun x => h x y)
    · intro x hx
      exact (hf (x,y) ⟨hx,hℝ' y⟩).comp (f := fun z : ℂ => (z,(y : ℂ))) (analyticAt_id.prod analyticAt_const)
    · intro x hx
      exact (hg (x,y) ⟨hx,hℝ' y⟩).comp (f := fun z : ℂ => (z,(y : ℂ))) (analyticAt_id.prod analyticAt_const)
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  have h₂ : EqOn (fun z : ℂ => f (x,z)) (fun z : ℂ => g (x,z)) U := by
    apply real_slice_identity hU hU₀ _ _ (fun r => h₁ r hx)
    · intro z hz
      exact (hf (x,z) ⟨hx,hz⟩).comp (analyticAt_const.prod analyticAt_id)
    · intro z hz
      exact (hg (x,z) ⟨hx,hz⟩).comp (analyticAt_const.prod analyticAt_id)
  exact h₂ hy

/-- The vertical strip with a continuous positive half-width has connected
horizontal domain, including when that width tends to zero at infinity. -/
private theorem variable_strip_connected (w : ℝ → ℝ) (hw : Continuous w) (hp : ∀ x, 0 < w x) :
    IsPreconnected {z : ℂ | |z.im| < w z.re} := by
  let A : ℝ × ℝ → ℂ := fun p => ⟨p.1, w p.1 * p.2⟩
  have hA : Continuous A := Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_fst.prodMk ((hw.comp continuous_fst).mul continuous_snd))
  have he : A '' ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-1 : ℝ) 1) = {z : ℂ | |z.im| < w z.re} := by
    ext z
    constructor
    · rintro ⟨⟨x,y⟩,⟨_,hy⟩,rfl⟩
      change |w x * y| < w x
      rw [abs_mul,abs_of_pos (hp x)]
      simpa using mul_lt_mul_of_pos_left (abs_lt.mpr hy) (hp x)
    · intro hz
      change |z.im| < w z.re at hz
      refine ⟨(z.re,z.im/w z.re),⟨Set.mem_univ _,?_⟩,?_⟩
      · exact abs_lt.mp (by rw [abs_div, abs_of_pos (hp _), div_lt_one (hp _)]; exact hz)
      · apply Complex.ext
        · rfl
        · change w z.re * (z.im / w z.re) = z.im
          field_simp [(hp _).ne']
  rw [← he]
  exact (isPreconnected_univ.prod isPreconnected_Ioo).image A hA.continuousOn

/-- Width depends only on the real time coordinate, as on the Newton domains.
Holomorphic identities that hold on the real plane extend over the full domain. -/
theorem continuation_on_variable_tube {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (w : ℝ → ℝ) (hw : Continuous w) (hp : ∀ x, 0 < w x)
    {f g : ℂ × ℂ → E}
    (hf : AnalyticOnNhd ℂ f {z | |z.1.im| < w z.1.re ∧ |z.2.im| < w z.1.re})
    (hg : AnalyticOnNhd ℂ g {z | |z.1.im| < w z.1.re ∧ |z.2.im| < w z.1.re})
    (h : ∀ x y : ℝ, f (x,y) = g (x,y)) :
    EqOn f g {z | |z.1.im| < w z.1.re ∧ |z.2.im| < w z.1.re} := by
  let D := {x : ℂ | |x.im| < w x.re}
  have hr (x : ℝ) : (x : ℂ) ∈ D := by simpa [D] using hp x
  have h₁ (y : ℝ) : EqOn (fun x : ℂ => f (x,y)) (fun x : ℂ => g (x,y)) D := by
    apply real_slice_identity (variable_strip_connected w hw hp) (by simpa using hp 0) _ _ (fun x => h x y)
    · intro x hx
      exact (hf (x,y) ⟨hx,by simpa using hp x.re⟩).comp (f := fun z : ℂ => (z,(y : ℂ))) (analyticAt_id.prod analyticAt_const)
    · intro x hx
      exact (hg (x,y) ⟨hx,by simpa using hp x.re⟩).comp (f := fun z : ℂ => (z,(y : ℂ))) (analyticAt_id.prod analyticAt_const)
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  let U := {r : ℂ | |r.im| < w x.re}
  have hU : IsPreconnected U := variable_strip_connected (fun _ => w x.re) continuous_const (fun _ => hp _)
  have h₂ : EqOn (fun z : ℂ => f (x,z)) (fun z : ℂ => g (x,z)) U := by
    apply real_slice_identity hU (by simpa [U] using hp x.re) _ _ (fun r => h₁ r hx)
    · intro z hz
      exact (hf (x,z) ⟨hx,hz⟩).comp (analyticAt_const.prod analyticAt_id)
    · intro z hz
      exact (hg (x,z) ⟨hx,hz⟩).comp (analyticAt_const.prod analyticAt_id)
  exact h₂ hy

end HyperbolicPlane
