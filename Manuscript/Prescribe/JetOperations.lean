import Manuscript.Prescribe.JetLimit

/-! Operations on convergent smooth families used in the collar formulas. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Manuscript.Prescribe.JetLimit

variable {ι : Type} {L : Filter ι} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem const (L : Filter ι) (x : F) :
    JetLimit L (fun _ (_ : E) => x) (fun _ => x) := fixed L contDiff_const

theorem sub {f g : ι → E → F} {f₀ g₀ : E → F} (hf : JetLimit L f f₀)
    (hg : JetLimit L g g₀) :
    JetLimit L (fun t x => f t x - g t x) (fun x => f₀ x - g₀ x) :=
  (hf.pair hg).post (u := fun z => z.1 - z.2) (by fun_prop)

theorem mul {f g : ι → E → ℝ} {f₀ g₀ : E → ℝ} (hf : JetLimit L f f₀)
    (hg : JetLimit L g g₀) :
    JetLimit L (fun t x => f t x * g t x) (fun x => f₀ x * g₀ x) :=
  (hf.pair hg).post (u := fun z => z.1 * z.2) (by fun_prop)

theorem smul {f : ι → E → ℝ} {g : ι → E → F} {f₀ : E → ℝ} {g₀ : E → F}
    (hf : JetLimit L f f₀) (hg : JetLimit L g g₀) :
    JetLimit L (fun t x => f t x • g t x) (fun x => f₀ x • g₀ x) :=
  (hf.pair hg).post (u := fun z => z.1 • z.2) (by fun_prop)

theorem sum {A : Type} (s : Finset A) {f : A → ι → E → F} {g : A → E → F}
    (hf : ∀ i, JetLimit L (f i) (g i)) :
    JetLimit L (fun t x => ∑ i ∈ s, f i t x) (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (E := E) L (0:F)
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih

theorem pi {A : Type} [Fintype A] {f : ι → E → A → F} {g : E → A → F}
    (hf : ∀ i, JetLimit L (fun t x => f t x i) (fun x => g x i)) :
    JetLimit L f g := by
  classical
  let S := fun i => ContinuousLinearMap.single ℝ (fun _ : A => F) i
  have he (v : A → F) : ∑ i, S i (v i) = v := by
    funext j
    simp [S,Finset.sum_apply,Pi.single_apply]
  have h := sum Finset.univ (fun i => (hf i).post (S i).contDiff)
  simpa only [he] using h

theorem derive {f : ι → ℝ → ℝ} {g : ℝ → ℝ} (hf : JetLimit L f g) :
    JetLimit L (fun t => deriv (f t)) (deriv g) :=
  hf.derivMap.post (ContinuousLinearMap.apply ℝ ℝ (1:ℝ)).contDiff

theorem of_derivative {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    (hs : ∀ᶠ t in L, ContDiff ℝ ∞ (f t)) (hg : ContDiff ℝ ∞ g)
    (hv : ∀ x, Tendsto (fun q : ι × ℝ => f q.1 q.2) (L ×ˢ 𝓝 x) (𝓝 (g x)))
    (hd : JetLimit L (fun t => deriv (f t)) (deriv g)) : JetLimit L f g := by
  have hh : JetLimit L (fun t => fderiv ℝ (f t)) (fderiv ℝ g) := by
    have he (u : ℝ → ℝ) : (fun x => (deriv u x) • ContinuousLinearMap.id ℝ ℝ) =
        fderiv ℝ u := by
      funext x
      ext
      simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul,mul_one]
      rfl
    exact (hd.smul (const L (ContinuousLinearMap.id ℝ ℝ))).congr
      (Eventually.of_forall fun t => he (f t)) (he g)
  refine ⟨hs,hg,fun n x => ?_⟩
  cases n with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ ℝ ℝ).symm.continuous.continuousAt.tendsto.comp (hv x)
  | succ n =>
    simp only [iteratedFDeriv_succ_eq_comp_right]
    exact (continuousMultilinearCurryRightEquiv' ℝ n ℝ ℝ).symm.continuous.continuousAt.tendsto.comp
      (hh.jet n x)

end Manuscript.Prescribe.JetLimit
