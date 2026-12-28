import HyperbolicSpace.InverseEstimate
import HyperbolicSpace.Quadratic
import HyperbolicSpace.Majorant

/-! A quantitative right inverse on the annulus and one Newton step. -/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace HyperbolicSpace.Annulus

variable {J V : Surface} {H : Tensor} {A B C D : ℝ}

theorem SurfaceControl.mono (hJ : SurfaceControl A C J) (hc : C ≤ D) :
    SurfaceControl A D J := fun i l hl => (hJ i l hl).mono hc

theorem SurfaceControl.raise (hJ : SurfaceControl A C J) (ha : A ≤ B) :
    SurfaceControl B C J := fun i l hl => (hJ i l hl).raise ha

theorem SurfaceControl.add (hJ : SurfaceControl A C J) (hv : SurfaceControl A D V) :
    SurfaceControl A (C+D) (J+V) := by
  intro i l hl
  change Control A _ (pd l ((fun p => J p i) + fun p => V p i))
  rw [pd_add (contDiff_pi.mp hJ.smooth i) (contDiff_pi.mp hv.smooth i)]
  exact (hJ i l hl).add (hv i l hl)

theorem surfaceControl_zero (A : ℝ) : SurfaceControl A 0 0 := by
  intro i l hl
  change Control A 0 (pd l 0)
  rw [pd_zero]
  simpa only [abs_zero] using control_const A 0

theorem TensorControl.mono (h : TensorControl A C H) (hc : C ≤ D) :
    TensorControl A D H := fun i => (h i).mono hc

theorem TensorControl.neg (h : TensorControl A C H) :
    TensorControl A C (-H) := fun i => (h i).neg

theorem IsInvariant.smul (h : IsInvariant H) (x : ℝ) : IsInvariant (x • H) := by
  intro p i
  simp only [Pi.smul_apply, smul_eq_mul, h p i]
  ring

theorem IsEquivariant.smul (h : IsEquivariant J) (x : ℝ) : IsEquivariant (x • J) := by
  intro p i
  simp only [Pi.smul_apply, smul_eq_mul, h p i]
  ring

theorem IsEquivariant.add (h : IsEquivariant J) (hv : IsEquivariant V) :
    IsEquivariant (J + V) := by
  intro p i
  simp only [Pi.add_apply, h p i, hv p i, mul_add]

theorem IsPeriodic.smul {E : Type} [SMul ℝ E] {f : Plane → E} (h : IsPeriodic f)
    (x : ℝ) : IsPeriodic (x • f) :=
  fun u θ => congrArg (x • ·) (h u θ)

theorem IsPeriodic.add {E : Type} [Add E] {f g : Plane → E} (h : IsPeriodic f)
    (k : IsPeriodic g) : IsPeriodic (f + g) :=
  fun u θ => congrArg₂ (· + ·) (h u θ) (k u θ)

/-- The collar is an open set of heights on which the correction vanishes. -/
def Vanishes (O : Set ℝ) (H : Tensor) : Prop := ∀ u ∈ O, ∀ i θ, H i (u,θ) = 0

def FixedOn (O : Set ℝ) (J : Surface) : Prop := ∀ u ∈ O, ∀ θ, J (u,θ) = 0

structure Compatible (O : Set ℝ) (H : Tensor) : Prop where
  invariant : IsInvariant H
  periodic : ∀ i, IsPeriodic (H i)
  vanishes : Vanishes O H

structure Allowed (O : Set ℝ) (J : Surface) : Prop where
  equivariant : IsEquivariant J
  periodic : IsPeriodic J
  fixed : FixedOn O J

theorem Allowed.add {O : Set ℝ} (hj : Allowed O J) (hv : Allowed O V) : Allowed O (J+V) :=
  ⟨hj.equivariant.add hv.equivariant, hj.periodic.add hv.periodic, fun u hu θ => by
    simp [hj.fixed u hu θ, hv.fixed u hu θ]⟩

theorem Allowed.metric_neg {O : Set ℝ} (hO : IsOpen O) (hv : Allowed O V)
    (hs : ContDiff ℝ ∞ V) : Compatible O (-metric V) := by
  constructor
  · intro p i
    simp only [Pi.neg_apply, metric_invariant hs hv.equivariant p i, mul_neg]
  · exact fun i u θ => congrArg Neg.neg (metric_periodic hv.periodic i u θ)
  · intro u hu i θ
    have he : V =ᶠ[𝓝 (u,θ)] (fun _ => 0) := by
      filter_upwards [(continuous_fst.tendsto (u,θ)).eventually (hO.eventually_mem hu)] with p hp
      exact hv.fixed p.1 hp p.2
    fin_cases i <;> simp [metric, du, da, he.fderiv_eq]

def StepBound (M a K : ℝ) : Prop :=
  ∀ (t : Input M) (s : ℝ), a ≤ t.A → 0 < s → t.A+s ≤ a+1 →
    SurfaceControl (t.A+s) (Real.exp (K/s) / 9) (linearInverse t.J t.H)

theorem correction_step {M a K ε s : ℝ} {O : Set ℝ}
    (hO : IsOpen O) (h : StepBound M a K) (ha : 1 ≤ a) (ha' : a ≤ A)
    (hs : 0 < s) (hup : A+s ≤ a+1) (hε : 0 < ε)
    (hJ : SurfaceControl A M J) (hg : Guard M J) (he : IsEquivariant J) (hp : IsPeriodic J)
    (hh : TensorControl A ε H) (hc : Compatible O H) :
    ∃ V : Surface, Allowed O V ∧ SurfaceControl (A+s) (Real.exp (K/s) * ε) V ∧
      metricVariation J V = H := by
  let x := 3*ε
  have hx : 0 < x := by unfold x; positivity
  have h₁ : TensorControl A 1 (x⁻¹ • H) := by
    refine (hh.smul x⁻¹ (ha.trans ha')).mono ?_
    rw [abs_of_pos (inv_pos.mpr hx)]
    unfold x
    field_simp
    exact le_rfl
  let t : Input M := ⟨A,J,x⁻¹ • H,hJ,hg,he,hp,hc.invariant.smul _,
    fun i => (hc.periodic i).smul _,h₁⟩
  let V := linearInverse t.J t.H
  have hV : SurfaceControl (A+s) (Real.exp (K/s)/9) V := h t s ha' hs hup
  have hH : ∀ i, ContDiff ℝ ∞ (t.H i) := fun i => (t.data i).smooth
  have hd := hg.det_ne
  have hn := hg.denominator_ne
  refine ⟨x • V, ⟨?_,?_,?_⟩,?_,?_⟩
  · exact (linearInverse_equivariant hJ.smooth hH hd hn he t.invariant).smul x
  · exact (linearInverse_periodic hJ.smooth hH hd hn he t.invariant hp t.periodicH).smul x
  · intro u hu θ
    have hz : ∀ᶠ v in 𝓝 u, ∀ i θ, t.H i (v,θ) = 0 := by
      filter_upwards [hO.eventually_mem hu] with v hv i θ
      change x⁻¹ * H i (v,θ) = 0
      rw [hc.vanishes v hv, mul_zero]
    rw [Pi.smul_apply, show V (u,θ) = 0 from linearInverse_eq_zero_of_collar J hz θ, smul_zero]
  · refine (hV.smul x (by linarith)).mono ?_
    rw [abs_of_pos hx]
    unfold x
    exact le_of_eq (by ring)
  · rw [metricVariation_smul hJ.smooth hV.smooth x,
      show metricVariation J V = x⁻¹ • H from metricVariation_linearInverse hJ.smooth hH hd hn]
    exact smul_inv_smul₀ hx.ne' H

end HyperbolicSpace.Annulus
