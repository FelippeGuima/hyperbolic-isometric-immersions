import Manuscript.Relative.PrimitiveBounds
import HyperbolicSpace.LinearInverse

/-! # Local calculus of finite jets along one parallel -/

noncomputable section
open Filter Topology HyperbolicSpace.Annulus
open scoped ContDiff
namespace Manuscript.Relative

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℝ} {n m : ℕ}

structure ParallelJets (u : ℝ) (n : ℕ) (f g : Plane → E) : Prop where
  left : ∀ θ, ContDiffAt ℝ ∞ f (u,θ)
  right : ∀ θ, ContDiffAt ℝ ∞ g (u,θ)
  eq : ∀ i ≤ n, ∀ θ, iteratedFDeriv ℝ i f (u,θ) = iteratedFDeriv ℝ i g (u,θ)

namespace ParallelJets

variable {f g : Plane → E} {v w : Plane → F}

theorem value (h : ParallelJets u n f g) (θ : ℝ) : f (u,θ) = g (u,θ) := by
  have he := h.eq 0 (Nat.zero_le n) θ
  rw [iteratedFDeriv_zero_eq_comp,iteratedFDeriv_zero_eq_comp] at he
  exact (continuousMultilinearCurryFin0 ℝ Plane E).symm.injective he

theorem mono (h : ParallelJets u n f g) (hm : m ≤ n) : ParallelJets u m f g :=
  ⟨h.left,h.right,fun i hi => h.eq i (hi.trans hm)⟩

theorem congr {f' g' : Plane → E} (h : ParallelJets u n f g)
    (hf : ∀ θ, f' =ᶠ[𝓝 (u,θ)] f) (hg : ∀ θ, g' =ᶠ[𝓝 (u,θ)] g) :
    ParallelJets u n f' g' := by
  refine ⟨fun θ => (h.left θ).congr_of_eventuallyEq (hf θ),
    fun θ => (h.right θ).congr_of_eventuallyEq (hg θ),fun i hi θ => ?_⟩
  rw [((hf θ).iteratedFDeriv ℝ i).eq_of_nhds,((hg θ).iteratedFDeriv ℝ i).eq_of_nhds,
    h.eq i hi θ]

theorem comp (h : ParallelJets u n f g) (φ : E → F)
    (hφ : ∀ θ, ContDiffAt ℝ ∞ φ (f (u,θ))) : ParallelJets u n (φ ∘ f) (φ ∘ g) := by
  have hφ' (θ : ℝ) : ContDiffAt ℝ ∞ φ (g (u,θ)) := by rw [← h.value θ]; exact hφ θ
  refine ⟨fun θ => (hφ θ).comp _ (h.left θ),fun θ => (hφ' θ).comp _ (h.right θ),?_⟩
  intro i hi θ
  rw [iteratedFDeriv_comp (hφ θ) (h.left θ) (WithTop.coe_le_coe.mpr le_top),
    iteratedFDeriv_comp (hφ' θ) (h.right θ) (WithTop.coe_le_coe.mpr le_top),h.value θ]
  apply Finset.sum_congr rfl
  intro c _
  unfold FormalMultilinearSeries.compAlongOrderedFinpartition
  exact congrArg _ (funext fun j => h.eq _ ((c.partSize_le j).trans hi) θ)

private theorem jet_clm (L : E →L[ℝ] F) {x : Plane} (hf : ContDiffAt ℝ ∞ f x)
    (i : ℕ) (z : Fin i → Plane) :
    L (iteratedFDeriv ℝ i f x z) = iteratedFDeriv ℝ i (L ∘ f) x z := by
  rw [L.iteratedFDeriv_comp_left hf (WithTop.coe_le_coe.mpr le_top)]
  rfl

theorem pair (h : ParallelJets u n f g) (h' : ParallelJets u n v w) :
    ParallelJets u n (fun x => (f x,v x)) (fun x => (g x,w x)) := by
  have h₁ (θ : ℝ) := (h.left θ).prodMk (h'.left θ)
  have h₂ (θ : ℝ) := (h.right θ).prodMk (h'.right θ)
  refine ⟨h₁,h₂,fun i hi θ => ?_⟩
  apply ContinuousMultilinearMap.ext
  intro z
  apply Prod.ext
  · exact (jet_clm (ContinuousLinearMap.fst ℝ E F) (h₁ θ) i z).trans
      ((DFunLike.congr_fun (h.eq i hi θ) z).trans
        (jet_clm (ContinuousLinearMap.fst ℝ E F) (h₂ θ) i z).symm)
  · exact (jet_clm (ContinuousLinearMap.snd ℝ E F) (h₁ θ) i z).trans
      ((DFunLike.congr_fun (h'.eq i hi θ) z).trans
        (jet_clm (ContinuousLinearMap.snd ℝ E F) (h₂ θ) i z).symm)

theorem pi {ι : Type} [Fintype ι] {f g : Plane → ι → E}
    (h : ∀ j, ParallelJets u n (fun x => f x j) (fun x => g x j)) :
    ParallelJets u n f g := by
  have h₁ (θ : ℝ) : ContDiffAt ℝ ∞ f (u,θ) := contDiffAt_pi.mpr fun j => (h j).left θ
  have h₂ (θ : ℝ) : ContDiffAt ℝ ∞ g (u,θ) := contDiffAt_pi.mpr fun j => (h j).right θ
  refine ⟨h₁,h₂,fun i hi θ => ?_⟩
  apply ContinuousMultilinearMap.ext
  intro z
  funext j
  let L : (ι → E) →L[ℝ] E := ContinuousLinearMap.proj j
  exact (jet_clm L (h₁ θ) i z).trans
    ((DFunLike.congr_fun ((h j).eq i hi θ) z).trans (jet_clm L (h₂ θ) i z).symm)

theorem eval {ι : Type} [Fintype ι] {f g : Plane → ι → E}
    (h : ParallelJets u n f g) (j : ι) :
    ParallelJets u n (fun x => f x j) (fun x => g x j) :=
  h.comp (ContinuousLinearMap.proj j : (ι → E) →L[ℝ] E) (fun _ =>
    (ContinuousLinearMap.proj j : (ι → E) →L[ℝ] E).contDiff.contDiffAt)

theorem deriv (h : ParallelJets u (n+1) f g) :
    ParallelJets u n (fderiv ℝ f) (fderiv ℝ g) := by
  refine ⟨fun θ => (h.left θ).fderiv_right (by simp),
    fun θ => (h.right θ).fderiv_right (by simp),fun i hi θ => ?_⟩
  have he := h.eq _ (Nat.succ_le_succ hi) θ
  rw [iteratedFDeriv_succ_eq_comp_right,iteratedFDeriv_succ_eq_comp_right] at he
  exact (continuousMultilinearCurryRightEquiv' ℝ i Plane E).symm.injective he

theorem direction (h : ParallelJets u (n+1) f g) (v : Plane) :
    ParallelJets u n (fun x => fderiv ℝ f x v) (fun x => fderiv ℝ g x v) :=
  h.deriv.comp (ContinuousLinearMap.apply ℝ E v) (fun _ =>
    (ContinuousLinearMap.apply ℝ E v).contDiff.contDiffAt)

theorem radial (h : ParallelJets u (n+1) f g) :
    ParallelJets u n (du f) (du g) := h.direction (1,0)

theorem angular (h : ParallelJets u (n+1) f g) :
    ParallelJets u n (da f) (da g) := h.direction (0,1)

theorem add {f' g' : Plane → E} (h : ParallelJets u n f g) (h' : ParallelJets u n f' g') :
    ParallelJets u n (fun x => f x + f' x) (fun x => g x + g' x) :=
  (h.pair h').comp (fun x => x.1 + x.2) (fun _ => contDiffAt_fst.add contDiffAt_snd)

theorem constant (c : E) : ParallelJets u n (fun _ => c) (fun _ => c) :=
  ⟨fun _ => contDiffAt_const,fun _ => contDiffAt_const,fun _ _ _ => rfl⟩

section Scalar
variable {f g v w : Plane → ℝ}

theorem sub (h : ParallelJets u n f g) (h' : ParallelJets u n v w) :
    ParallelJets u n (fun x => f x - v x) (fun x => g x - w x) :=
  (h.pair h').comp (fun x => x.1 - x.2) (fun _ => contDiffAt_fst.sub contDiffAt_snd)

theorem mul (h : ParallelJets u n f g) (h' : ParallelJets u n v w) :
    ParallelJets u n (fun x => f x * v x) (fun x => g x * w x) :=
  (h.pair h').comp (fun x => x.1 * x.2) (fun _ => contDiffAt_fst.mul contDiffAt_snd)

theorem div (h : ParallelJets u n f g) (h' : ParallelJets u n v w)
    (hne : ∀ θ, v (u,θ) ≠ 0) :
    ParallelJets u n (fun x => f x / v x) (fun x => g x / w x) :=
  (h.pair h').comp (fun x => x.1 / x.2) (fun θ => contDiffAt_fst.div contDiffAt_snd (hne θ))

theorem exp (h : ParallelJets u n f g) :
    ParallelJets u n (fun x => Real.exp (f x)) (fun x => Real.exp (g x)) :=
  h.comp Real.exp (fun _ => contDiffAt_id.exp)

theorem neg (h : ParallelJets u n f g) :
    ParallelJets u n (fun x => -f x) (fun x => -g x) :=
  h.comp (fun x => -x) (fun _ => contDiffAt_id.neg)

open private first second primitive_derivative from Manuscript.Relative.PrimitiveBounds

theorem integral (h : ParallelJets u n f g) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ParallelJets u n (angularPrimitive f) (angularPrimitive g) := by
  induction n generalizing f g with
  | zero =>
    refine ⟨fun _ => (angularPrimitive_smooth hf).contDiffAt,
      fun _ => (angularPrimitive_smooth hg).contDiffAt,fun i hi θ => ?_⟩
    have he : angularPrimitive f (u,θ) = angularPrimitive g (u,θ) :=
      intervalIntegral.integral_congr fun t _ => h.value t
    rw [Nat.eq_zero_of_le_zero hi,iteratedFDeriv_zero_eq_comp,iteratedFDeriv_zero_eq_comp]
    simp only [Function.comp_apply,he]
  | succ n ih =>
    have hr := ih h.radial (du_smooth hf) (du_smooth hg)
    have ht := h.mono (Nat.le_succ n)
    have hd : ParallelJets u n (fderiv ℝ (angularPrimitive f))
        (fderiv ℝ (angularPrimitive g)) := by
      rw [primitive_derivative hf,primitive_derivative hg]
      exact (hr.comp first (fun _ => first.contDiff.contDiffAt)).add
        (ht.comp second (fun _ => second.contDiff.contDiffAt))
    refine ⟨fun _ => (angularPrimitive_smooth hf).contDiffAt,
      fun _ => (angularPrimitive_smooth hg).contDiffAt,fun i hi θ => ?_⟩
    cases i with
    | zero => exact (ih ht hf hg).eq 0 (Nat.zero_le _) θ
    | succ i =>
      rw [iteratedFDeriv_succ_eq_comp_right,iteratedFDeriv_succ_eq_comp_right]
      exact congrArg _ (hd.eq i (Nat.le_of_succ_le_succ hi) θ)

theorem solve (hq : ParallelJets u n v w) (h : ParallelJets u n f g)
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ParallelJets u n (angularSolve v f) (angularSolve w g) := by
  have hp := hq.integral hv hw
  have ha := (hp.exp.mul h).integral ((angularPrimitive_smooth hv).exp.mul hf)
    ((angularPrimitive_smooth hw).exp.mul hg)
  exact hp.neg.exp.mul ha

end Scalar
end ParallelJets
end Manuscript.Relative
