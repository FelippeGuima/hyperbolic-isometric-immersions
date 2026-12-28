import HyperbolicPlane.AngularSliceData

/-! Continuity of the angular jets of (5.10) on a compact family of smooth parameter germs. -/
noncomputable section
open Set
open scoped ContDiff
namespace HyperbolicPlane.Profiles

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def angularPartial (f : P × ℝ → ℝ) (x : P × ℝ) : ℝ := fderiv ℝ f x (0,1)

private theorem angularPartial_regular {f : P × ℝ → ℝ} {p : P × ℝ} (hf : ContDiffAt ℝ ∞ f p) :
    ContDiffAt ℝ ∞ (angularPartial f) p := (hf.fderiv_right (by simp)).clm_apply contDiffAt_const

private theorem angularIter_regular {f : P × ℝ → ℝ} {p : P × ℝ} (hf : ContDiffAt ℝ ∞ f p) (j : ℕ) :
    ContDiffAt ℝ ∞ (angularPartial^[j] f) p := by
  induction j with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact angularPartial_regular ih

theorem angularIter_eq_slice (f : P × ℝ → ℝ) (q : P) (hf : ∀ z, ContDiffAt ℝ ∞ f (q,z)) (j : ℕ) :
    iteratedDeriv j (fun z => f (q,z)) = fun z => (angularPartial^[j] f) (q,z) := by
  induction j with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext z
    rw [Function.iterate_succ_apply']
    have hd := ((angularIter_regular (hf z) n).differentiableAt (by simp)).hasFDerivAt
    exact (hd.comp_hasDerivAt z ((hasDerivAt_const z q).prodMk (hasDerivAt_id z))).deriv

/-- Every fixed angular derivative of the leading curl varies continuously with the
slice data and the evaluation angle. The parameter space can include boundary points. -/
theorem leadingCurl_jet_continuous {S : Type*} [TopologicalSpace S] (Q : S → P) (θ : S → ℝ)
    (hQ : Continuous Q) (hθ : Continuous θ) (b u : P × ℝ → ℝ) (κ : P → ℝ)
    (hb : ∀ s z, ContDiffAt ℝ ∞ b (Q s,z)) (hu : ∀ s z, ContDiffAt ℝ ∞ u (Q s,z))
    (hk : ∀ s, ContDiffAt ℝ ∞ κ (Q s)) (j : ℕ) :
    Continuous (fun s => iteratedDeriv j (leadingAngularCurl (fun z => b (Q s,z)) (fun z => u (Q s,z)) (κ (Q s))) (θ s)) := by
  let B := angularPartial b
  let U := angularPartial u
  let BB := angularPartial B
  let T := fun p : P × ℝ => b p*(2*(B p)^2-b p*BB p)+κ p.1*(b p)^2*(b p*U p-u p*B p)
  have hT (s : S) (z : ℝ) : ContDiffAt ℝ ∞ T (Q s,z) := by
    have h₁ := hb s z
    have h₂ := hu s z
    have h₃ : ContDiffAt ℝ ∞ B (Q s,z) := angularPartial_regular h₁
    have h₄ : ContDiffAt ℝ ∞ BB (Q s,z) := angularPartial_regular h₃
    have h₅ : ContDiffAt ℝ ∞ U (Q s,z) := angularPartial_regular h₂
    have h₆ : ContDiffAt ℝ ∞ (fun p : P × ℝ => κ p.1) (Q s,z) := (hk s).comp (Q s,z) contDiffAt_fst
    dsimp only [T]; fun_prop
  have he (s : S) : leadingAngularCurl (fun z => b (Q s,z)) (fun z => u (Q s,z)) (κ (Q s)) =
      fun z => T (Q s,z) := by
    funext z
    have hb₁ := congrFun (angularIter_eq_slice b (Q s) (hb s) 1) z
    have hb₂ := congrFun (angularIter_eq_slice b (Q s) (hb s) 2) z
    have hu₁ := congrFun (angularIter_eq_slice u (Q s) (hu s) 1) z
    rw [iteratedDeriv_one] at hb₁ hu₁
    rw [show 2=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one] at hb₂
    change deriv (fun z => b (Q s,z)) z = B (Q s,z) at hb₁
    change deriv (deriv (fun z => b (Q s,z))) z = BB (Q s,z) at hb₂
    change deriv (fun z => u (Q s,z)) z = U (Q s,z) at hu₁
    simp only [leadingAngularCurl,T,hb₁,hb₂,hu₁]
  have hh (s : S) : iteratedDeriv j (leadingAngularCurl (fun z => b (Q s,z)) (fun z => u (Q s,z)) (κ (Q s))) (θ s)
      = (angularPartial^[j] T) (Q s,θ s) := by
    rw [he s,angularIter_eq_slice T (Q s) (hT s) j]
  simp only [hh]
  exact continuous_iff_continuousAt.mpr fun s =>
    (angularIter_regular (hT s (θ s)) j).continuousAt.comp (f := fun x => (Q x,θ x)) ((hQ.prodMk hθ).continuousAt)

end HyperbolicPlane.Profiles
