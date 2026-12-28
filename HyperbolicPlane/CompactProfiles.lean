import HyperbolicSpace.Definitions
import HyperbolicPlane.ProfileGrowth
import HyperbolicPlane.ProfileRegularity

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Compact-parameter control of all two-variable derivatives in §3.1. -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles
open CollarRecursion

variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem BoundedJetsOn.of_profile {f : Cell → Plane → E} {S : Cell → Set Plane}
    (H : ProfileGrowth 0 f) (hs : ∀ c p, p ∈ S c → belongs c p.1) : BoundedJetsOn S f := by
  refine ⟨H.smooth,fun w => ?_⟩
  obtain ⟨B,_,hB⟩ := H.jets w
  exact ⟨B,fun c p hp => by simpa using hB c p (hs c p hp)⟩

theorem BoundedJetsOn.derivAxis {f : Cell → Plane → E} {S : Cell → Set Plane}
    (H : BoundedJetsOn S f) (i : Fin 2) : BoundedJetsOn S (fun c => partialD i (f c)) :=
  ⟨fun c => ((H.smooth c).fderiv_right (by simp)).clm_apply contDiff_const,fun w => H.jets (i::w)⟩

private theorem ordered_pair (w : List (Fin 2)) {f : Plane → E} {g : Plane → D}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    orderedJet w (fun p => (f p,g p)) = fun p => (orderedJet w f p,orderedJet w g p) := by
  induction w generalizing f g with
  | nil => rfl
  | cons i w ih =>
    have he : partialD i (fun p => (f p,g p)) = fun p => (partialD i f p, partialD i g p) := by
      funext p
      exact congrArg (fun A : Plane →L[ℝ] E × D => A (if i=0 then (1,0) else (0,1)))
        ((((hf.differentiable (by simp) p).hasFDerivAt).prodMk
          ((hg.differentiable (by simp) p).hasFDerivAt)).fderiv)
    rw [orderedJet,he]
    exact ih (f := partialD i f) (g := partialD i g)
      ((hf.fderiv_right (by simp)).clm_apply contDiff_const)
      ((hg.fderiv_right (by simp)).clm_apply contDiff_const)

theorem BoundedJetsOn.prodMk {S : Cell → Set Plane} {f : Cell → Plane → E} {g : Cell → Plane → D}
    (hf : BoundedJetsOn S f) (hg : BoundedJetsOn S g) :
    BoundedJetsOn S (fun c p => (f c p,g c p)) := by
  refine ⟨fun c => (hf.smooth c).prodMk (hg.smooth c),fun w => ?_⟩
  obtain ⟨A,ha⟩ := hf.jets w
  obtain ⟨B,hb⟩ := hg.jets w
  exact ⟨max A B,fun c p hp => by
    rw [ordered_pair w (hf.smooth c) (hg.smooth c),Prod.norm_def]
    exact max_le_max (ha c p hp) (hb c p hp)⟩

private theorem bounded_observation (S : Cell → Set Plane) (w : List (Fin 2)) :
    ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
      (b : Cell → Plane → P) (F : P → E) (K : Set P), IsCompact K →
      BoundedJetsOn S b → (∀ c p, p ∈ S c → b c p ∈ K) →
      (∀ x ∈ K, ContDiffAt ℝ ∞ F x) → (∀ c p, ContDiffAt ℝ ∞ F (b c p)) →
      ∃ B : ℝ, ∀ c p, p ∈ S c → ‖orderedJet w (fun q => F (b c q)) p‖ ≤ B := by
  induction w with
  | nil =>
    intro P _ _ _ b F K hK _ hmem hF _
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (fun x hx => (hF x hx).continuousAt.continuousWithinAt)
    exact ⟨B,fun c p hp => hB _ (hmem c p hp)⟩
  | cons i w ih =>
    intro P _ _ _ b F K hK hb hmem hF hglobal
    let b' := fun c p => (b c p,partialD i (b c) p)
    let F' := fun x : P × P => fderiv ℝ F x.1 x.2
    obtain ⟨D,hd⟩ := (hb.derivAxis i).jets []
    let K' := K ×ˢ Metric.closedBall (0 : P) D
    have hs (x : P × P) (hx : ContDiffAt ℝ ∞ F x.1) : ContDiffAt ℝ ∞ F' x :=
      ((hx.fderiv_right (by simp)).comp x contDiffAt_fst).clm_apply contDiffAt_snd
    have he (c : Cell) : partialD i (fun q => F (b c q)) = fun q => F' (b' c q) := by
      funext p
      exact congrArg (fun T : Plane →L[ℝ] E => T (if i=0 then (1,0) else (0,1)))
        (((hglobal c p).differentiableAt (by simp)).hasFDerivAt.comp p
          ((hb.smooth c).differentiable (by simp) p).hasFDerivAt).fderiv
    simp only [orderedJet,he]
    exact ih b' F' K' (hK.prod (isCompact_closedBall _ _)) (hb.prodMk (hb.derivAxis i))
      (fun c p hp => ⟨hmem c p hp,Metric.mem_closedBall.mpr (by simpa using hd c p hp)⟩)
      (fun x hx => hs x (hF x.1 hx.1)) (fun c p => hs _ (hglobal c p))

/-- A smooth observation of bounded jets in a compact set has bounded jets of every
order, including at boundary points where its ambient germ is smooth. -/
theorem BoundedJetsOn.compact_comp [ProperSpace D] {S : Cell → Set Plane} {b : Cell → Plane → D}
    (hb : BoundedJetsOn S b) {F : D → E} {K : Set D} (hK : IsCompact K)
    (hmem : ∀ c p, p ∈ S c → b c p ∈ K) (hF : ∀ x ∈ K, ContDiffAt ℝ ∞ F x)
    (hglobal : ∀ c p, ContDiffAt ℝ ∞ F (b c p)) : BoundedJetsOn S (fun c p => F (b c p)) :=
  ⟨fun c => contDiff_iff_contDiffAt.mpr fun p => (hglobal c p).comp p (hb.smooth c).contDiffAt,
    fun w => bounded_observation S w b F K hK hb hmem hF hglobal⟩

def cellPeriod (c : Cell) : Set Plane :=
  {p | belongs c p.1 ∧ p.2 ∈ Set.Icc 0 (2*Real.pi)}

/-- Uniform bounds on one period suffice for every angular coordinate and every derivative. -/
theorem profileGrowth_of_period {f : Cell → Plane → E} (hf : BoundedJetsOn cellPeriod f)
    (hp : ∀ c t, Function.Periodic (fun θ => f c (t,θ)) (2*Real.pi)) : ProfileGrowth 0 f := by
  refine ⟨hf.smooth,fun w => ?_⟩
  have hs (c : Cell) (v : List (Fin 2)) {g : Plane → E} (hg : SmoothProfile g) : SmoothProfile (orderedJet v g) := by
    induction v generalizing g with
    | nil => exact hg
    | cons i v ih => exact ih (hg.partial i)
  obtain ⟨B,hB⟩ := hf.jets w
  refine ⟨max B 1,zero_lt_one.trans_le (le_max_right ..),fun c p hc => ?_⟩
  have hper := (hs c w ⟨hf.smooth c,hp c⟩).periodic p.1
  obtain ⟨u,hu,he⟩ := hper.exists_mem_Ico₀ (by positivity) p.2
  have hb := hB c (p.1,u) ⟨hc,hu.1,hu.2.le⟩
  simpa only [zpow_zero,mul_one] using (show ‖orderedJet w (f c) p‖ ≤ max B 1 by
    exact (congrArg norm he).trans_le (hb.trans (le_max_left ..)))

end HyperbolicPlane.Profiles
