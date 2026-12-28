import HyperbolicSpace.Definitions

/-!
The compactness argument of §11, applied after two full cycles. At this
stage both the cyclic permutation and the reflections have disappeared.
The map in the target changes by a translation on each chosen neighbourhood.
-/

noncomputable section
open scoped ContDiff Topology

namespace HyperbolicSpace

variable {r : ℕ}

/-- A frame-preserving isometry in horospherical coordinates. -/
def shift (c : ℝ) (b : Fin r → ℝ) (p : Point r) : Point r :=
  (p.1 + c, Real.exp (-c) • p.2 + b)

theorem contDiff_basisVector (i : Axis r) :
    ContDiff ℝ ∞ (fun p : Point r => basisVector p i) := by
  cases i with
  | none => exact contDiff_const
  | some a =>
    simp only [basisVector]
    refine contDiff_const.prodMk (contDiff_pi.mpr ?_)
    intro j
    by_cases h : a = j
    · simp only [if_pos h]
      exact Real.contDiff_exp.comp contDiff_fst.neg
    · simp only [if_neg h]
      exact contDiff_const

variable {F : Point r → Target r}

theorem contDiff_velocity (hs : ContDiff ℝ ∞ F) (i : Axis r) :
    ContDiff ℝ ∞ (fun p => velocity F p i) :=
  (hs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_basisVector i)

theorem contDiff_normalPart (hs : ContDiff ℝ ∞ F) {V : Point r → Target r}
    (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (fun p => normalPart F p (V p)) := by
  unfold normalPart
  refine hV.sub <| ContDiff.sum fun i _ => ?_
  exact (hV.inner ℝ (contDiff_velocity hs i)).smul (contDiff_velocity hs i)

/-- Smoothness of each component, including the undifferentiated second form. -/
theorem contDiff_formJet (hs : ContDiff ℝ ∞ F) (j : ℕ) (I : Fin (j + 2) → Axis r) :
    ContDiff ℝ ∞ (formJet F j I) := by
  induction j with
  | zero =>
    exact contDiff_normalPart hs
      (contDiff_velocity (contDiff_velocity hs (I 1)) (I 0))
  | succ j ih =>
    simp only [formJet]
    refine (contDiff_normalPart hs (contDiff_velocity (ih (Fin.tail I)) (I 0))).sub ?_
    exact ContDiff.sum fun a _ => ContDiff.sum fun b _ => contDiff_const.smul (ih _)

theorem hasFDerivAt_shift (c : ℝ) (b : Fin r → ℝ) (p : Point r) :
    HasFDerivAt (shift c b)
      ((ContinuousLinearMap.fst ℝ ℝ (Fin r → ℝ)).prod
        (Real.exp (-c) • ContinuousLinearMap.snd ℝ ℝ (Fin r → ℝ))) p :=
  (hasFDerivAt_fst.add_const c).prodMk
    ((hasFDerivAt_snd.const_smul (Real.exp (-c))).add_const b)

theorem shift_basisVector (c : ℝ) (b : Fin r → ℝ) (p : Point r) (i : Axis r) :
    fderiv ℝ (shift c b) p (basisVector p i) = basisVector (shift c b p) i := by
  rw [(hasFDerivAt_shift c b p).fderiv]
  cases i with
  | none => simp [basisVector]
  | some a =>
    ext j
    · simp [basisVector]
    · by_cases h : a = j <;> simp [basisVector, h, shift, Real.exp_add, mul_comm]

variable {p : Point r} {c : ℝ} {b : Fin r → ℝ} {v : Target r}

/-- Local equality up to a constant in the target yields equality of the
frame derivatives. We use this also for components of higher derivatives. -/
theorem velocity_shift (hs : ContDiff ℝ ∞ F)
    (h : ∀ᶠ q in 𝓝 p, F q = F (shift c b q) + v) (i : Axis r) :
    velocity F p i = velocity F (shift c b p) i := by
  have hd := (hs.differentiable (by simp) (shift c b p)).hasFDerivAt
  have hcomp := (hd.comp p (hasFDerivAt_shift c b p)).add_const v
  have he : F =ᶠ[𝓝 p] (fun q => F (shift c b q) + v) := h
  unfold velocity
  rw [(hcomp.congr_of_eventuallyEq he).fderiv, ContinuousLinearMap.comp_apply,
    ← (hasFDerivAt_shift c b p).fderiv, shift_basisVector]

theorem normalPart_shift (hs : ContDiff ℝ ∞ F)
    (h : ∀ᶠ q in 𝓝 p, F q = F (shift c b q) + v) (w : Target r) :
    normalPart F p w = normalPart F (shift c b p) w := by
  simp only [normalPart, velocity_shift hs h]

/-- Each derivative transforms component by component. The connection
coefficients are constant in this frame, so the slot corrections agree. -/
theorem formJet_shift (hs : ContDiff ℝ ∞ F)
    (h : ∀ᶠ q in 𝓝 p, F q = F (shift c b q) + v)
    (j : ℕ) (I : Fin (j + 2) → Axis r) :
    formJet F j I p = formJet F j I (shift c b p) := by
  induction j generalizing p with
  | zero =>
    have hV : ∀ᶠ q in 𝓝 p, velocity F q (I 1) = velocity F (shift c b q) (I 1) + 0 :=
      h.eventually_nhds.mono fun _ hq => (velocity_shift hs hq (I 1)).trans (add_zero _).symm
    simp only [formJet, secondForm, normalPart_shift hs h]
    exact congrArg (normalPart F (shift c b p))
      (velocity_shift (contDiff_velocity hs (I 1)) hV (I 0))
  | succ j ih =>
    let J : Fin (j + 2) → Axis r := Fin.tail I
    have hJ : ∀ᶠ q in 𝓝 p, formJet F j J q = formJet F j J (shift c b q) + 0 :=
      h.eventually_nhds.mono fun _ hq => (ih hq J).trans (add_zero _).symm
    simp only [formJet, nabla, normalPart_shift hs h, ih h]
    exact congrArg (fun w => normalPart F (shift c b p) w - _)
      (velocity_shift (contDiff_formJet hs j J) hJ (I 0))

/-- Compactness supplies one bound at each order. The shift that moves a
point into K may depend on that point, and the identity need only hold locally. -/
theorem boundedForm_of_compact (F : Point r → Target r) (hs : ContDiff ℝ ∞ F)
    (K : Set (Point r)) (hK : IsCompact K)
    (h : ∀ p : Point r, ∃ (c : ℝ) (b : Fin r → ℝ) (v : Target r),
      shift c b p ∈ K ∧ ∀ᶠ q in 𝓝 p, F q = F (shift c b q) + v) : BoundedForm F := by
  intro j
  have hc : Continuous (fun p => ∑ I : Fin (j + 2) → Axis r, ‖formJet F j I p‖ ^ 2) :=
    continuous_finset_sum _ fun I _ => (contDiff_formJet hs j I).continuous.norm.pow 2
  obtain ⟨C, hC⟩ := hK.bddAbove_image hc.continuousOn
  refine ⟨C, fun p => ?_⟩
  obtain ⟨c, b, v, hp, eq⟩ := h p
  simp only [formJet_shift hs eq]
  exact hC (Set.mem_image_of_mem _ hp)

end HyperbolicSpace
