import HyperbolicSpace.Definitions
import HyperbolicSpace.Ribbon

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-!
Section 9. Undoing an angular change of variables on the coordinate plane.
The derivative bound alone gives a global smooth inverse. Degree one then
makes this inverse compatible with the angular period.
-/

noncomputable section
open scoped ContDiff Topology Real
open HyperbolicSpace.Annulus

namespace HyperbolicSpace.Ribbon

variable {Θ : Plane → ℝ}

/-- The lifted angular map on a fixed parallel. -/
theorem hasDerivAt_parallel (hΘ : ContDiff ℝ ∞ Θ) (u t : ℝ) :
    HasDerivAt (fun s => Θ (u, s)) (da Θ (u, t)) t :=
  (hΘ.differentiable (by simp) (u,t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t u).prodMk (hasDerivAt_id' t))

theorem strictMono_parallel (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p) (u : ℝ) :
    StrictMono (fun t => Θ (u, t)) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_parallel hΘ u)
    (fun t => lt_of_lt_of_le (by norm_num) (hD (u,t)))

/-- The lower derivative bound makes the image cover both ends of the real line.
For a prescribed y, it suffices to use the interval of radius 2 |y - Θ(u,0)|. -/
theorem surjective_parallel (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p) (u : ℝ) :
    Function.Surjective (fun t => Θ (u, t)) := by
  let f := fun t : ℝ => Θ (u,t)
  have hd : ∀ t : ℝ, HasDerivAt f (da Θ (u,t)) t := hasDerivAt_parallel hΘ u
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hm : Monotone (fun t : ℝ => f t - (1/2) * t) := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun t => da Θ (u,t) - (1/2) * 1)
    · exact fun t => (hd t).sub ((hasDerivAt_id' t).const_mul (1/2))
    · intro t
      simpa using sub_nonneg.mpr (hD (u,t))
  intro y
  let R := 2 * |y - f 0|
  have hR : 0 ≤ R := by unfold R; positivity
  have hlo := hm (neg_nonpos.mpr hR)
  have hhi := hm hR
  have hy : y ∈ Set.Icc (f (-R)) (f R) := by
    dsimp only [R] at *
    constructor
    · linarith [neg_le_abs (y - f 0)]
    · linarith [le_abs_self (y - f 0)]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (neg_le_self hR) hc.continuousOn hy
  exact ⟨x, hx⟩

theorem shear_bijective (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p) :
    Function.Bijective (shear Θ) := by
  constructor
  · rintro ⟨u,t⟩ ⟨u',t'⟩ he
    obtain ⟨rfl, ht⟩ := Prod.mk.inj he
    exact Prod.ext rfl ((strictMono_parallel hΘ hD u).injective ht)
  · rintro ⟨u,t⟩
    obtain ⟨s, hs⟩ := surjective_parallel hΘ hD u t
    exact ⟨(u,s), Prod.ext rfl hs⟩

theorem unshear_shear (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p) (p : Plane) :
    unshear Θ (shear Θ p) = p :=
  Function.leftInverse_invFun (shear_bijective hΘ hD).1 p

theorem shear_unshear (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p) (p : Plane) :
    shear Θ (unshear Θ p) = p :=
  Function.rightInverse_invFun (shear_bijective hΘ hD).2 p

theorem unshear_fst (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p) (p : Plane) :
    (unshear Θ p).1 = p.1 := by
  have he := congrArg Prod.fst (shear_unshear hΘ hD p)
  exact he

theorem theta_unshear (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p) (p : Plane) :
    Θ (unshear Θ p) = p.2 := congrArg Prod.snd (shear_unshear hΘ hD p)

theorem unshear_fixed (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p)
    {p : Plane} (hp : Θ p = p.2) : unshear Θ p = p := by
  have he : shear Θ p = p := Prod.ext rfl hp
  exact (congrArg (unshear Θ) he.symm).trans (unshear_shear hΘ hD p)

theorem unshear_on_parallel (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p)
    {u : ℝ} (hu : ∀ t : ℝ, Θ (u,t) = t) (t : ℝ) : unshear Θ (u,t) = (u,t) :=
  unshear_fixed hΘ hD (hu t)

/-- The inverse inherits every symmetry commuting with the shear. -/
theorem unshear_commutes (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p)
    {A : Plane → Plane} (ha : ∀ p, shear Θ (A p) = A (shear Θ p)) (p : Plane) :
    unshear Θ (A p) = A (unshear Θ p) := by
  apply (shear_bijective hΘ hD).1
  rw [shear_unshear hΘ hD, ha, shear_unshear hΘ hD]

theorem unshear_shift (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p)
    (hperiod : ∀ u t, Θ (u,t + 2 * π) = Θ (u,t) + 2 * π) (u t : ℝ) :
    unshear Θ (u,t + 2 * π) = (u,(unshear Θ (u,t)).2 + 2 * π) := by
  have hs := unshear_commutes hΘ hD (A := fun x => (x.1,x.2 + 2 * π))
    (fun x => Prod.ext rfl (hperiod x.1 x.2)) (u,t)
  simpa only [unshear_fst hΘ hD] using hs

theorem unshear_neg (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p)
    (hodd : ∀ u t, Θ (u,-t) = -Θ (u,t)) (u t : ℝ) :
    unshear Θ (u,-t) = (u,-(unshear Θ (u,t)).2) := by
  have hs := unshear_commutes hΘ hD (A := fun x => (x.1,-x.2))
    (fun x => Prod.ext rfl (hodd x.1 x.2)) (u,t)
  simpa only [unshear_fst hΘ hD] using hs

theorem unshear_radial_shift (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p)
    {c : ℝ} (hperiod : ∀ u t, Θ (u + c,t) = Θ (u,t)) (u t : ℝ) :
    unshear Θ (u + c,t) = (u + c,(unshear Θ (u,t)).2) := by
  have hs := unshear_commutes hΘ hD (A := fun x => (x.1 + c,x.2))
    (fun x => Prod.ext rfl (hperiod x.1 x.2)) (u,t)
  simpa only [unshear_fst hΘ hD] using hs

theorem periodic_comp_unshear {E : Type} {J : Plane → E}
    (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p)
    (hperiod : ∀ u t, Θ (u,t + 2 * π) = Θ (u,t) + 2 * π)
    (hJ : ∀ u, Function.Periodic (fun t => J (u,t)) (2 * π)) (u : ℝ) :
    Function.Periodic (fun t => (J ∘ unshear Θ) (u,t)) (2 * π) := by
  intro t
  simp only [Function.comp_apply, unshear_shift hΘ hD hperiod]
  exact (hJ u (unshear Θ (u,t)).2).trans
    (congrArg J (Prod.ext (unshear_fst hΘ hD (u,t)).symm rfl))

theorem contDiff_shear (hΘ : ContDiff ℝ ∞ Θ) : ContDiff ℝ ∞ (shear Θ) :=
  contDiff_fst.prodMk hΘ

theorem fderiv_shear (hΘ : ContDiff ℝ ∞ Θ) (p v : Plane) :
    fderiv ℝ (shear Θ) p v = (v.1, fderiv ℝ Θ p v) := by
  have hd := hasFDerivAt_fst.prodMk (hΘ.differentiable (by simp) p).hasFDerivAt
  unfold shear
  rw [hd.fderiv]
  rfl

theorem fderiv_shear_injective (hΘ : ContDiff ℝ ∞ Θ) {p : Plane} (hD : da Θ p ≠ 0) :
    Function.Injective (fderiv ℝ (shear Θ) p) := by
  intro v w he
  rw [fderiv_shear hΘ, fderiv_shear hΘ] at he
  obtain ⟨h1, h2⟩ := Prod.mk.inj he
  rw [fderiv_decompose, fderiv_decompose Θ p w, h1, add_right_inj,
    smul_eq_mul, smul_eq_mul] at h2
  exact Prod.ext h1 (mul_right_cancel₀ hD h2)

/-- At each image point the global inverse agrees locally with the smooth
inverse from the inverse function theorem. -/
theorem contDiff_unshear (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p) :
    ContDiff ℝ ∞ (unshear Θ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  obtain ⟨q,rfl⟩ := (shear_bijective hΘ hD).2 p
  have hs : ContDiffAt ℝ ∞ (shear Θ) q := (contDiff_shear hΘ).contDiffAt
  let L := (fderiv ℝ (shear Θ) q).toLinearMap
  have hi : Function.Injective L :=
    fderiv_shear_injective hΘ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hD q)).ne'
  let e : Plane ≃L[ℝ] Plane :=
    (LinearEquiv.ofBijective L ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt (shear Θ) (e : Plane →L[ℝ] Plane) q :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  have hn : 1 ≤ (∞ : WithTop ℕ∞) := by simp
  apply (hs.to_localInverse hd hn).congr_of_eventuallyEq
  exact (hs.hasStrictFDerivAt' hd hn).localInverse_unique (g := unshear Θ)
    (Filter.Eventually.of_forall (unshear_shear hΘ hD))

/-- The two components of the derivative identity for shear ∘ unshear. -/
theorem fderiv_unshear (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p)
    (p v : Plane) :
    (fderiv ℝ (unshear Θ) p v).1 = v.1 ∧
    fderiv ℝ Θ (unshear Θ p) (fderiv ℝ (unshear Θ) p v) = v.2 := by
  have hs := (contDiff_shear hΘ).differentiable (by simp) (unshear Θ p)
  have hi := (contDiff_unshear hΘ hD).differentiable (by simp) p
  have he : shear Θ ∘ unshear Θ = id := funext (shear_unshear hΘ hD)
  have hd := fderiv_comp p hs hi
  rw [he, fderiv_id] at hd
  have hv : fderiv ℝ (shear Θ) (unshear Θ p) (fderiv ℝ (unshear Θ) p v) = v :=
    DFunLike.congr_fun hd.symm v
  rw [fderiv_shear hΘ] at hv
  have hv₁ := congrArg Prod.fst hv
  exact ⟨hv₁, congrArg Prod.snd hv⟩

section Metric

variable {J : Surface} {a b : ℝ → ℝ}

/-- On an arbitrary set of parallels, only regularity of J at the relevant
points is needed. All derivatives here are ordinary ambient derivatives. -/
theorem metric_unshear_on_of_differentiableAt
    (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p) {s : Set ℝ}
    (hJ : ∀ p : Plane, p.1 ∈ s → DifferentiableAt ℝ J p)
    (hm : ∀ p : Plane, p.1 ∈ s → ∀ v w : Plane,
      fderiv ℝ J p v ⬝ᵥ fderiv ℝ J p w =
        a p.1 * v.1 * w.1 + b p.1 * fderiv ℝ Θ p v * fderiv ℝ Θ p w)
    (p : Plane) (hp : p.1 ∈ s) (v w : Plane) :
    fderiv ℝ (J ∘ unshear Θ) p v ⬝ᵥ fderiv ℝ (J ∘ unshear Θ) p w =
      a p.1 * v.1 * w.1 + b p.1 * v.2 * w.2 := by
  have hq : (unshear Θ p).1 ∈ s := by rw [unshear_fst hΘ hD]; exact hp
  have hi := (contDiff_unshear hΘ hD).differentiable (by simp) p
  rw [fderiv_comp p (hJ _ hq) hi, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hm _ hq, unshear_fst hΘ hD,
    (fderiv_unshear hΘ hD p v).1, (fderiv_unshear hΘ hD p w).1,
    (fderiv_unshear hΘ hD p v).2, (fderiv_unshear hΘ hD p w).2]

theorem metric_unshear_on (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p)
    (hJ : ContDiff ℝ ∞ J) {s : Set ℝ}
    (hm : ∀ p : Plane, p.1 ∈ s → ∀ v w : Plane,
      fderiv ℝ J p v ⬝ᵥ fderiv ℝ J p w =
        a p.1 * v.1 * w.1 + b p.1 * fderiv ℝ Θ p v * fderiv ℝ Θ p w)
    (p : Plane) (hp : p.1 ∈ s) (v w : Plane) :
    fderiv ℝ (J ∘ unshear Θ) p v ⬝ᵥ fderiv ℝ (J ∘ unshear Θ) p w =
      a p.1 * v.1 * w.1 + b p.1 * v.2 * w.2 :=
  metric_unshear_on_of_differentiableAt hΘ hD
    (fun q _ => hJ.differentiable (by simp) q) hm p hp v w

/-- The warped metric is diagonal after the angular reparametrization. -/
theorem metric_unshear (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p)
    (hJ : ContDiff ℝ ∞ J)
    (hm : ∀ p v w : Plane, fderiv ℝ J p v ⬝ᵥ fderiv ℝ J p w =
        a p.1 * v.1 * w.1 + b p.1 * fderiv ℝ Θ p v * fderiv ℝ Θ p w)
    (p v w : Plane) :
    fderiv ℝ (J ∘ unshear Θ) p v ⬝ᵥ fderiv ℝ (J ∘ unshear Θ) p w =
      a p.1 * v.1 * w.1 + b p.1 * v.2 * w.2 :=
  metric_unshear_on hΘ hD hJ (s := Set.univ) (fun q _ => hm q) p (Set.mem_univ _) v w

end Metric

/-- In particular the metric of each bent reference is the flat product
metric in (u,θ) after undoing the shear. -/
theorem unsheared_reference_metric {δ l : ℝ} (hδ : 0 < δ)
    (hD : ∀ p, 1 / 2 ≤ jac δ l p) (p v w : Plane) :
    fderiv ℝ (reference δ l ∘ unshear (theta δ l)) p v ⬝ᵥ
      fderiv ℝ (reference δ l ∘ unshear (theta δ l)) p w =
        v.1 * w.1 + v.2 * w.2 := by
  have ha : ∀ q, 1 / 2 ≤ da (theta δ l) q := by
    intro q
    rw [da_theta]
    exact hD q
  simpa only [one_mul] using metric_unshear (a := fun _ => 1) (b := fun _ => 1)
    (contDiff_theta δ l) ha (contDiff_reference δ l)
    (fun q x y => by simpa only [one_mul] using reference_metric hδ l q x y) p v w

end HyperbolicSpace.Ribbon
