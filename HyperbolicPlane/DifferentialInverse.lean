import HyperbolicSpace.Definitions
import HyperbolicPlane.Profiles

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The scalar compatibility operator and its local right inverse in §5.3. -/

noncomputable section
open scoped ContDiff BigOperators
namespace HyperbolicPlane.DifferentialInverse

abbrev Column := Scalar × Scalar
abbrev SmoothAt (f : Scalar) (p : Plane) := ContDiffAt ℝ ∞ f p

theorem smooth_partial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} {p : Plane} (hf : ContDiffAt ℝ ∞ f p) (i : Fin 2) :
    ContDiffAt ℝ ∞ (partialD i f) p :=
  (hf.fderiv_right (by simp)).clm_apply contDiffAt_const

private theorem diff {f : Scalar} {p : Plane} (hf : SmoothAt f p) : DifferentiableAt ℝ f p :=
  hf.differentiableAt (by simp)

private theorem partial_add (i : Fin 2) {f g : Scalar} {p : Plane}
    (hf : SmoothAt f p) (hg : SmoothAt g p) :
    partialD i (f + g) p = partialD i f p + partialD i g p := by
  simp [partialD, fderiv_add (diff hf) (diff hg)]

private theorem partial_sub (i : Fin 2) {f g : Scalar} {p : Plane}
    (hf : SmoothAt f p) (hg : SmoothAt g p) :
    partialD i (f - g) p = partialD i f p - partialD i g p := by
  simp [partialD, fderiv_sub (diff hf) (diff hg)]

private theorem partial_neg (i : Fin 2) (f : Scalar) (p : Plane) :
    partialD i (-f) p = -partialD i f p := by simp [partialD, fderiv_neg]

private theorem partial_mul (i : Fin 2) {f g : Scalar} {p : Plane}
    (hf : SmoothAt f p) (hg : SmoothAt g p) :
    partialD i (f * g) p = f p * partialD i g p + g p * partialD i f p := by
  simp [partialD, fderiv_mul (diff hf) (diff hg)]

/-- Equality of the actual mixed coordinate derivatives at a smooth point. -/
theorem partial_commute {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} {p : Plane} (hf : ContDiffAt ℝ ∞ f p) (i j : Fin 2) :
    partialD i (partialD j f) p = partialD j (partialD i f) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hSym := hf.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)
  unfold partialD
  simp only [fderiv_clm_apply hd (differentiableAt_const _), fderiv_const_apply, ContinuousLinearMap.comp_zero,
    zero_add, ContinuousLinearMap.flip_apply]
  exact hSym _ _

/-- Pᵢ = ∂ᵢ + αᵢ on scalar inputs. -/
def covariant (α : Fin 2 → Scalar) (i : Fin 2) (f : Scalar) : Scalar :=
  partialD i f + α i * f

def divergence (α : Fin 2 → Scalar) (v : Column) : Scalar :=
  covariant α 0 v.1 + covariant α 1 v.2

private theorem smooth_covariant {α : Fin 2 → Scalar} {f : Scalar} {p : Plane}
    (hα : ∀ i, SmoothAt (α i) p) (hf : SmoothAt f p) (i : Fin 2) :
    SmoothAt (covariant α i f) p :=
  (smooth_partial hf i).add ((hα i).mul hf)

/-- The commutator of the two scalar first-order operators is multiplication by the curl. -/
theorem covariant_commutator {α : Fin 2 → Scalar} {f : Scalar} {p : Plane}
    (hα : ∀ i, SmoothAt (α i) p) (hf : SmoothAt f p) :
    covariant α 0 (covariant α 1 f) p - covariant α 1 (covariant α 0 f) p =
      (partialD 0 (α 1) p - partialD 1 (α 0) p) * f p := by
  simp only [covariant, Pi.add_apply, Pi.mul_apply]
  rw [partial_add (g := α 1 * f) 0 (smooth_partial hf 1) ((hα 1).mul hf),
    partial_add (g := α 0 * f) 1 (smooth_partial hf 0) ((hα 0).mul hf),
    partial_mul 0 (hα 1) hf, partial_mul 1 (hα 0) hf, partial_commute hf 0 1]
  ring

private theorem smooth_angularJet {T : Scalar} {p : Plane} (hT : SmoothAt T p) (j : ℕ) :
    SmoothAt (angularJet T j) p := by
  induction j with
  | zero => exact hT
  | succ j ih => exact smooth_partial ih 1

/-- The columns Rⱼ in (5.13). Products and subtraction act on ordinary scalar functions. -/
def column (α : Fin 2 → Scalar) (d T : Scalar) : ℕ → Scalar → Column
  | 0, h => (covariant α 1 (d ^ 2 * h), -covariant α 0 (d ^ 2 * h))
  | j + 1, h =>
    let prev := column α d T j (covariant α 1 h)
    (-prev.1, angularJet T j * h - prev.2)

private theorem smooth_column {α : Fin 2 → Scalar} {d T : Scalar} {p : Plane}
    (hα : ∀ i, SmoothAt (α i) p) (hd : SmoothAt d p) (hT : SmoothAt T p) (j : ℕ)
    {h : Scalar} (hh : SmoothAt h p) :
    SmoothAt (column α d T j h).1 p ∧ SmoothAt (column α d T j h).2 p := by
  induction j generalizing h with
  | zero => exact ⟨smooth_covariant hα ((hd.pow 2).mul hh) 1,
      (smooth_covariant hα ((hd.pow 2).mul hh) 0).neg⟩
  | succ j ih =>
    obtain ⟨h₁, h₂⟩ := ih (smooth_covariant hα hh 1)
    exact ⟨h₁.neg, ((smooth_angularJet hT j).mul hh).sub h₂⟩

private theorem covariant_neg (α : Fin 2 → Scalar) (i : Fin 2) (f : Scalar) (p : Plane) :
    covariant α i (-f) p = -covariant α i f p := by
  simp only [covariant, Pi.add_apply, Pi.mul_apply, Pi.neg_apply, partial_neg]; ring

private theorem covariant_sub {α : Fin 2 → Scalar} (i : Fin 2) {f g : Scalar} {p : Plane}
    (hf : SmoothAt f p) (hg : SmoothAt g p) :
    covariant α i (f - g) p = covariant α i f p - covariant α i g p := by
  simp only [covariant, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, partial_sub i hf hg]; ring

private theorem covariant_mul {α : Fin 2 → Scalar} (i : Fin 2) {f g : Scalar} {p : Plane}
    (hf : SmoothAt f p) (hg : SmoothAt g p) :
    covariant α i (f * g) p - f p * covariant α i g p = partialD i f p * g p := by
  simp only [covariant, Pi.add_apply, Pi.mul_apply, partial_mul i hf hg]; ring

/-- Each unnormalized column satisfies 𝒟Rⱼh = nⱼh at the point. -/
theorem divergence_column {α : Fin 2 → Scalar} {d T : Scalar} {p : Plane}
    (hα : ∀ i, SmoothAt (α i) p) (hd : SmoothAt d p) (hT : SmoothAt T p)
    (hcurl : T p = d p ^ 2 * (partialD 0 (α 1) p - partialD 1 (α 0) p))
    (j : ℕ) {h : Scalar} (hh : SmoothAt h p) :
    divergence α (column α d T j h) p = angularJet T j p * h p := by
  induction j generalizing h with
  | zero =>
    change covariant α 0 (covariant α 1 (d ^ 2 * h)) p +
      covariant α 1 (-covariant α 0 (d ^ 2 * h)) p = T p * h p
    rw [covariant_neg, ← sub_eq_add_neg, covariant_commutator (f := d ^ 2 * h) hα ((hd.pow 2).mul hh), hcurl]
    simp only [Pi.mul_apply, Pi.pow_apply]
    ring
  | succ j ih =>
    let prev := column α d T j (covariant α 1 h)
    have hs := smooth_column hα hd hT j (smooth_covariant hα hh 1)
    have hprev : covariant α 0 prev.1 p + covariant α 1 prev.2 p =
        angularJet T j p * covariant α 1 h p := ih (smooth_covariant hα hh 1)
    change covariant α 0 (-prev.1) p + covariant α 1 (angularJet T j * h - prev.2) p =
      partialD 1 (angularJet T j) p * h p
    rw [covariant_neg, covariant_sub (α := α) (f := angularJet T j * h) (g := prev.2) 1 ((smooth_angularJet hT j).mul hh) hs.2]
    linarith only [hprev, covariant_mul (α := α) 1 (smooth_angularJet hT j) hh]

/-- The normalized inverse column in (5.14), evaluated on the scalar input h. -/
def inverseColumn (J : ℕ) (α : Fin 2 → Scalar) (d T h : Scalar) : Column :=
  ∑ j ∈ Finset.range (J + 1), column α d T j (angularJet T j / jetSum J T * h)

private theorem covariant_sum {I : Type*} (s : Finset I) (v : I → Scalar)
    {α : Fin 2 → Scalar} (i : Fin 2) {p : Plane} (hv : ∀ j ∈ s, SmoothAt (v j) p) :
    covariant α i (∑ j ∈ s, v j) p = ∑ j ∈ s, covariant α i (v j) p := by
  simp only [covariant, Pi.add_apply, Pi.mul_apply, partialD,
    fderiv_sum fun j hj => diff (hv j hj), ContinuousLinearMap.sum_apply, Finset.sum_apply,
    Finset.mul_sum, Finset.sum_add_distrib]

/-- The scalar right-inverse identity. Smoothness and the nonzero sum of squares
are required only at the evaluation point. -/
theorem divergence_inverseColumn {α : Fin 2 → Scalar} {d T h : Scalar} {p : Plane}
    (hα : ∀ i, SmoothAt (α i) p) (hd : SmoothAt d p) (hT : SmoothAt T p)
    (hcurl : T p = d p ^ 2 * (partialD 0 (α 1) p - partialD 1 (α 0) p))
    (J : ℕ) (hS : jetSum J T p ≠ 0) (hh : SmoothAt h p) :
    divergence α (inverseColumn J α d T h) p = h p := by
  let r (j : ℕ) := column α d T j (angularJet T j / jetSum J T * h)
  have hsum : SmoothAt (jetSum J T) p := ContDiffAt.sum fun j _ => (smooth_angularJet hT j).pow 2
  have hhj (j : ℕ) : SmoothAt (angularJet T j / jetSum J T * h) p :=
    ((smooth_angularJet hT j).div hsum hS).mul hh
  have hr (j : ℕ) := smooth_column hα hd hT j (hhj j)
  change covariant α 0 (∑ j ∈ Finset.range (J + 1), r j).1 p +
    covariant α 1 (∑ j ∈ Finset.range (J + 1), r j).2 p = h p
  rw [Prod.fst_sum, Prod.snd_sum, covariant_sum _ _ _ (fun j _ => (hr j).1),
    covariant_sum _ _ _ (fun j _ => (hr j).2), ← Finset.sum_add_distrib]
  calc
    _ = ∑ j ∈ Finset.range (J + 1), angularJet T j p ^ 2 * (h p / jetSum J T p) := by
      apply Finset.sum_congr rfl
      intro j _
      change divergence α (r j) p = _
      rw [show divergence α (r j) p = _ from divergence_column hα hd hT hcurl j (hhj j)]
      simp only [Pi.mul_apply, Pi.div_apply]
      ring
    _ = h p := by
      rw [← Finset.sum_mul]
      have heval : (∑ j ∈ Finset.range (J + 1), angularJet T j p ^ 2) = jetSum J T p := by
        rfl
      rw [heval]
      field_simp

/-- The one-form H/d obtained from the frame coefficients in §5.2. -/
def frameConnection (F : Surface) (i : Fin 2) : Scalar :=
  (fun p => Profiles.covectorNumerator F p i) / Profiles.detQ F

private theorem quotient_identity (i : Fin 2) {H d : Scalar} {p : Plane}
    (hH : SmoothAt H p) (hd : SmoothAt d p) (hne : d p ≠ 0) :
    d p ^ 2 * partialD i (H / d) p = d p * partialD i H p - partialD i d p * H p := by
  have heq : (H / d * d) =ᶠ[nhds p] H := by
    filter_upwards [hd.continuousAt.eventually_ne hne] with y hy
    exact div_mul_cancel₀ (H y) hy
  have hderiv : partialD i (H / d * d) p = partialD i H p := by
    unfold partialD
    rw [heq.fderiv_eq]
  rw [partial_mul (f := H / d) i (hH.div hd hne) hd] at hderiv
  simp only [Pi.div_apply] at hderiv
  field_simp [hne] at hderiv
  nlinarith only [hderiv]

/-- The cleared curl of the actual frame coefficients satisfies (5.9) at any
point with nonzero relation determinant and smooth coefficients. -/
theorem clearedCurl_eq (F : Surface) {p : Plane}
    (hH : ∀ i, SmoothAt (fun y => Profiles.covectorNumerator F y i) p)
    (hd : SmoothAt (Profiles.detQ F) p) (hne : Profiles.detQ F p ≠ 0) :
    Profiles.clearedCurl F p = Profiles.detQ F p ^ 2 *
      (partialD 0 (frameConnection F 1) p - partialD 1 (frameConnection F 0) p) := by
  unfold Profiles.clearedCurl frameConnection
  rw [mul_sub, quotient_identity 0 (hH 1) hd hne, quotient_identity 1 (hH 0) hd hne]
  ring

theorem angularJet_eq_mixedD (T : Scalar) (j : ℕ) : angularJet T j = mixedD 0 j T := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [angularJet, mixedD, Function.iterate_zero, id_eq, Function.iterate_succ_apply'] at *
    rw [ih]

/-- Equation (5.14) for the manuscript's frame, determinant and cleared curl. -/
theorem frame_scalar_rightInverse (F : Surface) (p : Plane) (J : ℕ) (h : Scalar)
    (hH : ∀ i, SmoothAt (fun y => Profiles.covectorNumerator F y i) p)
    (hd : SmoothAt (Profiles.detQ F) p) (hne : Profiles.detQ F p ≠ 0)
    (hS : (∑ j ∈ Finset.range (J + 1), mixedD 0 j (Profiles.clearedCurl F) p ^ 2) ≠ 0)
    (hh : SmoothAt h p) :
    divergence (frameConnection F)
      (inverseColumn J (frameConnection F) (Profiles.detQ F) (Profiles.clearedCurl F) h) p = h p := by
  have hT : SmoothAt (Profiles.clearedCurl F) p :=
    ((hd.mul ((smooth_partial (hH 1) 0).sub (smooth_partial (hH 0) 1))).sub
      ((smooth_partial hd 0).mul (hH 1))).add ((smooth_partial hd 1).mul (hH 0))
  apply divergence_inverseColumn (fun i => (hH i).div hd hne) hd hT (clearedCurl_eq F hH hd hne) J _ hh
  simpa only [jetSum, angularJet_eq_mixedD] using hS

open Profiles (dt dx)
open scoped Matrix

/-- The tangential covector pᵢ = ⟨Fᵢ,w⟩. -/
def tangentPair (F w : Surface) (i : Fin 2) : Scalar := fun x => inner ℝ (partialD i F x) (w x)

private theorem partial_tangentPair {F w : Surface} {p : Plane}
    (hF : ContDiffAt ℝ ∞ F p) (hw : DifferentiableAt ℝ w p) (i j : Fin 2) :
    partialD i (tangentPair F w j) p = inner ℝ (partialD j F p) (partialD i w p) +
      inner ℝ (partialD i (partialD j F) p) (w p) :=
  fderiv_inner_apply ℝ ((smooth_partial hF j).differentiableAt (by simp)) hw _

/-- Equation (5.15) as an equality of ambient vectors, including the factor two
in the mixed entry of the frame matrix. -/
theorem frame_relation (F : Surface) (p : Plane) (hdet : (Profiles.frameMatrix F p).det ≠ 0) :
    let c := Profiles.relation F p
    c 0 • dt F p + c 1 • dx F p + c 2 • dt (dt F) p + (2 * c 3) • dt (dx F) p +
      dx (dx F) p = 0 := by
  let M := Profiles.frameMatrix F p
  have hvec : M *ᵥ Profiles.relation F p = fun i => -dx (dx F) p i := by
    unfold Profiles.relation
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  ext i
  have hi := congrFun hvec i
  simp [M, Profiles.frameMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at hi
  change Profiles.relation F p 0 * dt F p i + Profiles.relation F p 1 * dx F p i +
    Profiles.relation F p 2 * dt (dt F) p i + (2 * Profiles.relation F p 3) * dt (dx F) p i +
    dx (dx F) p i = 0
  linarith only [hi]

/-- With the first two metric equations prescribed by the frame, contracting the
compatibility equation and using Qˣˣ=1 forces the remaining xx entry. -/
theorem metricVariation_of_frame {F w : Surface} {p : Plane} (h : Tensor)
    (hF : ContDiffAt ℝ ∞ F p) (hw : DifferentiableAt ℝ w p)
    (hdet : (Profiles.frameMatrix F p).det ≠ 0)
    (htt : inner ℝ (dt (dt F) p) (w p) = dt (tangentPair F w 0) p - h p 0 / 2)
    (htx : 2 * inner ℝ (dt (dx F) p) (w p) =
      dt (tangentPair F w 1) p + dx (tangentPair F w 0) p - h p 1)
    (hcompat : let c := Profiles.relation F p
      c 2 * dt (tangentPair F w 0) p + c 3 * (dt (tangentPair F w 1) p +
        dx (tangentPair F w 0) p) + dx (tangentPair F w 1) p +
        c 0 * tangentPair F w 0 p + c 1 * tangentPair F w 1 p =
        (c 2 * h p 0 + 2 * c 3 * h p 1 + h p 2) / 2) :
    metricVariation F w p = h p := by
  have hrel := congrArg (fun v : Ambient => inner ℝ v (w p)) (frame_relation F p hdet)
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at hrel
  have h₀ := partial_tangentPair hF hw 0 0
  have h₁ := partial_tangentPair hF hw 0 1
  have h₂ := partial_tangentPair hF hw 1 0
  have h₃ := partial_tangentPair hF hw 1 1
  rw [partial_commute hF 1 0] at h₂
  change Profiles.relation F p 0 * tangentPair F w 0 p + Profiles.relation F p 1 * tangentPair F w 1 p +
    Profiles.relation F p 2 * inner ℝ (dt (dt F) p) (w p) +
    (2 * Profiles.relation F p 3) * inner ℝ (dt (dx F) p) (w p) +
    inner ℝ (dx (dx F) p) (w p) = 0 at hrel
  dsimp only at hcompat
  ext k
  fin_cases k
  · change 2 * inner ℝ (dt F p) (dt w p) = h p 0
    linarith only [htt, h₀]
  · change inner ℝ (dt F p) (dx w p) + inner ℝ (dx F p) (dt w p) = h p 1
    linarith only [htx, h₁, h₂]
  · change 2 * inner ℝ (dx F p) (dx w p) = h p 2
    linear_combination 2 * hcompat - 2 * hrel + 2 * Profiles.relation F p 2 * htt +
      2 * Profiles.relation F p 3 * htx - 2 * h₃

private theorem smooth_det {A : Plane → Matrix (Fin 4) (Fin 4) ℝ} {p : Plane}
    (hA : ∀ i j, SmoothAt (fun x => A x i j) p) : SmoothAt (fun x => (A x).det) p := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hA (σ i) i)

private theorem smooth_inv_entry {A : Plane → Matrix (Fin 4) (Fin 4) ℝ} {p : Plane}
    (hA : ∀ i j, SmoothAt (fun x => A x i j) p) (hdet : (A p).det ≠ 0) (i j : Fin 4) :
    SmoothAt (fun x => (A x)⁻¹ i j) p := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  apply ((smooth_det hA).inv hdet).mul
  apply smooth_det
  intro k m
  by_cases hkj : k = j
  · subst k; simp only [Matrix.updateRow_self]; exact contDiffAt_const
  · simpa [Matrix.updateRow_ne hkj] using hA k m

private theorem smooth_frame {F : Surface} {p : Plane} (hF : ContDiffAt ℝ ∞ F p) (i j : Fin 4) :
    SmoothAt (fun x => Profiles.frameMatrix F x i j) p := by
  have hfirst (a : Fin 2) := (contDiffAt_piLp 2).mp (smooth_partial hF a) i
  have hsecond (a b : Fin 2) := (contDiffAt_piLp 2).mp (smooth_partial (smooth_partial hF b) a) i
  fin_cases j
  · exact hfirst 0
  · exact hfirst 1
  · exact hsecond 0 0
  · exact contDiffAt_const.mul (hsecond 0 1)

/-- All entries of (5.15) are smooth at an invertible frame. -/
theorem smooth_relation {F : Surface} {p : Plane} (hF : ContDiffAt ℝ ∞ F p)
    (hdet : (Profiles.frameMatrix F p).det ≠ 0) (i : Fin 4) :
    SmoothAt (fun x => Profiles.relation F x i) p :=
  ContDiffAt.sum (s := Finset.univ) fun j _ => (smooth_inv_entry (smooth_frame hF) hdet i j).mul
    (((contDiffAt_piLp 2).mp (smooth_partial (smooth_partial hF 1) 1) j).neg)

theorem smooth_detQ {F : Surface} {p : Plane} (hF : ContDiffAt ℝ ∞ F p)
    (hdet : (Profiles.frameMatrix F p).det ≠ 0) : SmoothAt (Profiles.detQ F) p :=
  (smooth_relation hF hdet 2).sub ((smooth_relation hF hdet 3).pow 2)

theorem smooth_covectorNumerator {F : Surface} {p : Plane} (hF : ContDiffAt ℝ ∞ F p)
    (hdet : (Profiles.frameMatrix F p).det ≠ 0) (i : Fin 2) :
    SmoothAt (fun x => Profiles.covectorNumerator F x i) p := by
  have hc := smooth_relation hF hdet
  have hv := ((hc 0).sub (smooth_partial (hc 2) 0)).sub (smooth_partial (hc 3) 1)
  have hw := (hc 1).sub (smooth_partial (hc 3) 0)
  fin_cases i
  · exact hv.sub ((hc 3).mul hw)
  · exact ((hc 2).mul hw).sub ((hc 3).mul hv)

/-- The four prescribed pairings are solved by the inverse of the transposed frame.
The fourth row pairs with 2Fₜₓ because (5.15) uses the doubled mixed column. -/
def solveFrame (F : Surface) (v : Plane → Fin 4 → ℝ) : Surface := fun x =>
  WithLp.toLp 2 (((Profiles.frameMatrix F x).transpose)⁻¹ *ᵥ v x)

theorem smooth_solveFrame {F : Surface} {p : Plane} (hF : ContDiffAt ℝ ∞ F p)
    (hdet : (Profiles.frameMatrix F p).det ≠ 0) {v : Plane → Fin 4 → ℝ}
    (hv : ∀ i, SmoothAt (fun x => v x i) p) : ContDiffAt ℝ ∞ (solveFrame F v) p := by
  apply (contDiffAt_piLp 2).mpr
  intro i
  have htr : (Profiles.frameMatrix F p).transpose.det ≠ 0 := by simpa using hdet
  exact ContDiffAt.sum (s := Finset.univ) fun j _ => (smooth_inv_entry (A := fun x => (Profiles.frameMatrix F x).transpose)
    (fun k l => smooth_frame hF l k) htr i j).mul (hv j)

theorem solveFrame_pairings (F : Surface) (v : Plane → Fin 4 → ℝ) (p : Plane)
    (hdet : (Profiles.frameMatrix F p).det ≠ 0) :
    ![tangentPair F (solveFrame F v) 0 p, tangentPair F (solveFrame F v) 1 p,
      inner ℝ (dt (dt F) p) (solveFrame F v p),
      2 * inner ℝ (dt (dx F) p) (solveFrame F v p)] = v p := by
  let M := (Profiles.frameMatrix F p).transpose
  have hinv : IsUnit M.det := isUnit_iff_ne_zero.mpr (by simpa [M] using hdet)
  have hm : M *ᵥ (M⁻¹ *ᵥ v p) = v p := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hinv, Matrix.one_mulVec]
  rw [← hm]
  ext i
  fin_cases i <;>
    simp [M, Profiles.frameMatrix, tangentPair, solveFrame, EuclideanSpace.inner_eq_star_dotProduct,
      Matrix.mulVec, dotProduct, mul_comm, Finset.mul_sum, mul_left_comm]

/-- The frame equations encode the two tangential pairings, the tt entry and
the mixed entry of the metric variation. -/
def frameData (q : Fin 2 → Scalar) (h : Tensor) (x : Plane) : Fin 4 → ℝ :=
  ![q 0 x, q 1 x, dt (q 0) x - h x 0 / 2, dt (q 1) x + dx (q 0) x - h x 1]

/-- The scalar compatibility condition (5.12), in the frame (5.15). -/
def CompatibleAt (F : Surface) (q : Fin 2 → Scalar) (h : Tensor) (p : Plane) : Prop :=
  let c := Profiles.relation F p
  c 2 * dt (q 0) p + c 3 * (dt (q 1) p + dx (q 0) p) + dx (q 1) p +
    c 0 * q 0 p + c 1 * q 1 p = (c 2 * h p 0 + 2 * c 3 * h p 1 + h p 2) / 2

/-- Once (5.12) holds, the explicit inverse-transpose solve in §5.3 recovers
all three prescribed metric variations. -/
theorem metricVariation_solveFrame {F : Surface} {h : Tensor} {p : Plane} {q : Fin 2 → Scalar}
    (hF : ContDiffAt ℝ ∞ F p) (hh : ContDiffAt ℝ ∞ h p) (hq : ∀ i, SmoothAt (q i) p)
    (hdet : (Profiles.frameMatrix F p).det ≠ 0) (hc : CompatibleAt F q h p) :
    metricVariation F (solveFrame F (frameData q h)) p = h p := by
  let w := solveFrame F (frameData q h)
  have hdata (i : Fin 4) : SmoothAt (fun x => frameData q h x i) p := by
    fin_cases i
    · exact hq 0
    · exact hq 1
    · exact (smooth_partial (hq 0) 0).sub ((contDiffAt_pi.mp hh 0).div_const 2)
    · exact ((smooth_partial (hq 1) 0).add (smooth_partial (hq 0) 1)).sub (contDiffAt_pi.mp hh 1)
  have hw : DifferentiableAt ℝ w p := (smooth_solveFrame hF hdet hdata).differentiableAt (by simp)
  have hg (i : Fin 2) : tangentPair F w i =ᶠ[nhds p] q i := by
    filter_upwards [(smooth_det (smooth_frame hF)).continuousAt.eventually_ne hdet] with x hx
    have hxpair := solveFrame_pairings F (frameData q h) x hx
    fin_cases i
    · exact congrFun hxpair 0
    · exact congrFun hxpair 1
  have hg' (i j : Fin 2) : partialD i (tangentPair F w j) p = partialD i (q j) p := by
    unfold partialD
    rw [(hg j).fderiv_eq]
  obtain hpair := solveFrame_pairings F (frameData q h) p hdet
  apply metricVariation_of_frame h hF hw hdet
  all_goals dsimp only [dt, dx]
  · rw [hg' 0 0]; exact congrFun hpair 2
  · rw [hg' 0 1, hg' 1 0]; exact congrFun hpair 3
  · rw [hg' 0 0, hg' 0 1, hg' 1 0, hg' 1 1, (hg 0).eq_of_nhds, (hg 1).eq_of_nhds]
    exact hc

/-- The contraction of h with Q, including the factor one half in (5.12). -/
def contractedInput (F : Surface) (h : Tensor) (x : Plane) : ℝ :=
  (Profiles.relation F x 2 * h x 0 + 2 * Profiles.relation F x 3 * h x 1 + h x 2) / 2

/-- Raising the tangential covector by Q in the coordinates (t,x). -/
def raiseQ (F : Surface) (q : Fin 2 → Scalar) : Column :=
  ((fun x => Profiles.relation F x 2) * q 0 + (fun x => Profiles.relation F x 3) * q 1,
    (fun x => Profiles.relation F x 3) * q 0 + q 1)

/-- Applying Q⁻¹ to the column s. -/
def lowerQ (F : Surface) (v : Column) : Fin 2 → Scalar :=
  ![(v.1 - (fun x => Profiles.relation F x 3) * v.2) / Profiles.detQ F,
    ((fun x => Profiles.relation F x 2) * v.2 - (fun x => Profiles.relation F x 3) * v.1) /
      Profiles.detQ F]

private theorem raise_lower (F : Surface) (v : Column) {x : Plane} (hne : Profiles.detQ F x ≠ 0) :
    (raiseQ F (lowerQ F v)).1 x = v.1 x ∧ (raiseQ F (lowerQ F v)).2 x = v.2 x := by
  constructor <;>
    simp [raiseQ, lowerQ, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.sub_apply] <;>
    field_simp [hne] <;> unfold Profiles.detQ <;> ring

private theorem connection_coefficients (F : Surface) {x : Plane} (hne : Profiles.detQ F x ≠ 0) :
    let a : Scalar := fun z => Profiles.relation F z 2
    let b : Scalar := fun z => Profiles.relation F z 3
    frameConnection F 0 x * a x + frameConnection F 1 x * b x =
      Profiles.relation F x 0 - dt a x - dx b x ∧
    frameConnection F 0 x * b x + frameConnection F 1 x =
      Profiles.relation F x 1 - dt b x := by
  constructor <;>
    simp [frameConnection, Profiles.covectorNumerator] <;> field_simp [hne] <;>
    unfold Profiles.detQ <;> ring

theorem compatible_iff_divergence {F : Surface} {q : Fin 2 → Scalar} {h : Tensor} {p : Plane}
    (hF : ContDiffAt ℝ ∞ F p) (hdet : (Profiles.frameMatrix F p).det ≠ 0)
    (hne : Profiles.detQ F p ≠ 0) (hq : ∀ i, SmoothAt (q i) p) :
    CompatibleAt F q h p ↔ divergence (frameConnection F) (raiseQ F q) p = contractedInput F h p := by
  let a : Scalar := fun x => Profiles.relation F x 2
  let b : Scalar := fun x => Profiles.relation F x 3
  have ha : SmoothAt a p := smooth_relation hF hdet 2
  have hb : SmoothAt b p := smooth_relation hF hdet 3
  have heq : divergence (frameConnection F) (raiseQ F q) p =
      a p * dt (q 0) p + b p * (dt (q 1) p + dx (q 0) p) + dx (q 1) p +
        Profiles.relation F p 0 * q 0 p + Profiles.relation F p 1 * q 1 p := by
    change partialD 0 (a * q 0 + b * q 1) p + frameConnection F 0 p * (a p * q 0 p + b p * q 1 p) +
      (partialD 1 (b * q 0 + q 1) p + frameConnection F 1 p * (b p * q 0 p + q 1 p)) = _
    rw [partial_add (f := a * q 0) (g := b * q 1) 0 (ha.mul (hq 0)) (hb.mul (hq 1)),
      partial_add (f := b * q 0) 1 (hb.mul (hq 0)) (hq 1),
      partial_mul 0 ha (hq 0), partial_mul 0 hb (hq 1), partial_mul 1 hb (hq 0)]
    obtain ⟨h₀, h₁⟩ := connection_coefficients F hne
    change frameConnection F 0 p * a p + frameConnection F 1 p * b p =
      Profiles.relation F p 0 - dt a p - dx b p at h₀
    change frameConnection F 0 p * b p + frameConnection F 1 p = Profiles.relation F p 1 - dt b p at h₁
    dsimp only [dt, dx] at *
    linear_combination (q 0 p) * h₀ + (q 1 p) * h₁
  rw [heq]
  rfl

/-- The complete local recipe before expansion in the rational jet coordinates. -/
def localInverse (J : ℕ) (F : Surface) (h : Tensor) : Surface :=
  let s := inverseColumn J (frameConnection F) (Profiles.detQ F) (Profiles.clearedCurl F) (contractedInput F h)
  solveFrame F (frameData (lowerQ F s) h)

/-- At any regular frame with nonzero d and finite-type sum S, the actual local
differential recipe of (5.11)–(5.15) is a right inverse to metric variation. -/
theorem metricVariation_localInverse (J : ℕ) {F : Surface} {h : Tensor} {p : Plane}
    (hF : ContDiffAt ℝ ∞ F p) (hh : ContDiffAt ℝ ∞ h p)
    (hdet : (Profiles.frameMatrix F p).det ≠ 0) (hne : Profiles.detQ F p ≠ 0)
    (hS : (∑ j ∈ Finset.range (J + 1), mixedD 0 j (Profiles.clearedCurl F) p ^ 2) ≠ 0) :
    metricVariation F (localInverse J F h) p = h p := by
  let α := frameConnection F
  let d := Profiles.detQ F
  let T := Profiles.clearedCurl F
  let v := contractedInput F h
  let s := inverseColumn J α d T v
  let q := lowerQ F s
  have hc := smooth_relation hF hdet
  have hd : SmoothAt d p := smooth_detQ hF hdet
  have hH := smooth_covectorNumerator hF hdet
  have hα (i : Fin 2) : SmoothAt (α i) p := (hH i).div hd hne
  have hT : SmoothAt T p :=
    ((hd.mul ((smooth_partial (hH 1) 0).sub (smooth_partial (hH 0) 1))).sub
      ((smooth_partial hd 0).mul (hH 1))).add ((smooth_partial hd 1).mul (hH 0))
  have hv : SmoothAt v p :=
    ((((hc 2).mul (contDiffAt_pi.mp hh 0)).add ((contDiffAt_const.mul (hc 3)).mul (contDiffAt_pi.mp hh 1))).add
      (contDiffAt_pi.mp hh 2)).div_const 2
  have hsum : SmoothAt (jetSum J T) p := ContDiffAt.sum fun j _ => (smooth_angularJet hT j).pow 2
  have hsum_ne : jetSum J T p ≠ 0 := by simpa only [jetSum, angularJet_eq_mixedD] using hS
  have hterm (j : ℕ) := smooth_column (h := angularJet T j / jetSum J T * v) hα hd hT j
    (((smooth_angularJet hT j).div hsum hsum_ne).mul hv)
  have hs : SmoothAt s.1 p ∧ SmoothAt s.2 p := by
    dsimp only [s, inverseColumn]
    rw [Prod.fst_sum, Prod.snd_sum]
    constructor
    · convert ContDiffAt.sum (s := Finset.range (J + 1)) (fun j _ => (hterm j).1) using 1
      ext x; simp [Finset.sum_apply]
    · convert ContDiffAt.sum (s := Finset.range (J + 1)) (fun j _ => (hterm j).2) using 1
      ext x; simp [Finset.sum_apply]
  have hq (i : Fin 2) : SmoothAt (q i) p := by
    fin_cases i
    · exact (hs.1.sub ((hc 3).mul hs.2)).div hd hne
    · exact (((hc 2).mul hs.2).sub ((hc 3).mul hs.1)).div hd hne
  apply metricVariation_solveFrame hF hh hq
    hdet ((compatible_iff_divergence hF hdet hne hq).mpr ?_)
  have h₀ : (raiseQ F q).1 =ᶠ[nhds p] s.1 := by
    filter_upwards [hd.continuousAt.eventually_ne hne] with x hx using (raise_lower F s hx).1
  have h₁ : (raiseQ F q).2 =ᶠ[nhds p] s.2 := by
    filter_upwards [hd.continuousAt.eventually_ne hne] with x hx using (raise_lower F s hx).2
  have hD : divergence α (raiseQ F q) p = divergence α s p := by
    simp only [divergence, covariant, Pi.add_apply, Pi.mul_apply, partialD]
    rw [h₀.fderiv_eq, h₁.fderiv_eq, h₀.eq_of_nhds, h₁.eq_of_nhds]
  exact hD.trans (frame_scalar_rightInverse F p J v hH hd hne hS hv)

end HyperbolicPlane.DifferentialInverse
