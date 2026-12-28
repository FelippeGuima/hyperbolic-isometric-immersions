import HyperbolicSpace.Definitions
import HyperbolicPlane.SeparatedJets

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Uniform profile growth under differentiation, multiplication and finite addition in §3. -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles

variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

private theorem pd_smooth {f : Plane → E} (h : ContDiff ℝ ∞ f) (i : Fin 2) :
    ContDiff ℝ ∞ (partialD i f) := (h.fderiv_right (by simp)).clm_apply contDiff_const

private theorem ordered_mixed (w : List (Fin 2)) (j h : ℕ) {f : Plane → E} (hf : ContDiff ℝ ∞ f) :
    orderedJet w (mixedD j h f) = mixedD (j+w.count 0) (h+w.count 1) f := by
  induction w generalizing j h with
  | nil => simp [orderedJet]
  | cons i w ih =>
    have he : partialD i (mixedD j h f) = mixedD (j + if i=0 then 1 else 0) (h + if i=0 then 0 else 1) f :=
      funext fun p => JetAlgebra.partial_mixed hf.contDiffAt _ _ _
    simp only [orderedJet, he, ih, List.count_cons]
    fin_cases i <;> simp <;> congr 1 <;> omega

private theorem ordered_canonical (j h : ℕ) (f : Plane → E) :
    orderedJet (List.replicate h 1 ++ List.replicate j 0) f = mixedD j h f := by
  have rep (i : Fin 2) (n : ℕ) (g : Plane → E) : orderedJet (List.replicate n i) g = (partialD i)^[n] g := by
    induction n generalizing g with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ,orderedJet,ih,Function.iterate_succ_apply]
  induction h generalizing f with
  | zero => exact rep 0 j f
  | succ h ih => simp only [List.replicate_succ,List.cons_append,orderedJet,ih,mixedD,Function.iterate_succ_apply]

/-- A family on the closed cells has order d when each fixed profile derivative is bounded
there by a constant times cosh(t)^d. The order may be negative for reciprocal factors. -/
structure ProfileGrowth (d : ℤ) (f : Cell → Plane → E) : Prop where
  smooth : ∀ c, ContDiff ℝ ∞ (f c)
  jets : ∀ w : List (Fin 2), ∃ B > (0:ℝ), ∀ c p, belongs c p.1 →
    ‖orderedJet w (f c) p‖ ≤ B * Real.cosh p.1^d

namespace ProfileGrowth

theorem of_mixed {f : Cell → Plane → E} {d : ℤ} (hf : ∀ c, ContDiff ℝ ∞ (f c))
    (hb : ∀ j h : ℕ, ∃ B > (0:ℝ), ∀ c p, belongs c p.1 → ‖mixedD j h (f c) p‖ ≤ B*Real.cosh p.1^d) :
    ProfileGrowth d f := by
  refine ⟨hf,fun w => ?_⟩
  obtain ⟨B,hB,H⟩ := hb (w.count 0) (w.count 1)
  refine ⟨B,hB,fun c p hc => ?_⟩
  have he := ordered_mixed w 0 0 (hf c)
  simpa [mixedD] using (show ‖orderedJet w (mixedD 0 0 (f c)) p‖ ≤ _ by rw [he]; simpa using H c p hc)

theorem mixed {f : Cell → Plane → E} {d : ℤ} (hf : ProfileGrowth d f) (j h : ℕ) :
    ∃ B > (0:ℝ), ∀ c p, belongs c p.1 → ‖mixedD j h (f c) p‖ ≤ B*Real.cosh p.1^d := by
  obtain ⟨B,hB,H⟩ := hf.jets (List.replicate h 1 ++ List.replicate j 0)
  refine ⟨B,hB,fun c p hc => ?_⟩
  rw [← ordered_canonical j h (f c)]
  exact H c p hc

theorem derivAxis {f : Cell → Plane → E} {d : ℤ} (hf : ProfileGrowth d f) (i : Fin 2) :
    ProfileGrowth d (fun c => partialD i (f c)) :=
  ⟨fun c => pd_smooth (hf.smooth c) i, fun w => hf.jets (i::w)⟩

theorem mono {d e : ℤ} {f : Cell → Plane → E} (hf : ProfileGrowth d f) (h : d ≤ e) : ProfileGrowth e f := by
  refine ⟨hf.smooth,fun w => ?_⟩
  obtain ⟨B,hB,hb⟩ := hf.jets w
  exact ⟨B,hB,fun c p hc => (hb c p hc).trans (mul_le_mul_of_nonneg_left
    (zpow_le_zpow_right₀ (Real.one_le_cosh _) h) hB.le)⟩

theorem const (v : E) : ProfileGrowth 0 (fun _ _ => v) := by
  refine ⟨fun _ => contDiff_const,fun w => ?_⟩
  have hz (w : List (Fin 2)) : orderedJet w (0 : Plane → E) = 0 := by
    induction w with
    | nil => rfl
    | cons i w ih => rw [orderedJet,show partialD i (0 : Plane → E) = 0 by funext p; simp [partialD], ih]
  refine ⟨‖v‖+1,by positivity,fun c p _ => ?_⟩
  cases w with
  | nil => simp [orderedJet]
  | cons i w => rw [orderedJet,show partialD i (fun _ : Plane => v) = 0 by funext p; simp [partialD],hz]; simp; positivity

theorem zero (d : ℤ) : ProfileGrowth d (fun _ _ => (0:E)) := by
  refine ⟨fun _ => contDiff_const,fun w => ⟨1,zero_lt_one,fun c p _ => ?_⟩⟩
  have hz (w : List (Fin 2)) : orderedJet w (0 : Plane → E) = 0 := by
    induction w with
    | nil => rfl
    | cons i w ih => rw [orderedJet,show partialD i (0 : Plane → E) = 0 by funext p; simp [partialD], ih]
  change ‖orderedJet w (0 : Plane → E) p‖ ≤ _
  rw [hz]; simp [le_of_lt (zpow_pos (Real.cosh_pos p.1) d)]

theorem add {d : ℤ} {f g : Cell → Plane → E} (hf : ProfileGrowth d f) (hg : ProfileGrowth d g) :
    ProfileGrowth d (fun c => f c + g c) := by
  refine of_mixed (fun c => (hf.smooth c).add (hg.smooth c)) (fun j h => ?_)
  obtain ⟨A,hA,ha⟩ := hf.mixed j h
  obtain ⟨B,hB,hb⟩ := hg.mixed j h
  refine ⟨A+B,add_pos hA hB,fun c p hc => ?_⟩
  rw [mixedD_add (hf.smooth c) (hg.smooth c), Pi.add_apply,add_mul]
  exact (norm_add_le ..).trans (add_le_add (ha c p hc) (hb c p hc))

theorem sum {α : Type*} (s : Finset α) {d : ℤ} (f : α → Cell → Plane → E)
    (hf : ∀ i ∈ s, ProfileGrowth d (f i)) : ProfileGrowth d (fun c p => ∑ i ∈ s, f i c p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (E := E) d
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi, Pi.add_def] using
      (hf i (Finset.mem_insert_self ..)).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem clm {d : ℤ} {f : Cell → Plane → E} (hf : ProfileGrowth d f) (A : E →L[ℝ] D) :
    ProfileGrowth d (fun c p => A (f c p)) := by
  refine of_mixed (fun c => A.contDiff.comp (hf.smooth c)) (fun j h => ?_)
  obtain ⟨B,hB,hb⟩ := hf.mixed j h
  refine ⟨(‖A‖+1)*B,by positivity,fun c p hc => ?_⟩
  rw [mixedD_clm A (hf.smooth c)]
  calc
    _ ≤ ‖A‖ * (B*Real.cosh p.1^d) := (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb c p hc) (norm_nonneg _))
    _ ≤ _ := by nlinarith [mul_pos hB (zpow_pos (Real.cosh_pos p.1) d)]

theorem component {n : ℕ} {d : ℤ} {f : Cell → Plane → V n} (hf : ProfileGrowth d f) (i : Fin n) :
    ProfileGrowth d (fun c p => f c p i) := hf.clm (ContinuousLinearMap.proj i)

end ProfileGrowth
end HyperbolicPlane.Profiles
