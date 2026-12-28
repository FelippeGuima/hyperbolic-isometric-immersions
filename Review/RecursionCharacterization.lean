import Review.RecursionEquations
import Review.RecursionUniqueness

/-! For the positive frequencies and orders used by §3 the independent
recursion characterizes the actual planar construction. The entries
with L < 2 or N = 0 are intentionally not prescribed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Filter Set Topology
open scoped ContDiff Real RealInnerProductSpace Matrix
open HyperbolicPlane.Profiles
open HyperbolicPlane.Profiles.Planar
namespace IndependentInverse.Recursion
variable {c Ω : ℝ} {χ root : ℝ → ℝ} {b L i N : ℕ} {t : ℝ}



theorem expansion (h : fixedData c χ root) (hΩ : 0 < Ω) (hL : 2 ≤ L) (hN : 1 ≤ N) :
    IndependentApproximation.ansatz c Ω χ root L N
      (convertExpansion (constructed (seed h) Ω c normalFrame) L N) :=
  (Manuscript.planeEstimates h.1 h.2.1 (cutoff_of_fixed h) (balanced_of_fixed h) hΩ L hL).1 N hN

theorem array_recursion (h : fixedData c χ root) (hΩ : 0 < Ω) (hL : 2 ≤ L) (b : ℕ) :
    profileRecursion c (V c χ root Ω b) L b (array h Ω L b) := by
  intro t ht
  obtain ⟨_,_,hu,hd⟩ := (expansion h hΩ hL (N := 1) le_rfl).2.2.2 (index b) t (on_index ht)
  constructor
  · intro θ
    have h₁ : ContDiffAt ℝ ∞ ((array h Ω L b).U 1) (t,θ) :=
      (hu 1 (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)).2.2.1 θ
    have hx : HasDerivAt (fun x => (array h Ω L b).U 1 (t,x))
        (Dx ((array h Ω L b).U 1) (t,θ)) θ :=
      (h₁.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt θ
        ((hasDerivAt_const θ t).prodMk (hasDerivAt_id' θ))
    exact hx.deriv.symm.trans ((hd θ).trans (V_agrees c Ω χ root b t θ).symm)
  · intro i hi hil
    obtain ⟨hm,hp,hs,hr,hz⟩ := hu i (Finset.mem_Icc.mpr ⟨hi,hil⟩)
    exact ⟨hm,hp,hs,hr,by rw [average]; exact (congrArg ((2*π)⁻¹ • ·) hz).trans (smul_zero _),
      means h hΩ ht hi hil, fun _ => next_condition h hΩ ht hi hil⟩

theorem constructed_section (h : fixedData c χ root) (hΩ : 0 < Ω) :
    sectionThree c χ root Ω (family h Ω) := by
  intro L hL
  refine ⟨array h Ω L,array_recursion h hΩ hL,?_⟩
  intro N hN
  obtain ⟨hf,hg,hg₀,hg'⟩ := expansion h hΩ hL hN
  refine ⟨hf,_,hg,hg₀.trans (IndependentApproximation.Γ_zero c),?_⟩
  intro b t ht
  obtain ⟨hx,hd,_⟩ := hg' (index b) t (on_index ht)
  dsimp only
  rw [frequency_eq,Y_agrees]
  exact ⟨hd,hx⟩

theorem section_iff (h : fixedData c χ root) (hΩ : 0 < Ω) (F : Family) :
    sectionThree c χ root Ω F ↔ ∀ L ≥ 2, ∀ N ≥ 1, F L N = family h Ω L N := by
  constructor
  · intro H L hL N hN
    exact families_unique h hΩ H (constructed_section h hΩ) hL hN
  · intro H L hL
    obtain ⟨P,hP,hp⟩ := constructed_section h hΩ L hL
    refine ⟨P,hP,fun N hN => ?_⟩
    rw [H L hL N hN]
    exact hp N hN

end IndependentInverse.Recursion
