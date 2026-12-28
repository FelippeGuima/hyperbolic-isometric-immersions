import HyperbolicSpace.Definitions
import Manuscript.Cyclic.Extension
import Manuscript.Cyclic.Transport

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Global immersion and bounded covariant forms from one cyclic strip. -/
noncomputable section
open scoped ContDiff Topology
open HyperbolicSpace Filter Set
namespace Manuscript.Cyclic
variable {r : ℕ} {L : ℝ} {G : Point r → Target r}
  {Q : Target r ≃ₗᵢ[ℝ] Target r} {v : Target r}

def HasCycle (r : ℕ) : Prop :=
  ∃ L > (0:ℝ), ∃ T : Fin r → ℝ, (∀ i, 0 < T i) ∧
    ∃ (G : Point r → Target r) (Q : Target r ≃ₗᵢ[ℝ] Target r) (v : Target r),
      (∀ p, p.1 ∈ Icc 0 L → ContDiffAt ℝ ∞ G p) ∧
      (∀ p, p.1 ∈ Icc 0 L → ∀ i j,
        inner ℝ (velocity G p i) (velocity G p j) = if i = j then 1 else 0) ∧
      (∀ p : Point r, p.1 = 0 → ∀ᶠ q in 𝓝 p, G (D r L q) = P Q v (G q)) ∧
      Periods T G

theorem isometric_glue (hL : 0 < L)
    (hs : ContDiff ℝ ∞ (glue L G (P Q v)))
    (hi : ∀ p, p.1 ∈ Icc 0 L → ∀ i j,
      inner ℝ (velocity G p i) (velocity G p j) = if i = j then 1 else 0)
    (hm : ∀ p : Point r, p.1 = 0 → ∀ᶠ q in 𝓝 p, G (D r L q) = P Q v (G q)) :
    Isometric (glue L G (P Q v)) := by
  let F := glue L G (P Q v)
  have he (p : Point r) : F (D r L p) = Q (F p) + v := by
    simpa only [zpow_one] using glue_equivariant hL G (P Q v) 1 p
  let A := fun p => ∀ i j, inner ℝ (velocity F p i) (velocity F p j) = if i = j then 1 else 0
  intro p
  obtain ⟨k,hk⟩ := to_strip hL p
  apply (power_invariant (A := A) (equivariant_iso hs he) k p).mp
  intro i j
  have hg := (glue_germ hL _ hm _ hk).fderiv_eq (𝕜 := ℝ)
  simp only [F,velocity,hg]
  exact hi _ ⟨hk.1,hk.2.le⟩ i j

theorem bounded_glue (hL : 0 < L) {T : Fin r → ℝ} (hT : ∀ i, 0 < T i)
    (hs : ContDiff ℝ ∞ (glue L G (P Q v)))
    (hm : ∀ p : Point r, p.1 = 0 → ∀ᶠ q in 𝓝 p, G (D r L q) = P Q v (G q))
    (hp : Periods T G) : BoundedForm (glue L G (P Q v)) := by
  let F := glue L G (P Q v)
  have he (p : Point r) : F (D r L p) = Q (F p) + v := by
    simpa only [zpow_one] using glue_equivariant hL G (P Q v) 1 p
  intro j
  let E := fun p => ∑ I, ‖formJet F j I p‖^2
  have hc : Continuous E :=
    continuous_finset_sum _ fun I _ => (contDiff_formJet hs j I).continuous.norm.pow 2
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0 : Point r)) (b := (L,T))).bddAbove_image hc.continuousOn
  refine ⟨C,fun p => ?_⟩
  obtain ⟨k,hk⟩ := to_strip hL p
  apply (power_invariant (A := fun p => E p ≤ C) (e := D r L)
    (fun q => by dsimp only [E]; rw [energy_transport hs he]) k p).mp
  let x := (D r L ^ k) p
  let z : Fin r → ℤ := fun i => -⌊x.2 i / T i⌋
  let b := fun i => (z i : ℝ)*T i
  have hx : (shift 0 b x).1 ∈ Ico 0 L := by simpa [shift,x] using hk
  have hbox : shift 0 b x ∈ Icc (0:Point r) (L,T) := by
    have hb (i : Fin r) : (shift 0 b x).2 i ∈ Icc 0 (T i) := by
      simp only [shift,Pi.add_apply, neg_zero,Real.exp_zero,one_smul,b,z,
        Int.cast_neg,neg_mul,← sub_eq_add_neg]
      exact ⟨Int.sub_floor_div_mul_nonneg _ (hT i),(Int.sub_floor_div_mul_lt _ (hT i)).le⟩
    exact ⟨⟨hx.1,fun i => (hb i).1⟩,⟨hx.2.le,fun i => (hb i).2⟩⟩
  have hper : ∀ᶠ y in 𝓝 x, F y = F (shift 0 b y) + 0 := by
    have ht : Tendsto (shift 0 b) (𝓝 x) (𝓝 (shift 0 b x)) :=
      (hasFDerivAt_shift 0 b x).continuousAt
    filter_upwards [glue_germ hL _ hm x hk,ht.eventually (glue_germ hL _ hm _ hx)] with y hy hy'
    simp only [F,hy,hy',add_zero]
    simpa only [shift,add_zero,neg_zero,Real.exp_zero,one_smul,b] using (hp z y).symm
  change E x ≤ C
  simp only [E,formJet_shift (F := F) hs hper]
  exact hC (mem_image_of_mem E hbox)

theorem immersion_of_cycle (H : HasCycle r) :
    ∃ F : Point r → Target r, ContDiff ℝ ∞ F ∧ Isometric F ∧ BoundedForm F := by
  obtain ⟨L,hL,T,hT,G,Q,v,hs,hi,hm,hp⟩ := H
  have hf := smooth_glue hL hs hm
  exact ⟨glue L G (P Q v),hf,isometric_glue hL hf hi hm,bounded_glue hL hT hf hm hp⟩

end Manuscript.Cyclic
