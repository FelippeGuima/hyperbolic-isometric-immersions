import Manuscript.Join.Geometry

/-! From joint smoothness to convergence of every finite jet on a closed
cylinder. The estimates on a compact rectangle extend to every lifted angle. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff Real
open HyperbolicSpace.Annulus

namespace Manuscript.Join

theorem uniform_at_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {K : Set Y} (hK : IsCompact K) (P : X × Y → Prop)
    (h : ∀ y ∈ K, ∀ᶠ q in 𝓝 (x,y), P q) : ∀ᶠ u in 𝓝 x, ∀ y ∈ K, P (u,y) := by
  have ht : ∀ᶠ p in 𝓝ˢ ({x} ×ˢ K), P p := by
    rw [eventually_nhdsSet_iff_forall]
    rintro ⟨a,y⟩ ⟨ha,hy⟩
    have : a = x := ha
    subst a
    exact h y hy
  rw [isCompact_singleton.nhdsSet_prod_eq hK,nhdsSet_singleton] at ht
  obtain ⟨A,hA,B,hB,hAB⟩ := Filter.mem_prod_iff.mp ht
  filter_upwards [hA] with u hu
  intro y hy
  exact hAB (show (u,y) ∈ A ×ˢ B from ⟨hu,subset_of_mem_nhdsSet hB hy⟩)

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {x : X} {p : Plane} {a b ε : ℝ}

theorem partial_smooth (f : X → Plane → Y)
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (x,p)) :
    ContDiffAt ℝ ∞ (fun q : X × Plane => fderiv ℝ (f q.1) q.2) (x,p) := by
  apply ContDiffAt.fderiv (f := fun q : X × Plane => f q.1) (g := Prod.snd)
    (n := ∞) _ contDiffAt_snd (by simp)
  exact hf.comp ((x,p),p) (g := Function.uncurry f)
    (f := fun q : (X × Plane) × Plane => (q.1.1,q.2))
    ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)

theorem jets_smooth (f : X → Plane → Y)
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (x,p)) (n : ℕ) :
    ContDiffAt ℝ ∞ (fun q : X × Plane => iteratedFDeriv ℝ n (f q.1) q.2) (x,p) := by
  induction n with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ Plane Y).symm.contDiff.contDiffAt.comp _ hf
  | succ n ih =>
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Plane) Y).symm.contDiff
      |>.contDiffAt.comp _ (partial_smooth (fun u => iteratedFDeriv ℝ n (f u)) ih)

theorem jets_periodic {g : Plane → Y} (hg : IsPeriodic g) (n : ℕ) :
    IsPeriodic (iteratedFDeriv ℝ n g) := by
  have he : (fun p : Plane => g (p + (0,2*π))) = g := by
    funext p
    obtain ⟨u,t⟩ := p
    simpa using hg u t
  intro u t
  simpa only [he, Prod.mk_add_mk,add_zero] using
    (iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := g) n (0,2*π) (u,t)).symm

theorem near_of_family (hab : a < b) (k : ℕ) (hε : 0 < ε) (f : X → Plane → Y)
    (h : ∀ p, ContDiffAt ℝ ∞ (Function.uncurry f) (x,p))
    (hs : ∀ᶠ y in 𝓝 x, ContDiff ℝ ∞ (f y) ∧ IsPeriodic (f y)) :
    ∀ᶠ y in 𝓝 x, Relative.near a b k ε (f y) (f x) := by
  let K := Icc a b ×ˢ Icc (0:ℝ) (2*π)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have h₀ := hs.self_of_nhds
  have hb (n : ℕ) : ∀ᶠ y in 𝓝 x, ∀ p ∈ K,
      ‖iteratedFDeriv ℝ n (f y) p - iteratedFDeriv ℝ n (f x) p‖ < ε := by
    apply uniform_at_compact hK (fun q =>
      ‖iteratedFDeriv ℝ n (f q.1) q.2 - iteratedFDeriv ℝ n (f x) q.2‖ < ε)
    intro p _
    have hc : ContinuousAt (fun q : X × Plane => iteratedFDeriv ℝ n (f x) q.2) (x,p) :=
      ((h₀.1.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).comp
        continuous_snd).continuousAt
    exact ((jets_smooth f (h p) n).continuousAt.sub hc).norm.eventually
      (gt_mem_nhds (by simpa using hε))
  filter_upwards [hs, (eventually_all_finset (Finset.range (k+1))).mpr
    (fun n _ => hb n)] with y hy hbound
  intro n hn p hp
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (Relative.strip_uniqueDiff hab)
    (contDiffAt_infty.mp hy.1.contDiffAt n) hp,
    iteratedFDerivWithin_eq_iteratedFDeriv (Relative.strip_uniqueDiff hab)
    (contDiffAt_infty.mp h₀.1.contDiffAt n) hp]
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos p.2 0
  rw [zero_add] at hm
  have h' := hbound n (Finset.mem_range.mpr <| Nat.lt_succ_of_le hn)
    (p.1,p.2-m • (2*π)) ⟨hp,Ico_subset_Icc_self hm⟩
  simpa only [(jets_periodic hy.2 n p.1).sub_zsmul_eq,
    (jets_periodic h₀.2 n p.1).sub_zsmul_eq] using h'

theorem derivative_periodic {g : Plane → Y} (hg : IsPeriodic g) :
    IsPeriodic (fderiv ℝ g) := by
  have he : (fun p : Plane => g (p + (0,2*π))) = g := by
    funext p
    obtain ⟨u,t⟩ := p
    simpa using hg u t
  intro u t
  have hd : fderiv ℝ (fun p : Plane => g (p + (0,2*π))) (u,t) =
      fderiv ℝ g ((u,t) + (0,2*π)) := fderiv_comp_add_right _
  simpa only [he, Prod.mk_add_mk,add_zero] using hd.symm

theorem immersion_of_family (hab : a < b) (f : X → Surface)
    (h : ∀ p, ContDiffAt ℝ ∞ (Function.uncurry f) (x,p))
    (hs : ∀ᶠ y in 𝓝 x, ContDiff ℝ ∞ (f y) ∧ IsPeriodic (f y))
    (hi : ∀ p, Function.Injective (fderiv ℝ (f x) p)) :
    ∀ᶠ y in 𝓝 x, Relative.immersion a b (f y) := by
  let K := Icc a b ×ˢ Icc (0:ℝ) (2*π)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hb : ∀ᶠ y in 𝓝 x, ∀ p ∈ K, Function.Injective (fderiv ℝ (f y) p) := by
    apply uniform_at_compact hK (fun q => Function.Injective (fderiv ℝ (f q.1) q.2))
    intro p _
    exact (partial_smooth f (h p)).continuousAt.eventually
      (ContinuousLinearMap.isOpen_injective.eventually_mem (hi p))
  filter_upwards [hs,hb] with y hy hb
  intro p hp
  rw [within_deriv hab hy.1 (fun _ _ => rfl) hp]
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos p.2 0
  rw [zero_add] at hm
  have h' := hb (p.1,p.2-m • (2*π)) ⟨hp,Ico_subset_Icc_self hm⟩
  simpa only [(derivative_periodic hy.2 p.1).sub_zsmul_eq] using h'

end Manuscript.Join
