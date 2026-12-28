import Manuscript.Cyclic.Motion

/-! The connection coefficients are invariant under the frame permutation.
Consequently each covariant derivative transforms by the same orthogonal
map on values and a permutation on the frame slots. -/
noncomputable section
open scoped ContDiff Topology
open HyperbolicSpace Filter
namespace Manuscript.Cyclic
variable {r : ℕ} {L : ℝ} {G F : Point r → Target r}
  {Q : Target r ≃ₗᵢ[ℝ] Target r} {v : Target r}

theorem velocity_transport (hs : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G)
    (h : ∀ q, G (D r L q) = Q (F q) + v) (p : Point r) (i : Axis r) :
    velocity G (D r L p) (cycle r i) = Q (velocity F p i) := by
  have hd := ((D_smooth r L).differentiable (by simp) p).hasFDerivAt
  have h₁ := ((hg.differentiable (by simp) (D r L p)).hasFDerivAt.comp p hd)
  have h₂ := (Q.toContinuousLinearEquiv.hasFDerivAt.comp p
    (hs.differentiable (by simp) p).hasFDerivAt).add_const v
  have he : G ∘ D r L = fun q => Q (F q) + v := funext h
  have heq := congrArg (fun A : Point r →L[ℝ] Target r => A (basisVector p i))
    (h₁.unique (he.symm ▸ h₂))
  simp only [ContinuousLinearMap.comp_apply,D_frame] at heq
  exact heq

theorem equivariant_iso (hs : ContDiff ℝ ∞ F)
    (h : ∀ q, F (D r L q) = Q (F q) + v) (p : Point r) :
    (∀ i j, inner ℝ (velocity F (D r L p) i) (velocity F (D r L p) j) = if i = j then 1 else 0) ↔
    (∀ i j, inner ℝ (velocity F p i) (velocity F p j) = if i = j then 1 else 0) := by
  constructor
  · intro H i j
    simpa only [velocity_transport hs hs h,LinearIsometryEquiv.inner_map_map,
      Equiv.apply_eq_iff_eq] using H (cycle r i) (cycle r j)
  · intro H i j
    obtain ⟨i,rfl⟩ := (cycle r).surjective i
    obtain ⟨j,rfl⟩ := (cycle r).surjective j
    simp only [velocity_transport hs hs h,
      LinearIsometryEquiv.inner_map_map,H,Equiv.apply_eq_iff_eq]

theorem normal_transport (hs : ContDiff ℝ ∞ F)
    (h : ∀ q, F (D r L q) = Q (F q) + v) (p : Point r) (w : Target r) :
    normalPart F (D r L p) (Q w) = Q (normalPart F p w) := by
  unfold normalPart
  rw [map_sub,map_sum,← (cycle r).sum_comp
    (fun i => inner ℝ (Q w) (velocity F (D r L p) i) • velocity F (D r L p) i)]
  simp only [velocity_transport hs hs h,LinearIsometryEquiv.inner_map_map,map_smul]

theorem jet_transport (hs : ContDiff ℝ ∞ F)
    (h : ∀ q, F (D r L q) = Q (F q) + v)
    (j : ℕ) (I : Fin (j+2) → Axis r) (p : Point r) :
    formJet F j (cycle r ∘ I) (D r L p) = Q (formJet F j I p) := by
  induction j generalizing p with
  | zero =>
    have he := velocity_transport (v := 0) (L := L) (Q := Q)
      (contDiff_velocity hs (I 1)) (contDiff_velocity hs (cycle r (I 1)))
      (fun q => (velocity_transport hs hs h q (I 1)).trans (add_zero _).symm) p (I 0)
    change normalPart F _ (velocity (fun q => velocity F q (cycle r (I 1))) _ (cycle r (I 0))) = _
    rw [he,normal_transport hs h]
    rfl
  | succ j ih =>
    let J : Fin (j+2) → Axis r := Fin.tail I
    have he := velocity_transport (v := 0) (L := L) (Q := Q)
      (contDiff_formJet hs j J) (contDiff_formJet hs j (cycle r ∘ J))
      (fun q => (ih J q).trans (add_zero _).symm) p (I 0)
    have ht : Fin.tail (cycle r ∘ I) = cycle r ∘ J := rfl
    simp only [formJet,nabla,ht,Function.comp_apply]
    unfold velocity at he
    rw [he,normal_transport hs h,map_sub,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [map_sum]
    symm
    apply Fintype.sum_equiv (cycle r)
    intro b
    rw [connection_cycle,map_smul,← Function.comp_update,ih]

theorem energy_transport (hs : ContDiff ℝ ∞ F)
    (h : ∀ q, F (D r L q) = Q (F q) + v) (j : ℕ) (p : Point r) :
    (∑ I, ‖formJet F j I (D r L p)‖ ^ 2) = ∑ I, ‖formJet F j I p‖ ^ 2 := by
  symm
  apply Fintype.sum_equiv ((Equiv.refl (Fin (j+2))).arrowCongr (cycle r))
  intro I
  change _ = ‖formJet F j (cycle r ∘ I) (D r L p)‖ ^ 2
  rw [jet_transport hs h,LinearIsometryEquiv.norm_map]

end Manuscript.Cyclic
