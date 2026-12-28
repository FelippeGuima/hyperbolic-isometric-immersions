import HyperbolicSpace.Definitions
import HyperbolicSpace.Strip

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The domain isometry D and the Euclidean motion on a single cyclic strip.
The permutation acts on the horizontal frame, fixing the radial direction. -/
noncomputable section
open scoped ContDiff Topology
open HyperbolicSpace
namespace Manuscript.Cyclic

variable {r : ℕ}

def cycle (r : ℕ) := (finRotate r).optionCongr

theorem P_apply (Q : Target r ≃ₗᵢ[ℝ] Target r) (v w : Target r) :
    P Q v w = Q w + v := rfl

theorem D_fst (L : ℝ) (p : Point r) : (D r L p).1 = p.1 + L := rfl

theorem D_snd (L : ℝ) (p : Point r) (i : Fin r) :
    (D r L p).2 (finRotate r i) = Real.exp (-L) * p.2 i := by
  change Real.exp (-L) * p.2 ((finRotate r).symm (finRotate r i)) = _
  rw [Equiv.symm_apply_apply]

theorem D_smooth (r : ℕ) (L : ℝ) : ContDiff ℝ ∞ (D r L) := by
  change ContDiff ℝ ∞ (fun p : Point r =>
    (p.1 + L, fun i => Real.exp (-L) * p.2 ((finRotate r).symm i)))
  fun_prop

theorem D_inv_smooth (r : ℕ) (L : ℝ) : ContDiff ℝ ∞ ⇑((D r L)⁻¹) := by
  change ContDiff ℝ ∞ (fun p : Point r =>
    (p.1 - L, fun i => Real.exp L * p.2 (finRotate r i)))
  fun_prop

theorem P_smooth (Q : Target r ≃ₗᵢ[ℝ] Target r) (v : Target r) : ContDiff ℝ ∞ (P Q v) :=
  Q.toContinuousLinearEquiv.contDiff.add contDiff_const

theorem P_inv_smooth (Q : Target r ≃ₗᵢ[ℝ] Target r) (v : Target r) :
    ContDiff ℝ ∞ ⇑((P Q v)⁻¹) :=
  Q.symm.toContinuousLinearEquiv.contDiff.comp (contDiff_id.sub contDiff_const)

theorem power_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {e : Equiv.Perm E}
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ ⇑(e⁻¹)) (k : ℤ) : ContDiff ℝ ∞ ⇑(e ^ k) := by
  induction k using Int.induction_on with
  | zero => rw [zpow_zero]; exact contDiff_id
  | succ n ih => rw [zpow_add,zpow_one]; exact ih.comp he
  | pred n ih => rw [zpow_sub,zpow_one]; exact ih.comp hi

theorem height (L : ℝ) (p : Point r) (k : ℤ) : ((D r L ^ k) p).1 = p.1 + k*L := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm, zpow_add,zpow_one,Equiv.Perm.mul_apply,D_fst,ih]
    push_cast
    ring
  | pred n ih =>
    rw [sub_eq_add_neg,add_comm,zpow_add,zpow_neg,zpow_one,Equiv.Perm.mul_apply]
    change ((D r L ^ (-(n:ℤ))) p).1 - L = _
    rw [ih]
    push_cast
    ring

/-- Powers move every point into the chosen half-open strip. -/
theorem to_strip {L : ℝ} (hL : 0 < L) (p : Point r) :
    ∃ k : ℤ, ((D r L ^ k) p).1 ∈ Set.Ico 0 L := by
  obtain ⟨k,hk⟩ := deck_to_strip hL p
  exact ⟨k,by rw [height]; exact hk⟩

/-- A property invariant under a single motion is invariant under all its powers. -/
theorem power_invariant {E : Type} {e : Equiv.Perm E} {A : E → Prop}
    (h : ∀ p, A (e p) ↔ A p) (k : ℤ) (p : E) : A ((e ^ k) p) ↔ A p := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih => rw [add_comm,zpow_add,zpow_one,Equiv.Perm.mul_apply,h,ih]
  | pred n ih =>
    rw [sub_eq_add_neg,add_comm,zpow_add,zpow_neg,zpow_one,Equiv.Perm.mul_apply]
    exact (h _).symm.trans (by rw [Equiv.Perm.apply_inv_self,ih])

theorem D_frame (L : ℝ) (p : Point r) (i : Axis r) :
    fderiv ℝ (D r L) p (basisVector p i) = basisVector (D r L p) (cycle r i) := by
  let A : Point r →L[ℝ] Point r := (ContinuousLinearMap.fst ℝ ℝ (Fin r → ℝ)).prod
    (ContinuousLinearMap.pi fun j => Real.exp (-L) •
      ((ContinuousLinearMap.proj ((finRotate r).symm j)).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin r → ℝ))))
  have hd : HasFDerivAt (D r L) A p := A.hasFDerivAt.add_const (L, 0) |>.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => Prod.ext rfl (add_zero _).symm)
  rw [hd.fderiv]
  cases i with
  | none => simp [cycle,basisVector,A]; rfl
  | some i =>
    apply Prod.ext
    · rfl
    funext j
    obtain ⟨m,rfl⟩ := (finRotate r).surjective j
    by_cases h : i = m <;> simp [cycle,basisVector,A,h,D_fst,Real.exp_add,mul_comm]

theorem connection_cycle (i j k : Axis r) :
    connection (cycle r i) (cycle r j) (cycle r k) = connection i j k := by
  cases i <;> cases j <;> cases k <;> simp [connection,cycle]

end Manuscript.Cyclic
