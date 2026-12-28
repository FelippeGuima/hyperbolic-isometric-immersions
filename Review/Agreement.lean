import Review.IndependentA
import Review.IndependentB
import HyperbolicPlane.ReviewedDefinitions
import HyperbolicSpace.Definitions

open scoped ContDiff

namespace HyperbolicSpace

theorem agreementA : HyperbolicPlane.MainStatement ↔ IndependentA.theoremA := by
  constructor
  · rintro ⟨F, hA, he, hp, hm⟩
    exact ⟨F, fun p _ => hA p, he, fun _ h => hp.isCompact_preimage h, hm⟩
  · rintro ⟨F, hA, he, hp, hm⟩
    exact ⟨F, fun p => hA p trivial, he,
      isProperMap_iff_isCompact_preimage.mpr ⟨he.continuous, fun {_} => hp _⟩, hm⟩

variable {r : ℕ} (F : Point r → Target r)

theorem frame_agrees (p : Point r) (i : Axis r) :
    basisVector p i = IndependentB.frame p i := by cases i <;> rfl

theorem velocity_agrees (p : Point r) (i : Axis r) :
    velocity F p i = IndependentB.tangent F p i := by
  rw [velocity, IndependentB.tangent, frame_agrees]

theorem normal_agrees (p : Point r) (v : Target r) :
    normalPart F p v = IndependentB.normal F p v := by
  simp only [normalPart, IndependentB.normal, velocity_agrees]

theorem connection_agrees (i j k : Axis r) :
    connection i j k = IndependentB.gamma i j k := by cases i <;> cases j <;> cases k <;> rfl

theorem components_agree (j : ℕ) (I : Fin (j+2) → Axis r) (p : Point r) :
    formJet F j I p = IndependentB.alphaDeriv F j p I := by
  induction j generalizing p with
  | zero =>
    simp only [formJet, IndependentB.alphaDeriv, secondForm, IndependentB.alpha,
      normal_agrees, velocity_agrees, frame_agrees]
  | succ j ih =>
    simp only [formJet, IndependentB.alphaDeriv, nabla, IndependentB.covariant,
      normal_agrees, frame_agrees, connection_agrees]
    have e (J : Fin (j+2) → Axis r) :
        formJet F j J = fun q => IndependentB.alphaDeriv F j q J := funext (ih J)
    simp only [e]

theorem bounds_agree : BoundedForm F ↔ IndependentB.boundedGeometry F := by
  constructor
  · intro h j
    obtain ⟨C, hC⟩ := h j
    refine ⟨C + 1, fun p I => ?_⟩
    rw [← components_agree]
    have hI := Finset.single_le_sum
      (f := fun J => ‖formJet F j J p‖ ^ 2) (fun J _ => sq_nonneg _) (Finset.mem_univ I)
    nlinarith [hI.trans (hC p), sq_nonneg (‖formJet F j I p‖ - 1)]
  · intro h j
    obtain ⟨C, hC⟩ := h j
    refine ⟨∑ _I : Fin (j + 2) → Axis r, C^2, fun p => Finset.sum_le_sum fun I _ => ?_⟩
    rw [components_agree]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC p I) _

theorem agreementB : ImmersionStatement ↔ IndependentB.theoremB := by
  simp only [ImmersionStatement, IndependentB.theoremB, bounds_agree,
    Isometric, IndependentB.isometric, velocity_agrees]

end HyperbolicSpace
