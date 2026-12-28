import Manuscript.Planar.DefinedFrames
import Review.IndependentInverse

/-!
Comparison of the two versions of the fast-coordinate conclusion in §5.2.
The two frame conventions differ by a factor of two in the mixed column.
The coordinate formulas agree as total functions, so all the subsequent
derivatives agree without a regularity hypothesis on the input family.
-/

open scoped Matrix

namespace HyperbolicPlane.Profiles

private theorem frame_scaling (G : Surface) (p : Plane) :
    frameMatrix G p = IndependentInverse.frame G p * Matrix.diagonal ![1, 1, 1, 2] := by
  ext i j
  rw [Matrix.mul_diagonal]
  fin_cases j <;> simp [frameMatrix, IndependentInverse.frame, mul_comm] <;> rfl

theorem frame_det_agrees (G : Surface) (p : Plane) :
    (frameMatrix G p).det = IndependentInverse.delta G p * 2 := by
  rw [frame_scaling, Matrix.det_mul]
  simp [IndependentInverse.delta, Matrix.det_diagonal, Fin.prod_univ_succ]

private theorem frame_coordinates (G : Surface) (p : Plane) :
    (IndependentInverse.frame G p)⁻¹ *ᵥ (fun i => -dx (dx G) p i) =
      IndependentInverse.frameCoordinates G p := by
  ext i
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul, mul_comm, ← Matrix.cramer_eq_adjugate_mulVec]
  unfold IndependentInverse.frameCoordinates IndependentInverse.delta
  rw [div_eq_mul_inv]
  rfl

/-- The fourth entry is the mixed coefficient, half the coordinate in the
frame whose last column is the unscaled mixed derivative. -/
theorem relation_agrees (G : Surface) (p : Plane) :
    relation G p = ![IndependentInverse.frameCoordinates G p 0,
      IndependentInverse.frameCoordinates G p 1, IndependentInverse.Qtt G p,
      IndependentInverse.Qtx G p] := by
  have h : (Matrix.diagonal (![1, 1, 1, 2] : V 4))⁻¹ =
      Matrix.diagonal ![1, 1, 1, 1/2] := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    fin_cases i <;> norm_num
  rw [relation, frame_scaling, Matrix.mul_inv_rev, ← Matrix.mulVec_mulVec, h,
    frame_coordinates]
  ext i
  rw [Matrix.mulVec_diagonal]
  fin_cases i <;> simp [IndependentInverse.Qtt, IndependentInverse.Qtx, div_eq_mul_inv,
    mul_comm]

private theorem covector_agrees (G : Surface) (p : Plane) :
    covectorNumerator G p = ![IndependentInverse.Zt G p, IndependentInverse.Zx G p] := by
  simp only [covectorNumerator, relation_agrees, Matrix.cons_val_zero,
    Matrix.cons_val_one,
    IndependentInverse.Zt, IndependentInverse.Zx, IndependentInverse.residualT,
    IndependentInverse.residualX, sub_add_eq_sub_sub]
  rfl

theorem clearedCurl_agrees (G : Surface) :
    clearedCurl G = IndependentInverse.clearedCurl G := by
  have hd : detQ G = IndependentInverse.detQ G := by
    ext p
    rw [detQ, relation_agrees]
    rfl
  ext p
  simp only [clearedCurl, hd, covector_agrees]
  rfl

theorem curlSum_agrees (J : ℕ) (G : Surface) (p : Plane) :
    (∑ j ∈ Finset.range (J+1), (mixedD 0 j (clearedCurl G) p)^2) =
      IndependentInverse.curlSum J G p := by
  rw [clearedCurl_agrees]
  rfl

/-- Each pair of closed end cells is tested on the same independent strip.
The first pair has index zero in the cell convention. -/
theorem onStrip_ends (n : ℕ) (t : ℝ) :
    IndependentInverse.onStrip (n+1) t ↔ belongs (.positive n) t ∨ belongs (.negative n) t := by
  change ((n:ℝ)+1)*width ≤ |t| ∧ |t| ≤ (n+2)*width ↔
    ((n:ℝ)+1)*width ≤ t ∧ t ≤ (n+2)*width ∨
    ((n:ℝ)+1)*width ≤ -t ∧ -t ≤ (n+2)*width
  have hw : 0 < width := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hl : 0 ≤ ((n:ℝ)+1)*width := by positivity
  constructor
  · intro h
    rcases le_total 0 t with ht | ht
    · left
      rwa [abs_of_nonneg ht] at h
    · right
      rwa [abs_of_nonpos ht] at h
  · rintro (h | h)
    · rwa [abs_of_nonneg (hl.trans h.1)]
    · rwa [abs_of_nonpos (neg_nonneg.mp (hl.trans h.1))]

private theorem strip_tests (N : ℕ) (G : Surface) (P : Surface → Plane → Prop) :
    (∀ cell (p : Plane), belongs cell p.1 → P (fastMap G N cell) p) ↔
      ∀ strip (p : Plane), IndependentInverse.onStrip strip p.1 →
        P (IndependentInverse.angular G (IndependentInverse.frequency N strip)) p := by
  have hc : fastMap G N .center = IndependentInverse.angular G (IndependentInverse.frequency N 0) := by
    funext p
    simp [fastMap, multiplier, IndependentInverse.angular, IndependentInverse.frequency]
  have he (n : ℕ) : fastMap G N (.positive n) =
      IndependentInverse.angular G (IndependentInverse.frequency N (n+1)) := by
    funext p
    simp [fastMap, multiplier, IndependentInverse.angular, IndependentInverse.frequency]
  constructor
  · intro h strip p hp
    cases strip with
    | zero => rw [← hc]; exact h .center p hp
    | succ n =>
      rw [← he]
      rcases (onStrip_ends n _).mp hp with hpos | hneg
      · exact h (.positive n) p hpos
      · exact h (.negative n) p hneg
  · intro h cell p hp
    cases cell with
    | center => rw [hc]; exact h 0 p hp
    | positive n =>
      rw [he]
      exact h (n+1) p ((onStrip_ends n _).mpr (.inl hp))
    | negative n =>
      change P (fastMap G N (.positive n)) p
      rw [he]
      exact h (n+1) p ((onStrip_ends n _).mpr (.inr hp))

/-- The displayed estimate alone, with identical order, constant and thresholds. -/
theorem agreementFiniteEstimate (F : Family) :
    FiniteTypeConclusion F ↔ IndependentInverse.typeEstimate F := by
  unfold FiniteTypeConclusion IndependentInverse.typeEstimate
  simp only [curlSum_agrees]
  exact exists_congr fun J => exists_congr fun η => and_congr_right fun _ =>
    forall_congr' fun L => forall_congr' fun _ => exists_congr fun _ =>
      and_congr_right fun _ => forall_congr' fun N => forall_congr' fun _ =>
        strip_tests N (F L N) (fun G p => η ≤ IndependentInverse.curlSum J G p)

private theorem defined_frames_agree (F : Family) :
    DefinedFrames F ↔ ∀ L ≥ 4, ∃ N₀ ≥ 1, ∀ N ≥ N₀, ∀ strip (p : Plane),
      IndependentInverse.onStrip strip p.1 →
        IndependentInverse.delta
          (IndependentInverse.angular (F L N) (IndependentInverse.frequency N strip)) p ≠ 0 := by
  unfold DefinedFrames
  have h2 (x : ℝ) : x * 2 ≠ 0 ↔ x ≠ 0 := by simp
  simp only [frame_det_agrees, h2]
  exact forall_congr' fun L => forall_congr' fun _ => exists_congr fun _ =>
    and_congr_right fun _ => forall_congr' fun N => forall_congr' fun _ =>
      strip_tests N (F L N) (fun G p => IndependentInverse.delta G p ≠ 0)

/-- For a fixed family, the guarded conclusion combines the estimate with
definedness of the fast frame, using the larger of their two thresholds. -/
theorem agreementFinite (F : Family) :
    (FiniteTypeConclusion F ∧ DefinedFrames F) ↔ IndependentInverse.typeConclusion F := by
  rw [agreementFiniteEstimate, defined_frames_agree]
  constructor
  · rintro ⟨⟨J, η, hη, h⟩, hd⟩
    refine ⟨J, η, hη, fun L hL => ?_⟩
    obtain ⟨n, hn, hb⟩ := h L hL
    obtain ⟨m, _, hm⟩ := hd L hL
    refine ⟨max n m, hn.trans (le_max_left _ _), fun N hN strip p hp => ?_⟩
    exact ⟨hm N ((le_max_right _ _).trans hN) strip p hp,
      hb N ((le_max_left _ _).trans hN) strip p hp⟩
  · intro h
    refine ⟨h.estimate, ?_⟩
    obtain ⟨_, _, _, h⟩ := h
    intro L hL
    obtain ⟨n, hn, hb⟩ := h L hL
    exact ⟨n, hn, fun N hN strip p hp => (hb N hN strip p hp).1⟩

end HyperbolicPlane.Profiles
