import HyperbolicPlane.ReciprocalGrowth

/-! Uniform bounds for both Gram inverses in the recursive slow and tangent solves. -/
noncomputable section
open scoped ContDiff Matrix
namespace HyperbolicPlane.Profiles
namespace ProfileGrowth

theorem det₂ {A : Cell → Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, ProfileGrowth 0 (fun c p => A c p i j)) :
    ProfileGrowth 0 (fun c p => (A c p).det) := by
  simp only [Matrix.det_fin_two]
  exact ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))

theorem inv₂ {A : Cell → Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, ProfileGrowth 0 (fun c p => A c p i j)) (hn : ∀ c p, (A c p).det ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) (hm : ∀ c p, belongs c p.1 → δ ≤ |(A c p).det|) (i j : Fin 2) :
    ProfileGrowth 0 (fun c p => (A c p)⁻¹ i j) := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_apply]
  have hB : ProfileGrowth 0 (fun c p => ((A c p).updateRow j (Pi.single i 1)).det) := by
    apply det₂
    intro k l
    by_cases he : k=j
    · subst k; simp only [Matrix.updateRow_self]; exact const _
    · simpa [Matrix.updateRow_ne he] using hA k l
  exact ((det₂ hA).inv_bounded hn hδ hm).mul hB

theorem gramDual {u v : Cell → Plane → V 4} (hu : ProfileGrowth 0 u) (hv : ProfileGrowth 0 v)
    (hn : ∀ c p, (gramPair (u c p) (v c p)).det ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hm : ∀ c p, belongs c p.1 → δ ≤ |(gramPair (u c p) (v c p)).det|) (a b : ℝ) :
    ProfileGrowth 0 (fun c p => dualCombination (u c p) (v c p) a b) := by
  let A := fun c p => gramPair (u c p) (v c p)
  have hA (i j : Fin 2) : ProfileGrowth 0 (fun c p => A c p i j) := by
    fin_cases i <;> fin_cases j
    · exact hu.dot hu
    · exact hu.dot hv
    · exact hv.dot hu
    · exact hv.dot hv
  let w := fun c p => (A c p)⁻¹ *ᵥ ![a,b]
  have hw : ProfileGrowth 0 w := matVec (inv₂ hA hn hδ hm) (const ![a,b])
  exact ((hw.component 0).smul hu).add ((hw.component 1).smul hv)

end ProfileGrowth

theorem seed_time_profile (s : Seed) (c : ℝ) (n : ℕ) :
    ProfileGrowth 0 (fun _ (p : Plane) => iteratedDeriv n (seedY s c) p.1) := by
  have hs : ContDiff ℝ ∞ (iteratedDeriv n (seedY s c)) := by
    induction n with
    | zero => simpa using seedY_smooth s c
    | succ n ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2
  apply ProfileGrowth.timeLift (fun _ => hs)
  intro j
  have he : iteratedDeriv j (iteratedDeriv n (seedY s c)) = iteratedDeriv (j+n) (seedY s c) := by
    induction j with
    | zero => simp
    | succ j ih => rw [iteratedDeriv_succ,ih, Nat.succ_add,iteratedDeriv_succ]
  obtain ⟨C,hC,h⟩ := seedY_jets_bounded s c (j+n)
  exact ⟨C,hC,fun _ t _ => by simpa [he] using h t⟩

/-- The time derivatives of the two coefficient columns of each Gram solve are
uniformly bounded on the whole real line. -/
theorem seed_gram_duals (s : Seed) {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    ProfileGrowth 0 (fun _ (p : Plane) => dualCombination (seedY s c p.1) (c • e₁) a b) ∧
    ProfileGrowth 0 (fun _ (p : Plane) => dualCombination (seedY s c p.1) (deriv (seedY s c) p.1) a b) := by
  have hY : ProfileGrowth 0 (fun _ (p : Plane) => seedY s c p.1) := by simpa using seed_time_profile s c 0
  have hC : ProfileGrowth 0 (fun _ (p : Plane) => deriv (seedY s c) p.1) := by simpa using seed_time_profile s c 1
  have ht := gramPair_translation_bound s c
  have htpos := mul_pos (sq_pos_of_pos s.b_range.1) (sq_pos_of_pos hc)
  obtain ⟨δ,hδ,hm⟩ := gramPair_curvature_uniform s
  exact ⟨hY.gramDual (ProfileGrowth.const (c • e₁)) (fun _ p => (htpos.trans_le (ht p.1)).ne') htpos
      (fun _ p _ => (ht p.1).trans (le_abs_self _)) a b,
    hY.gramDual hC (fun _ p => (hδ.trans_le (hm c p.1)).ne') hδ
      (fun _ p _ => (hm c p.1).trans (le_abs_self _)) a b⟩

end HyperbolicPlane.Profiles
