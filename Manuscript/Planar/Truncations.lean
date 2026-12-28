import Manuscript.Planar.Collars

/-! Stability of the finite coefficient arrays through their prescribed degrees (§3.2). -/
noncomputable section
namespace HyperbolicPlane.Profiles.Planar

/-- Later recursion steps never replace a slow coefficient through the old truncation. -/
theorem slow_stable (g : Geometry) {n L j : ℕ} (hn : n ≤ L) (hj : j ≤ n) :
    (coefficients g L).m j = (coefficients g n).m j := by
  induction L, hn using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    simpa only [coefficients, Function.update_of_ne (show j ≠ k+1 by omega)] using ih

/-- The oscillation of degree n+1 has already been constructed at level n. -/
theorem oscillation_stable (g : Geometry) {n L j : ℕ} (hn : n ≤ L) (hj : j ≤ n+1) :
    (coefficients g L).U j = (coefficients g n).U j := by
  induction L, hn using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    simpa only [coefficients, Function.update_of_ne (show j ≠ k+1+1 by omega)] using ih

theorem y_stable (g : Geometry) {n L j : ℕ} (hn : n ≤ L) (hj : j ≤ n) :
    y (coefficients g L) j = y (coefficients g n) j := by
  funext p; unfold y
  rw [slow_stable g hn hj, oscillation_stable g hn (by omega : j ≤ n+1)]

theorem x_stable (g : Geometry) {n L j : ℕ} (hn : n ≤ L) (hj : j ≤ n) :
    x (coefficients g L) j = x (coefficients g n) j := by
  unfold x; rw [oscillation_stable g hn (by omega : j+1 ≤ n+1)]

theorem sums_stable (g : Geometry) {n L i : ℕ} (hn : n ≤ L) (hi : i ≤ n+1) :
    ttSum (coefficients g L) i = ttSum (coefficients g n) i ∧
    txSum (coefficients g L) i = txSum (coefficients g n) i ∧
    xxSum (coefficients g L) i = xxSum (coefficients g n) i := by
  constructor
  · funext p
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hj1,hj2⟩ := Finset.mem_Ico.mp hj
    rw [y_stable g hn (by omega : j ≤ n), y_stable g hn (by omega : i-j ≤ n)]
  constructor
  · funext p
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hj1,hj2⟩ := Finset.mem_Ico.mp hj
    rw [y_stable g hn (by omega : j ≤ n), x_stable g hn (by omega : i-j ≤ n)]
  · funext p
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hj1,hj2⟩ := Finset.mem_Ico.mp hj
    rw [x_stable g hn (by omega : j ≤ n), x_stable g hn (by omega : i-j ≤ n)]

/-- Immediately after the new oscillation has been installed, its slow data and all
earlier oscillations still coincide with the intermediate state of the step. -/
theorem step_prefix (g : Geometry) (n : ℕ) {L : ℕ} (hL : n+1 ≤ L) :
    let b := CollarRecursion.withSlow g (coefficients g n) (n+1)
    (∀ j ≤ n+1, (coefficients g L).m j = b.m j) ∧
    (∀ j ≤ n+1, (coefficients g L).U j = b.U j) := by
  exact ⟨fun j hj => slow_stable g hL hj, fun j hj => oscillation_stable g (by omega : n ≤ L) hj⟩

end HyperbolicPlane.Profiles.Planar
