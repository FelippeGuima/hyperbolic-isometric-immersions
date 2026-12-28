import HyperbolicPlane.RecursiveGrowth

/-! The extra cancellation specific to the planar curve in §3. Removing
the purely slow product before estimating the centered coefficient
recovers the power of cosh lost in the transverse linear system. -/
noncomputable section
namespace HyperbolicPlane.Profiles.Planar

def slowProduct (a : Coefficients) (n : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.Ico 1 n, dot (a.m j t) (a.m (n-j) t)

def remainderTT (a : Coefficients) (n : ℕ) (p : Plane) :=
  ∑ j ∈ Finset.Ico 1 n,
    (dot (dt (a.U j) p) (y a (n-j) p) + dot (a.m j p.1) (dt (a.U (n-j)) p))

theorem tt_decomposition (a : Coefficients) (n : ℕ) (p : Plane) :
    ttSum a n p = slowProduct a n p.1 + remainderTT a n p := by
  unfold ttSum slowProduct remainderTT
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [y,dot,Pi.add_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem tt_saving {a : Cell → Coefficients} {i : ℕ} (H : RecursiveGrowth a i i) :
    ProfileGrowth (3*(i:ℤ)) (fun c => remainderTT (a c) (i+1)) := by
  apply ProfileGrowth.sum (Finset.Ico 1 (i+1))
  intro r hr
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hr
  exact ((((H.osc r hl (by omega)).derivAxis 0).dot
    (H.slowVelocity (i+1-r) (by omega) (by omega) (by omega))).mono (by omega)).add
    (((H.slow r hl (by omega)).dot ((H.osc (i+1-r) (by omega) (by omega)).derivAxis 0)).mono (by omega))

theorem centered_time_growth {a : Cell → Coefficients} {i : ℕ} (H : RecursiveGrowth a i i) :
    ProfileGrowth (3*(i:ℤ)) (fun c p => ttSum (a c) (i+1) p -
      mean (fun v => ttSum (a c) (i+1) (p.1,v))) := by
  have h := tt_saving H
  convert h.sub h.mean using 1
  funext c p
  have hr : Continuous (fun v => remainderTT (a c) (i+1) (p.1,v)) :=
    (h.smooth c).continuous.comp (continuous_const.prodMk continuous_id)
  simp only [tt_decomposition,CollarRecursion.mean_add continuous_const hr,mean_const,Pi.sub_apply]
  ring

end HyperbolicPlane.Profiles.Planar
