import HyperbolicSpace.Definitions
import Manuscript.Join.Geometry

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The translates over successive radial periods have the very same
germ on each seam, including at the angular endpoints. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff Real
open HyperbolicSpace.Annulus HyperbolicSpace.Ribbon

namespace Manuscript.Join

variable {J : Surface} {δ l k m S T : ℝ}

theorem segment_trans {M : ℕ}
    (h₁ : segment δ l k (M * (2*π*δ))) (h₂ : segment δ k m S)
    (hk : flatReference δ (bent δ k)) (hm : flatReference δ (bent δ m)) :
    segment δ l m (M * (2*π*δ) + S) := by
  let T := M * (2*π*δ)
  obtain ⟨A,hA,hAp,hAe,hAv,r,hr,hrT,hAl,hAr⟩ := h₁
  obtain ⟨B,hB,hBp,hBe,hBv,s,hs,hsS,hBl,hBr⟩ := h₂
  change r < T at hrT
  change ∀ u, T-r < u → ∀ t, A (u,t) = bent δ k (u,t) at hAr
  let C : Surface := fun p => B (p-(T,0))
  have hC : ContDiff ℝ ∞ C := hB.comp (contDiff_id.sub contDiff_const)
  have hCv (p : Plane) : validAt C p := validAt.translate _ (hBv _)
  have hCeq (u t : ℝ) : C (u,t) = B (u-T,t) := by simp [C]
  have hCl (u t : ℝ) (hu : u < T + s) : C (u,t) = bent δ k (u,t) := by
    rw [hCeq, hBl _ (by linarith)]
    exact (hk.2.2.2.1 t).sub_nat_mul_eq (x := u) M
  let F : Surface := fun p => if p.1 ≤ T then A p else C p
  have hlocal (p : Plane) : ContDiffAt ℝ ∞ F p ∧ validAt F p := by
    by_cases hp : p.1 ≤ T
    · have e : F =ᶠ[𝓝 p] A := by
        filter_upwards [continuousAt_fst.eventually (gt_mem_nhds (show p.1 < T+s by linarith))]
          with q hq
        change q.1 < T+s at hq
        unfold F
        split_ifs with hu
        · rfl
        · exact (hCl q.1 q.2 hq).trans (hAr q.1 (by linarith) q.2).symm
      exact ⟨hA.contDiffAt.congr_of_eventuallyEq e, (hAv p).congr e⟩
    · have e : F =ᶠ[𝓝 p] C := by
        filter_upwards [continuousAt_fst.eventually (lt_mem_nhds (lt_of_not_ge hp))]
          with q hq using if_neg (not_le.mpr hq)
      exact ⟨hC.contDiffAt.congr_of_eventuallyEq e, (hCv p).congr e⟩
  refine ⟨F, contDiff_iff_contDiffAt.mpr (fun p => (hlocal p).1), ?_, ?_,
    fun p => (hlocal p).2, min r s, lt_min hr hs, ?_, ?_, ?_⟩
  · intro u t
    change F (u,t+2*π) = F (u,t)
    simp only [F,hCeq]
    split_ifs
    · exact hAp u t
    · exact hBp (u-T) t
  · rintro ⟨u,t⟩ i
    change F (u,-t) i = reflectionSign i * F (u,t) i
    simp only [F,hCeq]
    split_ifs
    · exact hAe (u,t) i
    · exact hBe (u-T,t) i
  · change min r s < T + S
    linarith [min_le_left r s]
  · intro u hu t
    exact (if_pos ((lt_min_iff.mp hu).1.trans hrT).le : F (u,t) = A (u,t)).trans
      (hAl u (lt_min_iff.mp hu).1 t)
  · intro u hu t
    change T+S - min r s < u at hu
    have hg : T < u := by linarith [min_le_right r s]
    rw [show F (u,t) = C (u,t) from if_neg hg.not_ge,hCeq,
      hBr _ (by linarith [min_le_right r s])]
    exact (hm.2.2.2.1 t).sub_nat_mul_eq (x := u) M

theorem flat_result (h : ContDiff ℝ ∞ J) (hT : 0 < T) (hv : ∀ p, validAt J p) :
    Annular.flatOn T J ∧ Annular.nondegenerateOn T J := by
  have hs : Annular.strip T = Relative.strip 0 T := by ext; simp [Annular.strip, Relative.strip]
  have he {K : Surface} (hk : ContDiff ℝ ∞ K) {p : Plane} (hp : p ∈ Annular.strip T) :
      fderivWithin ℝ K (Annular.strip T) p = fderiv ℝ K p := by
    rw [hs] at hp ⊢
    exact within_deriv hT hk (fun _ _ => rfl) hp
  have eu : EqOn (Annular.radial T J) (du J) (Annular.strip T) :=
    fun _ hp => by rw [Annular.radial, he h hp]; rfl
  have ea : EqOn (Annular.angular T J) (da J) (Annular.strip T) :=
    fun _ hp => by rw [Annular.angular, he h hp]; rfl
  refine ⟨⟨h.contDiffOn, ?_⟩, ?_⟩
  · intro p hp
    unfold Annular.flatMetricOn
    rw [he h hp]
    exact ⟨(hv p).1,(hv p).1.injective⟩
  · intro p hp
    have hu := (fderivWithin_congr eu (eu hp) (𝕜 := ℝ)).trans (he (du_smooth h) hp)
    have ha := (fderivWithin_congr ea (ea hp) (𝕜 := ℝ)).trans (he (da_smooth h) hp)
    simp only [Annular.normal, Annular.radial, Annular.angular] at *
    rw [hu,ha,he h hp]
    exact (hv p).2

theorem segment_ends (h : segment δ 0 (π/2) T) : ∃ J : Surface, Annular.flatJoin δ T J := by
  obtain ⟨J,hJ,hp,he,hv,r,hr,hrT,hl,hu⟩ := h
  obtain ⟨hf,hn⟩ := flat_result hJ (hr.trans hrT) hv
  refine ⟨J,fun u _ t => hp u t,?_,hf,hn,r,hr,hrT,
    fun u _ h t => (hl u h t).trans (first_ribbon ..),
    fun u _ h t => (hu u h t).trans (last_ribbon ..)⟩
  intro u _ t
  funext i
  change J (reflect (u,t)) i = _
  rw [he]
  fin_cases i <;> simp [reflectionSign,reflect4]

theorem open_steps (h : localStep δ) (l : Angles) :
    ∃ A : Set Angles, IsOpen A ∧ l ∈ A ∧ ∀ x ∈ A, ∀ y ∈ A, segment δ x y (2*π*δ) := by
  have he := h l l.property
  rw [nhds_prod_eq] at he
  obtain ⟨U,hu,V,hv,he'⟩ := mem_prod_iff.mp he
  obtain ⟨W,hw,ho,hl⟩ := mem_nhds_iff.mp (inter_mem hu hv)
  refine ⟨Subtype.val ⁻¹' W, ho.preimage continuous_subtype_val, hl, ?_⟩
  intro x hx y hy
  exact he' (show ((x : ℝ),(y : ℝ)) ∈ U ×ˢ V from ⟨(hw hx).1,(hw hy).2⟩)
    x.property y.property

theorem subdivide (h : localStep δ)
    (href : ∀ l ∈ Icc (0:ℝ) (π/2), flatReference δ (bent δ l)) :
    ∃ M : ℕ, 0 < M ∧ ∃ J : Surface, Annular.flatJoin δ (M * (2*π*δ)) J := by
  choose A ho hl hs using open_steps h
  have hc : (univ : Set Angles) ⊆ ⋃ i, A i := fun x _ => mem_iUnion.mpr ⟨x,hl x⟩
  obtain ⟨t,ht,hmono,⟨N,hN⟩,hcover⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc (by positivity : (0:ℝ) ≤ π/2) ho hc
  have hstep (i : ℕ) : segment δ (t i) (t (i+1)) (2*π*δ) := by
    obtain ⟨j,hj⟩ := hcover i
    have hi := hmono (Nat.le_succ i)
    exact hs j _ (hj (left_mem_Icc.mpr hi)) _ (hj (right_mem_Icc.mpr hi))
  have hall (i : ℕ) : segment δ 0 (t (i+1)) (↑(i+1 : ℕ) * (2*π*δ)) := by
    induction i with
    | zero => simpa [ht] using hstep 0
    | succ i ih =>
      convert segment_trans ih (hstep (i+1)) (href _ (t _).property) (href _ (t _).property)
        using 1
      push_cast
      ring
  have hend := hall N
  rw [hN _ (Nat.le_succ _)] at hend
  exact ⟨N+1,Nat.succ_pos _,segment_ends hend⟩

end Manuscript.Join
