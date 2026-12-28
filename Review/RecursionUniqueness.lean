import Review.RecursionTangent

/-! Uniqueness at all positive orders through the specified truncation.
The first profile is a centered primitive. At every later order we
determine the first two coordinates before comparing the two normal
projections, since the normal forcing uses the tangent velocity. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Filter Set Topology
open scoped ContDiff Real RealInnerProductSpace Matrix
open HyperbolicPlane.Profiles
open HyperbolicPlane.Profiles.Planar
namespace IndependentInverse.Recursion
variable {c Ω : ℝ} {χ root : ℝ → ℝ} {b L i N : ℕ} {t : ℝ}



variable {P Q : Profiles} {v : Surface}

def SameU (b : ℕ) (P Q : Profiles) (i : ℕ) :=
  ∀ t, onStrip b t → ∀ θ, P.U i (t,θ) = Q.U i (t,θ)

def SameM (b : ℕ) (P Q : Profiles) (i : ℕ) :=
  ∀ t, onStrip b t → P.m i t = Q.m i t

theorem reg (h : profileRecursion c v L b P) (hi : 1 ≤ i) (hL : i ≤ L) :
    regular_on b (P.U i) := by
  intro t ht
  obtain ⟨_,_,hu,_,hm,_⟩ := (h t ht).2 i hi hL
  exact ⟨hu,hm⟩

theorem sameDt (hp : regular_on b (P.U i)) (hq : regular_on b (Q.U i)) (he : SameU b P Q i)
    (ht : onStrip b t) (θ : ℝ) : Dt (P.U i) (t,θ) = Dt (Q.U i) (t,θ) :=
  deriv_uniq ht (hp.time ht θ) (hq.time ht θ) (fun s hs => he s hs θ)

theorem sameDx (hp : regular_on b (P.U i)) (hq : regular_on b (Q.U i)) (he : SameU b P Q i)
    (ht : onStrip b t) (θ : ℝ) : Dx (P.U i) (t,θ) = Dx (Q.U i) (t,θ) := by
  have H : (fun u => P.U i (t,u)) = fun u => Q.U i (t,u) := funext (he t ht)
  exact (hp.angle ht θ).deriv.symm.trans ((congrArg (fun z => deriv z θ) H).trans
    (hq.angle ht θ).deriv)

def SameBelow (A B : ℕ → Surface) (i : ℕ) (t : ℝ) :=
  ∀ j, 1 ≤ j → j < i → ∀ θ, A j (t,θ) = B j (t,θ)

theorem conv {A B A' B' : ℕ → Surface} (ha : SameBelow A A' i t)
    (hb : SameBelow B B' i t) (θ : ℝ) :
    convolution A B i (t,θ) = convolution A' B' i (t,θ) := by
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Ico.mp hj
  rw [ha j hj₁ hj₂,hb (i-j) (by omega) (by omega)]

theorem slow_unique (h : fixedData c χ root)
    (hp : profileRecursion c v L b P) (hq : profileRecursion c v L b Q)
    (hi : 1 ≤ i) (hL : i ≤ L) (ht : onStrip b t)
    (hy : SameBelow (Ycoef c P) (Ycoef c Q) i t)
    (hx : SameBelow (Xcoef c v P) (Xcoef c v Q) i t) (hu : SameU b P Q i) :
    P.m i t = Q.m i t := by
  obtain ⟨_,hp₁,_,_,_,⟨hp₂,hp₃⟩,_⟩ := (hp t ht).2 i hi hL
  obtain ⟨_,hq₁,_,_,_,⟨hq₂,hq₃⟩,_⟩ := (hq t ht).2 i hi hL
  have hdt := sameDt (reg hp hi hL) (reg hq hi hL) hu ht
  have hB (θ : ℝ) : Xcoef c v P 0 (t,θ) = Xcoef c v Q 0 (t,θ) := rfl
  simp only [conv hy hy,conv hy hx,hdt,hB] at hp₂ hp₃
  have he₀ : P.m i t 0 = Q.m i t 0 := mul_left_cancel₀ h.1.ne' (hp₃.trans hq₃.symm)
  have he := mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (hp₂.trans hq₂.symm)
  rw [Y_agrees] at he
  have hpY := IndependentApproximation.Y_planar c t
  simp [PiLp.inner_apply,Fin.sum_univ_four,he₀,hpY.1,hpY.2] at he
  have he₁ : P.m i t 1 = Q.m i t 1 :=
    he.resolve_right (IndependentApproximation.q_pos h.1 h.2.1 t).ne'
  ext j
  fin_cases j
  · exact he₀
  · exact he₁
  · exact hp₁.1.trans hq₁.1.symm
  · exact hp₁.2.trans hq₁.2.symm

theorem next_unique (h : fixedData c χ root) (hΩ : 0 < Ω)
    (hp : profileRecursion c (V c χ root Ω b) L b P)
    (hq : profileRecursion c (V c χ root Ω b) L b Q)
    (hi : 1 ≤ i) (hL : i < L)
    (hy : ∀ t, onStrip b t → SameBelow (Ycoef c P) (Ycoef c Q) (i+1) t)
    (hx : ∀ t, onStrip b t → SameBelow (Xcoef c (V c χ root Ω b) P)
      (Xcoef c (V c χ root Ω b) Q) i t) :
    SameU b P Q (i+1) := by
  let v := V c χ root Ω b
  have hp' (s : ℝ) (hs : onStrip b s) : nextProfile c v P i s :=
    ((hp s hs).2 i hi hL.le).2.2.2.2.2.2 hL
  have hq' (s : ℝ) (hs : onStrip b s) : nextProfile c v Q i s :=
    ((hq s hs).2 i hi hL.le).2.2.2.2.2.2 hL
  have rp := reg hp (i := i+1) (by omega) hL
  have rq := reg hq (i := i+1) (by omega) hL
  have hpair (s : ℝ) (hs : onStrip b s) (θ : ℝ) :
      ⟪Y c s,Dx (P.U (i+1)) (s,θ)⟫ = ⟪Y c s,Dx (Q.U (i+1)) (s,θ)⟫ ∧
      ⟪Y c s,Dt (P.U (i+1)) (s,θ)⟫ = ⟪Y c s,Dt (Q.U (i+1)) (s,θ)⟫ := by
    obtain ⟨_,_,_,_,h₁⟩ := hp' s hs
    obtain ⟨_,_,_,_,h₂⟩ := hq' s hs
    have hY := hy s hs
    have hB : Xcoef c v P 0 (s,θ) = Xcoef c v Q 0 (s,θ) := rfl
    have hY' : SameBelow (Ycoef c P) (Ycoef c Q) i s :=
      fun j hj hj' => hY j hj (by omega)
    constructor
    · rw [(h₁ θ).1,(h₂ θ).1,hB,hY i hi (Nat.lt_succ_self i),conv hY' (hx s hs)]
    · rw [(h₁ θ).2.1,(h₂ θ).2.1]
      simp only [conv hY hY]
  intro t ht
  have hT := tangent_unique h.1 h.2.1 rp rq (fun s hs θ => (hpair s hs θ).1)
    (fun s hs θ => (hpair s hs θ).2) ht
  have hdx (θ : ℝ) : Dx (P.U (i+1)) (t,θ) 0 = Dx (Q.U (i+1)) (t,θ) 0 ∧
      Dx (P.U (i+1)) (t,θ) 1 = Dx (Q.U (i+1)) (t,θ) 1 := by
    have he (j : Fin 4) (hj : ∀ u, P.U (i+1) (t,u) j = Q.U (i+1) (t,u) j) :
        Dx (P.U (i+1)) (t,θ) j = Dx (Q.U (i+1)) (t,θ) j := by
      let A := EuclideanSpace.proj (𝕜 := ℝ) j
      have h₁ := A.hasFDerivAt.comp_hasDerivAt θ (rp.angle ht θ)
      have h₂ := A.hasFDerivAt.comp_hasDerivAt θ (rq.angle ht θ)
      have e : A ∘ (fun u => P.U (i+1) (t,u)) = A ∘ (fun u => Q.U (i+1) (t,u)) := funext hj
      rw [e] at h₁
      exact h₁.unique h₂
    exact ⟨he 0 (fun u => (hT u).1),he 1 (fun u => (hT u).2)⟩
  obtain ⟨u,hu,hu',hu₀,hu₁⟩ := hp' t ht
  obtain ⟨w,hw,hw',hw₀,hw₁⟩ := hq' t ht
  have hxx := conv (hx t ht) (hx t ht)
  have hdx₀ (θ : ℝ) := (hdx θ).1
  have hpr : u = w := by
    apply projection_unique h hΩ ht hu hu' hw hw'
    refine hu₀.trans (Eq.trans ?_ hw₀.symm)
    simp only [v,hxx,hdx₀]
  subst w
  apply first_unique rp rq ht
  intro θ
  have hn := (hu₁ θ).2.2
  have hn' := (hw₁ θ).2.2
  simp only [v,hxx,hdx₀] at hn
  have ne := hn.trans hn'.symm
  ext j
  fin_cases j
  · exact (hdx θ).1
  · exact (hdx θ).2
  · simpa [normalPart] using congrArg (fun a : Ambient => a 2) ne
  · simpa [normalPart] using congrArg (fun a : Ambient => a 3) ne

theorem profiles_unique (h : fixedData c χ root) (hΩ : 0 < Ω)
    (hp : profileRecursion c (V c χ root Ω b) L b P)
    (hq : profileRecursion c (V c χ root Ω b) L b Q)
    (hi : 1 ≤ i) (hL : i ≤ L) : SameU b P Q i ∧ SameM b P Q i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hY (s : ℝ) (hs : onStrip b s) : SameBelow (Ycoef c P) (Ycoef c Q) i s := by
      intro j hj hji θ
      obtain ⟨hu,hm⟩ := ih j hji hj (by omega)
      rw [Ycoef,Ycoef,if_neg (by omega : j ≠ 0),if_neg (by omega : j ≠ 0),
        hm s hs,sameDt (reg hp hj (by omega)) (reg hq hj (by omega)) hu hs]
    have hX (k : ℕ) (hk : k ≤ i) (hu : ∀ j, 1 ≤ j → j ≤ k → SameU b P Q j)
        (s : ℝ) (hs : onStrip b s) :
        SameBelow (Xcoef c (V c χ root Ω b) P) (Xcoef c (V c χ root Ω b) Q) k s := by
      intro j hj hjk θ
      have hu' := hu (j+1) (by omega) hjk
      rw [Xcoef,Xcoef,if_neg (by omega : j ≠ 0),if_neg (by omega : j ≠ 0)]
      exact sameDx (reg hp (by omega) (by omega)) (reg hq (by omega) (by omega)) hu' hs θ
    have hU : SameU b P Q i := by
      cases i with
      | zero => omega
      | succ n =>
        rcases Nat.eq_zero_or_pos n with rfl|hn
        · intro t ht
          exact first_unique (reg hp hi hL) (reg hq hi hL) ht
            fun θ => ((hp t ht).1 θ).trans ((hq t ht).1 θ).symm
        · exact next_unique h hΩ hp hq hn hL hY
            (hX n (by omega) fun j hj hjn => (ih j (by omega) hj (by omega)).1)
    have hx := hX i le_rfl (fun j hj hji => by
      rcases hji.eq_or_lt with rfl|hlt
      · exact hU
      · exact (ih j hlt hj (by omega)).1)
    exact ⟨hU,fun t ht => slow_unique h hp hq hi hL ht (hY t ht) (hx t ht) hU⟩

theorem families_unique (h : fixedData c χ root) (hΩ : 0 < Ω) {F G : Family}
    (hF : sectionThree c χ root Ω F) (hG : sectionThree c χ root Ω G)
    (hL : 2 ≤ L) (hN : 1 ≤ N) : F L N = G L N := by
  obtain ⟨P,hp,hf⟩ := hF L hL
  obtain ⟨Q,hq,hg⟩ := hG L hL
  obtain ⟨_,f,hfs,hf₀,hf'⟩ := hf N hN
  obtain ⟨_,g,hgs,hg₀,hg'⟩ := hg N hN
  have hc (s : ℝ) : ∃ b, onStrip b s :=
    (cell_cases (cellAt s) (cellAt_spec s)).imp fun _ hp => hp.1
  have hd (s : ℝ) : deriv f s = deriv g s := by
    obtain ⟨b,hb⟩ := hc s
    rw [(hf' b s hb).1,(hg' b s hb).1]
    apply congrArg (Y c s + ·)
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hj
    rw [(profiles_unique h hΩ (hp b) (hq b) h₁ h₂).2 s hb]
  have he (s : ℝ) : f s = g s := sub_eq_zero.mp
    ((same_derivative (hfs.differentiable (by simp)) (hgs.differentiable (by simp)) hd s).trans
      (by rw [hf₀,hg₀,sub_zero]))
  funext ⟨t,x⟩
  obtain ⟨b,hb⟩ := hc t
  rw [(hf' b t hb).2,(hg' b t hb).2,he]
  apply congrArg (g t + (c*x) • e₁ + ·)
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hj
  rw [(profiles_unique h hΩ (hp b) (hq b) h₁ h₂).1 t hb]

end IndependentInverse.Recursion
