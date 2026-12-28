import Manuscript.Hamilton.Calculus.FromFinite

/-! Finite products with the sum grading, including the empty product. -/

noncomputable section
open Set Filter Topology
namespace Manuscript.Hamilton

universe u v w a
variable {E : Type u} [AddCommGroup E] [Module ℝ E] {p : ℕ → Seminorm ℝ E}

def piGrade (ι : Type w) [Fintype ι] (p : ℕ → Seminorm ℝ E) (n : ℕ) : Seminorm ℝ (ι → E) :=
  Seminorm.of (fun x => ∑ j, p n (x j))
    (by
      intro x y
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => map_add_le_add (p n) _ _)
    (by intro c x; simp only [Pi.smul_apply, map_smul_eq_mul, Finset.mul_sum])

variable {ι : Type w} [Fintype ι]

theorem piGrade_apply (n : ℕ) (x : ι → E) : piGrade ι p n x = ∑ j, p n (x j) := rfl

theorem le_piGrade (p : ℕ → Seminorm ℝ E) (n : ℕ) (x : ι → E) (j : ι) :
    p n (x j) ≤ piGrade ι p n x :=
  Finset.single_le_sum (f := fun i => p n (x i)) (fun _ _ => apply_nonneg _ _) (Finset.mem_univ j)

section Weights
variable {B : Type a} [NormedAddCommGroup B] {y : ℕ → ι → B}

theorem fast.proj (hy : fast y) (j : ι) : fast (fun t => y t j) :=
  fun n => (hy n).of_nonneg_of_le (fun _ => by positivity) fun t =>
    mul_le_mul_of_nonneg_left (norm_le_pi_norm _ j) (Real.exp_pos _).le

theorem fast.weight_proj (hy : fast y) (n : ℕ) (j : ι) :
    weight n (fun t => y t j) ≤ weight n y :=
  (hy.proj j n).tsum_le_tsum (fun _ => mul_le_mul_of_nonneg_left
    (norm_le_pi_norm _ j) (Real.exp_pos _).le) (hy n)

private theorem pi_weight_term (y : ℕ → ι → B) (n t : ℕ) :
    Real.exp ((n:ℝ)*t) * ‖y t‖ ≤ ∑ j, Real.exp ((n:ℝ)*t) * ‖y t j‖ := by
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr fun j =>
    Finset.single_le_sum (f := fun i => ‖y t i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)

theorem fast.pi (hy : ∀ j, fast (fun t => y t j)) : fast y := by
  intro n
  exact (summable_sum (s := Finset.univ) (fun j _ => hy j n)).of_nonneg_of_le
    (fun _ => by positivity) (pi_weight_term y n)

theorem fast.weight_pi (hy : fast y) (n : ℕ) :
    weight n y ≤ ∑ j, weight n (fun t => y t j) := by
  have hs := fun j (_ : j ∈ Finset.univ) => hy.proj j n
  exact ((hy n).tsum_le_tsum (pi_weight_term y n) (summable_sum hs)).trans_eq (Summable.tsum_finsetSum hs)

end Weights

theorem BareTame.pi (h : BareTame.{u,a} p) (ι : Type w) [Fintype ι] :
    BareTame.{max u w,max w a} (piGrade ι p) := by
  obtain ⟨hp,B,_,_,_,i,r,hi,hl,hr,⟨d,b,hI⟩,⟨D,c,hR⟩⟩ := h
  let I : (ι → E) →ₗ[ℝ] (ℕ → ι → B) :=
    { toFun := fun x k j => i (x j) k
      map_add' := by intro x y; ext k j; simp
      map_smul' := by intro t x; ext k j; simp }
  let R (x : ℕ → ι → B) (j : ι) := r (fun k => x k j)
  have hfast (x) : fast (I x) := fast.pi (fun j => hi (x j))
  refine ⟨fun x _ _ hnm => Finset.sum_le_sum fun j _ => hp (x j) hnm,
    ι → B, inferInstance, inferInstance, inferInstance, I, R,
    hfast, fun x => funext fun j => hl (x j),
    fun x y hx hy t => funext fun j => hr _ _ (hx.proj j) (hy.proj j) t, ?_, ?_⟩
  · refine ⟨d,b,fun n hn => ?_⟩
    obtain ⟨C,hC,hb⟩ := hI n hn
    refine ⟨C,hC,fun x => ?_⟩
    rw [piGrade_apply, Finset.mul_sum]
    exact ((hfast x).weight_pi n).trans (Finset.sum_le_sum fun j _ => hb (x j))
  · refine ⟨D,c,fun n hn => ?_⟩
    obtain ⟨C,hC,hb⟩ := hR n hn
    refine ⟨1 + Fintype.card ι * C, by positivity, fun x hx => ?_⟩
    calc
      _ ≤ ∑ _j : ι, C * weight (n+D) x :=
        Finset.sum_le_sum fun j _ => (hb _ (hx.proj j)).trans
          (mul_le_mul_of_nonneg_left (hx.weight_proj _ j) hC.le)
      _ = (Fintype.card ι * C) * weight (n+D) x := by simp [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (weight_nonneg _ _)

theorem piGrade_withSeminorms [TopologicalSpace E] (hp : WithSeminorms p)
    (ι : Type w) [Fintype ι] : WithSeminorms (piGrade ι p) := by
  letI := hp.topologicalAddGroup
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  let l := ⨅ i, (𝓝 (0:ℝ)).comap (piGrade ι p i)
  have h (i : ℕ) : Tendsto (piGrade ι p i) l (𝓝 0) :=
    tendsto_iff_comap.mpr (iInf_le _ i)
  apply le_antisymm
  · refine le_iInf fun i => tendsto_iff_comap.mp ?_
    have hc : Continuous (piGrade ι p i) :=
      continuous_finset_sum Finset.univ fun j _ =>
        (hp.continuous_seminorm i).comp (continuous_apply j)
    simpa using hc.tendsto 0
  · rw [← tendsto_id', tendsto_pi_nhds]
    intro j
    apply (hp.tendsto_nhds _ _).mpr
    intro n ε hε
    filter_upwards [(h n).eventually (gt_mem_nhds hε)] with x hx
    simpa using (le_piGrade p n x j).trans_lt hx

theorem tameSpace.pi [UniformSpace E] (h : tameSpace.{u,a} p) (ι : Type w) [Fintype ι] :
    tameSpace.{max u w,max w a} (piGrade ι p) := by
  letI := h.2.1
  exact (h.bare.pi ι).of_withSeminorms (piGrade_withSeminorms h.2.2.2.2.1 ι)

variable {F : Type v} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  {q : ℕ → Seminorm ℝ F} [TopologicalSpace E] {e : ℕ → E → ℝ}
  {U : Set E} {f : E → ι → F} {N : ℕ}

omit [AddCommGroup E] [Module ℝ E] in
theorem tameOn.pi (h : ∀ i, tameOn e (fun n x => q n x) U (fun x => f x i))
    (he : IsGrading e) (hf : tameSpace.{v,a} q) (ho : IsOpen U) :
    tameOn e (fun n x => piGrade ι q n x) U f := by
  classical
  letI := hf.2.1
  let a (i : ι) (x : E) : ι → F := Pi.single i (f x i)
  have ha (i) : tameOn e (fun n x => piGrade ι q n x) U (a i) := by
    have hi : tameOn (fun n x => q n x) (fun n x => piGrade ι q n x) univ
        (fun y : F => Pi.single i y) := by
      refine tameOn_bound isOpen_univ ?_ ⟨0,0,fun n _ => ⟨1,one_pos,fun x => ?_⟩⟩
      · apply continuous_pi
        intro j
        by_cases hj : j = i <;> simp [Pi.single_apply, hj, continuous_const, continuous_id']
      · simp [piGrade_apply, Pi.single_apply, apply_ite (q n)]
    exact hi.comp (h i) he (fun _ _ => trivial)
  have hs := tameOn_sum Finset.univ he ho a ha
  exact hs.congr fun x _ => by ext j; simp [a, Pi.single_apply, Finset.sum_apply]

theorem SmoothTo.pi_of_isOpen
    (h : ∀ i, SmoothTo N e (fun n x => q n x) U (fun x => f x i))
    (he : IsGrading e) (hf : tameSpace.{v,a} q) (ho : IsOpen U) :
    SmoothTo N e (fun n x => piGrade ι q n x) U f := by
  induction N generalizing E with
  | zero => exact smoothTo_zero.mpr (tameOn.pi (fun i => (h i).tame) he hf ho)
  | succ n ih =>
    choose D hd hD using fun i => (smoothTo_succ.mp (h i)).2
    exact smoothTo_succ.mpr ⟨tameOn.pi (fun i => (h i).tame) he hf ho,
      fun z i => D i z, fun x hx v => tendsto_pi_nhds.mpr (fun i => hd i x hx v),
      ih (f := fun z i => D i z) hD (he.pair he) (ho.prod isOpen_univ)⟩

theorem SmoothTo.pi [Nonempty ι]
    (h : ∀ i, SmoothTo N e (fun n x => q n x) U (fun x => f x i))
    (he : IsGrading e) (hf : tameSpace.{v,a} q) :
    SmoothTo N e (fun n x => piGrade ι q n x) U f :=
  SmoothTo.pi_of_isOpen h he hf (h (Classical.arbitrary ι)).tame.isOpen

end Manuscript.Hamilton
