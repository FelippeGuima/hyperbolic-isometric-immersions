import Manuscript.Hamilton.Realize

/-!
Products of bare tame gradings. Pair the two sequence-space embeddings
term by term in the product Banach space. Its norm is the maximum,
whereas the product grading is the sum.
-/

noncomputable section
open Filter Topology
namespace Manuscript.Hamilton

universe u v w z

section ProductSequence

variable {B : Type w} [NormedAddCommGroup B] {C : Type z} [NormedAddCommGroup C]
  {x : ℕ → B} {y : ℕ → C} {a : ℕ → B × C}

private theorem prod_term (x : ℕ → B) (y : ℕ → C) (n i : ℕ) :
    Real.exp ((n:ℝ)*i) * ‖(x i, y i)‖ ≤
      Real.exp ((n:ℝ)*i) * ‖x i‖ + Real.exp ((n:ℝ)*i) * ‖y i‖ := by
  rw [Prod.norm_def, ← mul_add]
  exact mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))) (Real.exp_pos _).le

theorem fast.pair (hx : fast x) (hy : fast y) : fast (fun i => (x i, y i)) :=
  fun n => ((hx n).add (hy n)).of_nonneg_of_le (fun _ => by positivity) (prod_term x y n)

theorem fast.weight_pair (hx : fast x) (hy : fast y) (n : ℕ) :
    weight n (fun i => (x i, y i)) ≤ weight n x + weight n y := by
  unfold weight
  rw [← (hx n).tsum_add (hy n)]
  exact (hx.pair hy n).tsum_le_tsum (prod_term x y n) ((hx n).add (hy n))

private theorem fst_term (a : ℕ → B × C) (n i : ℕ) :
    Real.exp ((n:ℝ)*i) * ‖(a i).1‖ ≤ Real.exp ((n:ℝ)*i) * ‖a i‖ :=
  mul_le_mul_of_nonneg_left (by rw [Prod.norm_def]; exact le_max_left _ _) (Real.exp_pos _).le

private theorem snd_term (a : ℕ → B × C) (n i : ℕ) :
    Real.exp ((n:ℝ)*i) * ‖(a i).2‖ ≤ Real.exp ((n:ℝ)*i) * ‖a i‖ :=
  mul_le_mul_of_nonneg_left (by rw [Prod.norm_def]; exact le_max_right _ _) (Real.exp_pos _).le

theorem fast.fst (ha : fast a) : fast (fun i => (a i).1) :=
  fun n => (ha n).of_nonneg_of_le (fun _ => by positivity) (fst_term a n)

theorem fast.snd (ha : fast a) : fast (fun i => (a i).2) :=
  fun n => (ha n).of_nonneg_of_le (fun _ => by positivity) (snd_term a n)

theorem fast.weight_fst (ha : fast a) (n : ℕ) :
    weight n (fun i => (a i).1) ≤ weight n a :=
  (ha.fst n).tsum_le_tsum (fst_term a n) (ha n)

theorem fast.weight_snd (ha : fast a) (n : ℕ) :
    weight n (fun i => (a i).2) ≤ weight n a :=
  (ha.snd n).tsum_le_tsum (snd_term a n) (ha n)

end ProductSequence

variable {E : Type u} [AddCommGroup E] [Module ℝ E] {F : Type v} [AddCommGroup F] [Module ℝ F]
  {p : ℕ → Seminorm ℝ E} {q : ℕ → Seminorm ℝ F}

theorem BareTame.prod (h : BareTame.{u,w} p) (h' : BareTame.{v,z} q) :
    BareTame.{max u v, max w z} (sumGrading p q) := by
  obtain ⟨hp, B, _, _, _, i, r, hi, hl, hr, ⟨d,b,hI⟩, ⟨D,c,hR⟩⟩ := h
  obtain ⟨hq, C, _, _, _, j, s, hj, hL, hs, ⟨e,a,hJ⟩, ⟨A,f,hS⟩⟩ := h'
  let I : E × F →ₗ[ℝ] (ℕ → B × C) :=
    { toFun := fun x k => (i x.1 k, j x.2 k)
      map_add' := by intro x y; ext k <;> simp
      map_smul' := by intro t x; ext k <;> simp }
  let R (x : ℕ → B × C) := (r (fun k => (x k).1), s (fun k => (x k).2))
  refine ⟨fun x _ _ hnm => add_le_add (hp x.1 hnm) (hq x.2 hnm),
    B × C, inferInstance, inferInstance, inferInstance, I, R,
    fun x => (hi x.1).pair (hj x.2), fun x => Prod.ext (hl x.1) (hL x.2),
    fun x y hx hy t => Prod.ext (hr _ _ hx.fst hy.fst t) (hs _ _ hx.snd hy.snd t), ?_, ?_⟩
  · refine ⟨max d e, max b a, fun n hn => ?_⟩
    obtain ⟨u, hu, hU⟩ := hI n (by omega)
    obtain ⟨v, hv, hV⟩ := hJ n (by omega)
    refine ⟨max u v, lt_max_of_lt_left hu, fun x => ?_⟩
    rw [sumGrading_apply, mul_add]
    apply ((hi x.1).weight_pair (hj x.2) n).trans
    exact add_le_add
      ((hU x.1).trans (mul_le_mul (le_max_left _ _) (hp x.1 (Nat.add_le_add_left
        (le_max_left _ _) n)) (apply_nonneg _ _) (le_max_of_le_left hu.le)))
      ((hV x.2).trans (mul_le_mul (le_max_right _ _) (hq x.2 (Nat.add_le_add_left
        (le_max_right _ _) n)) (apply_nonneg _ _) (le_max_of_le_right hv.le)))
  · refine ⟨max D A, max c f, fun n hn => ?_⟩
    obtain ⟨u, hu, hU⟩ := hR n (by omega)
    obtain ⟨v, hv, hV⟩ := hS n (by omega)
    refine ⟨u+v, add_pos hu hv, fun x hx => ?_⟩
    rw [sumGrading_apply, add_mul]
    exact add_le_add
      ((hU _ hx.fst).trans (mul_le_mul_of_nonneg_left
        ((hx.weight_fst _).trans (hx.weight_mono (Nat.add_le_add_left (le_max_left _ _) n))) hu.le))
      ((hV _ hx.snd).trans (mul_le_mul_of_nonneg_left
        ((hx.weight_snd _).trans (hx.weight_mono (Nat.add_le_add_left (le_max_right _ _) n))) hv.le))

/-- The sum grading gives exactly the ordinary product topology. -/
theorem sumGrading_withSeminorms [TopologicalSpace E] [TopologicalSpace F]
    (hp : WithSeminorms p) (hq : WithSeminorms q) : WithSeminorms (sumGrading p q) := by
  letI := hp.topologicalAddGroup
  letI := hq.topologicalAddGroup
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  let l := ⨅ i, (𝓝 (0:ℝ)).comap (sumGrading p q i)
  have h (i : ℕ) : Tendsto (sumGrading p q i) l (𝓝 0) :=
    tendsto_iff_comap.mpr (iInf_le _ i)
  apply le_antisymm
  · refine le_iInf fun i => tendsto_iff_comap.mp ?_
    have hc : Continuous (sumGrading p q i) :=
      ((hp.continuous_seminorm i).comp continuous_fst).add
        ((hq.continuous_seminorm i).comp continuous_snd)
    simpa using hc.tendsto 0
  · rw [← tendsto_id', Prod.tendsto_iff]
    constructor
    · apply (hp.tendsto_nhds _ _).mpr
      intro i ε hε
      filter_upwards [(h i).eventually (gt_mem_nhds hε)] with x hx
      simpa using lt_of_le_of_lt (le_add_of_nonneg_right (apply_nonneg (q i) x.2))
        (show p i x.1 + q i x.2 < ε from hx)
    · apply (hq.tendsto_nhds _ _).mpr
      intro i ε hε
      filter_upwards [(h i).eventually (gt_mem_nhds hε)] with x hx
      simpa using lt_of_le_of_lt (le_add_of_nonneg_left (apply_nonneg (p i) x.1))
        (show p i x.1 + q i x.2 < ε from hx)

theorem tameSpace.prod [UniformSpace E] [UniformSpace F] (h : tameSpace.{u,w} p)
    (h' : tameSpace.{v,z} q) : tameSpace.{max u v, max w z} (sumGrading p q) := by
  letI := h.2.1
  letI := h'.2.1
  exact (h.bare.prod h'.bare).of_withSeminorms
    (sumGrading_withSeminorms h.2.2.2.2.1 h'.2.2.2.2.1)

end Manuscript.Hamilton
