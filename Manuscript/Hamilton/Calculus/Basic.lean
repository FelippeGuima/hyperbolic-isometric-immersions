import Manuscript.Hamilton.Retract

/-! Local tame estimates and their behavior under sums, products and composition. -/

noncomputable section
open Set Filter Topology
namespace Manuscript.Hamilton

universe u v w z
variable {E : Type u} {F : Type v} {G : Type w}

def pairGrade (p : ℕ → E → ℝ) (q : ℕ → F → ℝ) (n : ℕ) (x : E × F) :=
  p n x.1 + q n x.2

def jetGrade (p : ℕ → E → ℝ) (m n : ℕ) (x : E × (Fin m → E)) :=
  p n x.1 + ∑ j, p n (x.2 j)

structure IsGrading (p : ℕ → E → ℝ) : Prop where
  nonneg : ∀ n x, 0 ≤ p n x
  mono : ∀ x, Monotone (fun n => p n x)

theorem tameSpace.grading [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    {e : ℕ → Seminorm ℝ E} (he : tameSpace.{u,z} e) : IsGrading (fun n x => e n x) :=
  ⟨fun n x => apply_nonneg (e n) x, he.2.2.2.2.2.1⟩

variable {p : ℕ → E → ℝ} {q : ℕ → F → ℝ} {r : ℕ → G → ℝ}
  {U W : Set E} {V : Set F} {f f' : E → F} {g : F → G}

theorem IsGrading.pair (hp : IsGrading p) (hq : IsGrading q) :
    IsGrading (pairGrade p q) :=
  ⟨fun _ _ => add_nonneg (hp.nonneg ..) (hq.nonneg ..),
    fun _ _ _ h => add_le_add (hp.mono _ h) (hq.mono _ h)⟩

theorem IsGrading.jet (hp : IsGrading p) (m : ℕ) : IsGrading (jetGrade p m) :=
  ⟨fun _ _ => add_nonneg (hp.nonneg ..) (Finset.sum_nonneg fun _ _ => hp.nonneg ..),
    fun _ _ _ h => add_le_add (hp.mono _ h) (Finset.sum_le_sum fun _ _ => hp.mono _ h)⟩

variable [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]

theorem tameOn.isOpen (hf : tameOn p q U f) : IsOpen U := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨S, hs, hsub, _⟩ := hf.2 x hx
  exact mem_of_superset hs hsub

theorem tameOn.mono (hf : tameOn p q U f) (hw : IsOpen W) (hs : W ⊆ U) :
    tameOn p q W f := by
  refine ⟨hf.1.mono hs, fun x hx => ?_⟩
  obtain ⟨S, hS, _, d, b, h⟩ := hf.2 x (hs hx)
  refine ⟨S ∩ W, inter_mem hS (hw.mem_nhds hx), inter_subset_right, d, b, fun n hn => ?_⟩
  obtain ⟨C, hc, hC⟩ := h n hn
  exact ⟨C, hc, fun y hy => hC y hy.1⟩

theorem tameOn.congr (hf : tameOn p q U f) (he : EqOn f' f U) : tameOn p q U f' := by
  refine ⟨hf.1.congr he, fun x hx => ?_⟩
  obtain ⟨S, hS, hs, d, b, h⟩ := hf.2 x hx
  refine ⟨S, hS, hs, d, b, fun n hn => ?_⟩
  obtain ⟨C, hc, hC⟩ := h n hn
  exact ⟨C, hc, fun y hy => by rw [he (hs hy)]; exact hC y hy⟩

theorem tameOn.comp (hg : tameOn q r V g) (hf : tameOn p q U f)
    (hp : IsGrading p) (hm : MapsTo f U V) : tameOn p r U (fun x => g (f x)) := by
  refine ⟨hg.1.comp hf.1 hm, fun x hx => ?_⟩
  obtain ⟨S, hS, hs, d, b, h⟩ := hf.2 x hx
  obtain ⟨T, hT, _, a, c, h'⟩ := hg.2 _ (hm hx)
  have ht := (hf.1.continuousAt (hf.isOpen.mem_nhds hx)).preimage_mem_nhds hT
  refine ⟨S ∩ f ⁻¹' T, inter_mem hS ht, inter_subset_left.trans hs,
    a+d, max b c, fun n hn => ?_⟩
  obtain ⟨A, ha, hA⟩ := h' n (by omega)
  obtain ⟨B, hb, hB⟩ := h (n+a) (by omega)
  refine ⟨A*(1+B), by positivity, fun y hy => ?_⟩
  apply (hA _ hy.2).trans
  rw [← Nat.add_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha.le
  linarith only [hB y hy.1, hp.nonneg (n+a+d) y]

theorem tameOn.prodMk {k : E → G} (hf : tameOn p q U f) (hk : tameOn p r U k)
    (hp : IsGrading p) : tameOn p (pairGrade q r) U (fun x => (f x, k x)) := by
  refine ⟨hf.1.prodMk hk.1, fun x hx => ?_⟩
  obtain ⟨S, hS, hs, d, b, h⟩ := hf.2 x hx
  obtain ⟨T, hT, _, a, c, h'⟩ := hk.2 x hx
  refine ⟨S ∩ T, inter_mem hS hT, inter_subset_left.trans hs, max d a, max b c, fun n hn => ?_⟩
  obtain ⟨A, ha, hA⟩ := h n (by omega)
  obtain ⟨B, hb, hB⟩ := h' n (by omega)
  refine ⟨A+B, add_pos ha hb, fun y hy => ?_⟩
  rw [add_mul]
  exact add_le_add
    ((hA y hy.1).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hp.mono y (Nat.add_le_add_left (le_max_left _ _) n))) ha.le))
    ((hB y hy.2).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hp.mono y (Nat.add_le_add_left (le_max_right _ _) n))) hb.le))

theorem tameOn_bound (ho : IsOpen U) (hc : Continuous f)
    (hb : ∃ d b : ℕ, ∀ n ≥ b, ∃ C > (0:ℝ), ∀ x, q n (f x) ≤ C * p (n+d) x) :
    tameOn p q U f := by
  obtain ⟨d,b,hb⟩ := hb
  refine ⟨hc.continuousOn, fun x hx => ⟨U, ho.mem_nhds hx, Subset.rfl, d, b, fun n hn => ?_⟩⟩
  obtain ⟨C, hc, hC⟩ := hb n hn
  exact ⟨C, hc, fun y _ => (hC y).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) hc.le)⟩

theorem tameOn_const (hp : IsGrading p) (ho : IsOpen U) (c : F) :
    tameOn p q U (fun _ => c) := by
  refine ⟨continuousOn_const, fun x hx => ⟨U, ho.mem_nhds hx, Subset.rfl, 0, 0, fun n _ => ?_⟩⟩
  exact ⟨max 1 (q n c), lt_max_of_lt_left zero_lt_one, fun y _ => (le_max_right _ _).trans
    (le_mul_of_one_le_right (le_max_of_le_left zero_le_one)
      (le_add_of_nonneg_right (hp.nonneg _ _)))⟩

variable [AddCommGroup F] [Module ℝ F] [ContinuousAdd F] {s : ℕ → Seminorm ℝ F}

theorem tameOn.add (hf : tameOn p (fun n x => s n x) U f)
    (hf' : tameOn p (fun n x => s n x) U f') (hp : IsGrading p) :
    tameOn p (fun n x => s n x) U (fun x => f x + f' x) := by
  have h := hf.prodMk hf' hp
  refine ⟨hf.1.add hf'.1, fun x hx => ?_⟩
  obtain ⟨S, hs, hs', d, b, hb⟩ := h.2 x hx
  refine ⟨S, hs, hs', d, b, fun n hn => ?_⟩
  obtain ⟨C, hc, hC⟩ := hb n hn
  exact ⟨C, hc, fun y hy => (map_add_le_add (s n) _ _).trans (hC y hy)⟩

theorem tameOn_sum {ι : Type*} (t : Finset ι) (hp : IsGrading p) (ho : IsOpen U)
    (a : ι → E → F) (ha : ∀ i, tameOn p (fun n x => s n x) U (a i)) :
    tameOn p (fun n x => s n x) U (fun x => ∑ i ∈ t, a i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (tameOn_const (q := fun n x => s n x) hp ho (0:F))
  | @insert i t hit ih =>
    simp only [Finset.sum_insert hit]
    exact (ha i).add ih hp

end Manuscript.Hamilton
