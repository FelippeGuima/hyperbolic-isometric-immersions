import Manuscript.Hamilton.Calculus.Finite

/-! Composition and linear operations at each finite order. -/

noncomputable section
open Set Filter Topology
namespace Manuscript.Hamilton

universe u v w a b c
variable {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  {F : Type v} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  {G : Type w} [AddCommGroup G] [Module ℝ G] [UniformSpace G]
  {p : ℕ → Seminorm ℝ E} {q : ℕ → Seminorm ℝ F} {r : ℕ → Seminorm ℝ G}
  {U : Set E} {V : Set F} {f f' : E → F} {g : F → G} {N : ℕ}

theorem SmoothTo.comp
    (hg : SmoothTo N (fun n x => q n x) (fun n x => r n x) V g)
    (hf : SmoothTo N (fun n x => p n x) (fun n x => q n x) U f)
    (he : tameSpace.{u,a} p) (hf' : tameSpace.{v,b} q) (hg' : tameSpace.{w,c} r)
    (hm : MapsTo f U V) :
    SmoothTo N (fun n x => p n x) (fun n x => r n x) U (fun x => g (f x)) := by
  induction N generalizing E F with
  | zero => exact smoothTo_zero.mpr (hg.tame.comp hf.tame he.grading hm)
  | succ n ih =>
    have hpre := hf.down.fst he.grading
    obtain ⟨ht,D,hd,hD⟩ := smoothTo_succ.mp hf
    obtain ⟨ht',D',hd',hD'⟩ := smoothTo_succ.mp hg
    letI := hf'.2.1
    letI := hf'.2.2.2.1
    letI := hg'.2.1
    have hder : DerivativeOn V g D' := ⟨ht'.isOpen, hd', hD'.tame.1⟩
    refine smoothTo_succ.mpr ⟨ht'.comp ht he.grading hm, fun z => D' (f z.1, D z),
      fun x hx v => hder.chain hg'.2.2.2.2.1 (hm hx) (hd x hx v), ?_⟩
    have hpair := hpre.prodMk hD (he.grading.pair he.grading)
    exact ih (p := sumGrading p p) (q := sumGrading q q) hD' hpair (he.prod he)
      (hf'.prod hf') (by intro z hz; exact ⟨hm hz.1,trivial⟩)

theorem continuous_tame_linear (he : tameSpace.{u,a} p) (hf : tameSpace.{v,b} q)
    (L : E →ₗ[ℝ] F) (hL : ∃ d b : ℕ, ∀ n ≥ b, ∃ C > (0:ℝ), ∀ x,
      q n (L x) ≤ C * p (n+d) x) : Continuous L := by
  letI := he.2.1
  letI := hf.2.1
  apply continuous_of_continuousAt_zero L
  change Tendsto L (𝓝 0) (𝓝 (L 0))
  rw [map_zero, hf.2.2.2.2.1.tendsto_nhds]
  obtain ⟨d,b,hL⟩ := hL
  intro n ε hε
  obtain ⟨C,hC,h⟩ := hL (max n b) (le_max_right _ _)
  have ht := (he.2.2.2.2.1.tendsto_nhds id 0).mp tendsto_id
    (max n b+d) (ε/C) (div_pos hε hC)
  filter_upwards [ht] with x hx
  simp only [id_eq, sub_zero] at hx ⊢
  exact (hf.grading.mono _ (le_max_left n b)).trans_lt
    ((h x).trans_lt ((lt_div_iff₀' hC).mp hx))

theorem SmoothTo.linear (N : ℕ) (he : tameSpace.{u,a} p) (hf : tameSpace.{v,b} q)
    (L : E →ₗ[ℝ] F) (hL : ∃ d b : ℕ, ∀ n ≥ b, ∃ C > (0:ℝ), ∀ x,
      q n (L x) ≤ C * p (n+d) x) (ho : IsOpen U) :
    SmoothTo N (fun n x => p n x) (fun n x => q n x) U L :=
  SmoothTo.of_linear N he.grading L (continuous_tame_linear he hf L hL) hL ho

theorem SmoothTo.id (N : ℕ) (he : tameSpace.{u,a} p) (ho : IsOpen U) :
    SmoothTo N (fun n x => p n x) (fun n x => p n x) U (fun x => x) :=
  SmoothTo.linear N he he (LinearMap.id : E →ₗ[ℝ] E)
    ⟨0,0,fun _ _ => ⟨1,one_pos,fun x => by simp⟩⟩ ho

theorem SmoothTo.add
    (h : SmoothTo N (fun n x => p n x) (fun n x => q n x) U f)
    (h' : SmoothTo N (fun n x => p n x) (fun n x => q n x) U f')
    (he : tameSpace.{u,a} p) (hf : tameSpace.{v,b} q) :
    SmoothTo N (fun n x => p n x) (fun n x => q n x) U (fun x => f x + f' x) := by
  let L := LinearMap.fst ℝ F F + LinearMap.snd ℝ F F
  have ht := SmoothTo.linear N (hf.prod hf) hf L
    ⟨0,0,fun n _ => ⟨1,one_pos,fun x => by
      rw [one_mul, Nat.add_zero]
      exact map_add_le_add (q n) x.1 x.2⟩⟩ isOpen_univ
  exact ht.comp (h.prodMk h' he.grading) he (hf.prod hf) hf (fun _ _ => trivial)

theorem SmoothTo.sub
    (h : SmoothTo N (fun n x => p n x) (fun n x => q n x) U f)
    (h' : SmoothTo N (fun n x => p n x) (fun n x => q n x) U f')
    (he : tameSpace.{u,a} p) (hf : tameSpace.{v,b} q) :
    SmoothTo N (fun n x => p n x) (fun n x => q n x) U (fun x => f x - f' x) := by
  let L := LinearMap.fst ℝ F F - LinearMap.snd ℝ F F
  have ht := SmoothTo.linear N (hf.prod hf) hf L
    ⟨0,0,fun n _ => ⟨1,one_pos,fun x => by
      rw [one_mul, Nat.add_zero]
      change q n (x.1 - x.2) ≤ q n x.1 + q n x.2
      rw [sub_eq_add_neg]
      exact (map_add_le_add (q n) _ _).trans_eq (by rw [map_neg_eq_map])⟩⟩ isOpen_univ
  exact ht.comp (h.prodMk h' he.grading) he (hf.prod hf) hf (fun _ _ => trivial)

theorem SmoothTo.const_smul
    (h : SmoothTo N (fun n x => p n x) (fun n x => q n x) U f)
    (he : tameSpace.{u,a} p) (hf : tameSpace.{v,b} q) (t : ℝ) :
    SmoothTo N (fun n x => p n x) (fun n x => q n x) U (fun x => t • f x) := by
  let L := t • (LinearMap.id : F →ₗ[ℝ] F)
  have ht := SmoothTo.linear N hf hf L
    ⟨0,0,fun n _ => ⟨‖t‖+1,by positivity,fun x => by
      change q n (t • x) ≤ _
      rw [map_smul_eq_mul, Nat.add_zero]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (apply_nonneg _ _)⟩⟩
    isOpen_univ
  exact ht.comp h he hf hf (fun _ _ => trivial)

end Manuscript.Hamilton
