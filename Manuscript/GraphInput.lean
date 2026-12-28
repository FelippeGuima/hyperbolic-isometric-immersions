import HyperbolicSpace.Definitions
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
Independent statement of Proposition 4.1, Sections 3 and 4.

The two indices are the number of terms L and the frequency factor N.
Values at L < 2 or N = 0 play no role. All maps have domain the entire
coordinate plane. The plane uses the product (maximum) norm in operator
norms. Replacing it by the Euclidean norm rescales the existential constants.
-/

namespace IndependentGraph
open scoped NNReal

/-- Proposition 4.1 for the fixed family from Proposition 3.1.
The threshold may depend on L but must work for every allowed H. -/
def Proposition4_1 (F : Family) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ L : ℕ, 2 ≤ L →
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ H : Plane → Space, Allowed ε H →
        ProperC1Embedding (F L N + H) ∧ GraphOverPlane (F L N + H)

/-! The abstract inputs below describe a route to Proposition 4.1.
They are separate from the target for the manuscript's fixed family. -/

/-- A sufficient abstract lemma to prove separately. For the manuscript,
instantiate B with shortPlane Γ c. BaseData follows from Γ₂' = q ≥ 1/√2,
bounded Γ₁' and c > 0. The estimate must be derived from the expansion:
π U₁ = 0, Γ_N' − Y = O_L(N⁻¹ a⁻⁶), and the projected contributions at
i ≥ 2 after a derivative are O_L(N⁻¹ a⁻⁴). No conclusions about the
perturbations, the graph, or the topology of F are assumed in these inputs. -/
def AbstractProjectionLemma : Prop :=
  ∀ (B : Plane → Plane) (F : Family), BaseData B → ProjectedEstimate B F →
    Proposition4_1 F

/-! Sanity checks and equivalent formulations. -/

@[simp] theorem project_graphPoint (p h : Plane) : project (graphPoint p h) = p := rfl

theorem graphPoint_decompose (z : Space) : graphPoint (project z) (z 2, z 3) = z := by
  ext i
  fin_cases i <;> rfl

theorem graphOverPlane_iff_range (G : Plane → Space) :
    GraphOverPlane G ↔
      ∃ h : Plane → Plane, Set.range G = Set.range (fun p => graphPoint p (h p)) := by
  constructor
  · intro hG
    choose z hz using fun p => (hG p).exists
    refine ⟨fun p => (z p 2, z p 3), ?_⟩
    have hgraph (p : Plane) : graphPoint p (z p 2, z p 3) = z p := by
      exact (congrArg (fun t => graphPoint t (z p 2, z p 3)) (hz p).2.symm).trans
        (graphPoint_decompose (z p))
    ext a
    constructor
    · intro ha
      exact ⟨project a, (hgraph (project a)).trans
        ((hG (project a)).unique (hz (project a)) ⟨ha, rfl⟩)⟩
    · rintro ⟨p, rfl⟩
      change graphPoint p (z p 2, z p 3) ∈ Set.range G
      rw [hgraph]
      exact (hz p).1
  · rintro ⟨h, hrange⟩ y
    rw [hrange]
    refine ⟨graphPoint y (h y), ⟨⟨y, rfl⟩, rfl⟩, ?_⟩
    rintro z ⟨⟨p, rfl⟩, hp⟩
    change p = y at hp
    rw [hp]

theorem graphOverPlane_iff_bijective (G : Plane → Space) (hi : Function.Injective G) :
    GraphOverPlane G ↔ Function.Bijective (project ∘ G) := by
  constructor
  · intro hG
    constructor
    · intro a b hab
      exact hi ((hG (project (G b))).unique ⟨⟨a, rfl⟩, hab⟩ ⟨⟨b, rfl⟩, rfl⟩)
    · intro y
      obtain ⟨z, ⟨⟨a, rfl⟩, hy⟩, _⟩ := hG y
      exact ⟨a, hy⟩
  · intro hG y
    obtain ⟨a, ha⟩ := hG.2 y
    refine ⟨G a, ⟨⟨a, rfl⟩, ha⟩, ?_⟩
    rintro z ⟨⟨b, rfl⟩, hb⟩
    exact congrArg G (hG.1 (hb.trans ha.symm))

/-- Properness has exactly its compact-preimage meaning here. -/
theorem proper_iff (G : Plane → Space) :
    IsProperMap G ↔ Continuous G ∧ ∀ ⦃K : Set Space⦄, IsCompact K → IsCompact (G ⁻¹' K) :=
  isProperMap_iff_isCompact_preimage

theorem allowed_translation (b : Space) (ε : ℝ) (hε : 0 ≤ ε) :
    Allowed ε (fun _ => b) := by
  exact ⟨contDiff_const, fun p => by simpa only [fderiv_const_apply, norm_zero]⟩

/-- The abstract inputs can hold simultaneously. -/
noncomputable def flat (p : Plane) : Space :=
  p.1 • EuclideanSpace.single 0 1 + p.2 • EuclideanSpace.single 1 1

@[simp] theorem project_flat (p : Plane) : project (flat p) = p := by
  ext <;> simp [project, flat, EuclideanSpace.single_apply]

theorem nonvacuous : BaseData id ∧ ProjectedEstimate id (fun _ _ => flat) ∧
    Allowed 1 (fun _ => 0) := by
  refine ⟨⟨contDiff_id, id, fun _ => rfl, fun _ => rfl, 1, LipschitzWith.id⟩,
    ?_, allowed_translation 0 1 zero_le_one⟩
  intro L _
  refine ⟨0, le_rfl, fun N _ => ⟨?_, ?_⟩⟩
  · exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)
  · intro p
    simp [project_flat]

theorem constant_not_graph (z : Space) : ¬GraphOverPlane (fun _ => z) := by
  intro hg
  obtain ⟨a, ⟨⟨_, rfl⟩, ha⟩, _⟩ := hg (0, 0)
  obtain ⟨b, ⟨⟨_, rfl⟩, hb⟩, _⟩ := hg (1, 0)
  exact zero_ne_one (congrArg Prod.fst (ha.symm.trans hb))

end IndependentGraph
