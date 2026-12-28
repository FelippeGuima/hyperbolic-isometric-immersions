import Manuscript.Prescribe.Translate

/-! The neighborhood quantifiers of Proposition 10.3. If none of the
basic neighborhoods worked, select one failing pair from each. Their
extensions converge in every order, contradicting the relative repair. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
open HyperbolicSpace.Annulus
namespace Manuscript
namespace Prescribe.Base

variable (b : Base) (h : Relative.relativeAnnulus)

def success (ρ w : Profile) : Prop :=
  ∃ G, Annular.warpedJoin b.length ρ w G ∧ Annular.equivariantOn b.length G

include h in
theorem eventual_success {R W : ℕ → Profile}
    (hr : smallProfiles b.length R) (hw : smallProfiles b.length W) :
    ∀ᶠ n in atTop, b.success (R n) (W n) := by
  have hR := (profile_limit b.length_pos hr).inward
  have hW := (profile_limit b.length_pos hw).inward
  have gr := (profile_good b.length_pos hr).mono (fun _ h => h.inward)
  have gw := (profile_good b.length_pos hw).mono (fun _ h => h.inward)
  filter_upwards [gr,gw,b.eventually_realized h hR hW gr gw] with n hρ hw' hf
  obtain ⟨F,hF⟩ := hf
  refine ⟨outward F, b.translated hρ hw' ?_ ?_ hF⟩
  · intro u hu
    simpa only [inward,sub_add_cancel] using profile_eq b.length_pos (hr n).1 hu
  · intro u hu
    simpa only [inward,sub_add_cancel] using profile_eq b.length_pos (hw n).1 hu

include h in
theorem neighborhood :
    ∃ n : ℕ, ∀ ρ w, Annular.nearOne b.length (n+1) (tolerance n) ρ →
      Annular.nearOne b.length (n+1) (tolerance n) w → b.success ρ w := by
  by_contra! hbad
  choose R W hR hW hfail using hbad
  obtain ⟨n,hn⟩ := (b.eventual_success h hR hW).exists
  exact hfail n hn

end Prescribe.Base

/-- The profile neighborhood is chosen before either of the input functions. -/
theorem warped_of_relative (h : Relative.relativeAnnulus) (hj : Lemma101) :
    Proposition103Equivariant := by
  obtain ⟨b⟩ := Prescribe.base_exists hj
  obtain ⟨n,hn⟩ := b.neighborhood h
  exact ⟨b.length,b.length_pos,n+1,Nat.succ_pos _,Prescribe.tolerance n,
    Prescribe.tolerance_pos n,Prescribe.tolerance_le n,hn⟩

theorem warped_of_equivariant (h : Proposition103Equivariant) : Proposition103 := by
  obtain ⟨U,hu,N,hN,τ,hτ,hτ',hf⟩ := h
  refine ⟨U,hu,N,hN,τ,hτ,hτ',?_⟩
  intro ρ w hρ hw
  obtain ⟨G,hG,_⟩ := hf ρ w hρ hw
  exact ⟨G,hG,trivial⟩

theorem proposition103_of_relative (h : Relative.relativeAnnulus) (hj : Lemma101) :
    Proposition103 := warped_of_equivariant (warped_of_relative h hj)

end Manuscript
