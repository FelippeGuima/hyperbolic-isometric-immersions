import Manuscript.Representation.Annulus
import Manuscript.Join.Interpolation
import Manuscript.Annulus.Loop
import Manuscript.Prescribe.Result
import Manuscript.Cyclic.Assembly

/-! The second part of version 9i, using the two applications of the
relative annulus lemma followed by cyclic assembly. -/

namespace Manuscript

theorem flatAnnulus : Lemma101 :=
  flatJoin_of_relative Relative.relative

theorem cylinder : Remark102 :=
  cylinder_of_flatJoin flatAnnulus

theorem warpedEquivariant : Proposition103Equivariant :=
  warped_of_relative Relative.relative flatAnnulus

theorem warped : Proposition103 :=
  warped_of_equivariant warpedEquivariant

theorem theoremB : HyperbolicSpace.ImmersionStatement :=
  theoremB_cyclic warped

end Manuscript
