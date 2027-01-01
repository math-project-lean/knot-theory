import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20CapMeridianHomology
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20IntegerCharacterFactor
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20CharacterUniqueness
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20MeridianAnchor
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapPositiveMeridian
open KnotHolonomy.Family KnotComplementPathConnected
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Handoff20261011 IntegralSingularLoopClass
open DifferentialGeometry.Topology
instance actualExterior_pathConnected (K : KnotHolonomy.Unknotting.KnotType.Representative) :
    PathConnectedSpace (ExteriorOpen K) := KnotComplementPathConnected.complement_pathConnected K

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def actualBoundaryCapH1 : H1 (ExteriorOpen d.representative) →+ ℤ :=
  integerCharacterOnH1 (capNativeMeridian x d 1 1)
    (originalBoundaryCapInteger x d (capNativeMeridian x d 1 1))

theorem actualBoundaryCapH1_positive :
    actualBoundaryCapH1 x d (originalExteriorPositiveMeridianClass d.representative 1)=1 := by
  let f := capNativeMeridian x d 1
  let chi := originalBoundaryCapInteger x d (f 1)
  have hm := loopClassZ_map f positiveLoop
  change integralSingularHomologyMap 1 f positiveCircleClass =
    loopClassZ (positiveLoop.map f.continuous) at hm
  have hl := integerCharacterOnH1_loop (f 1) chi (positiveLoop.map f.continuous)
  have hg : FundamentalGroup.fromPath ⟦positiveLoop.map f.continuous⟧ =
      FundamentalGroup.map f 1 positiveClass := rfl
  rw [hg] at hl
  have hp : Multiplicative.toAdd (chi (FundamentalGroup.map f 1 positiveClass))=1 :=
    congrArg Multiplicative.toAdd (originalBoundaryCapInteger_positive x d)
  have hmu := actualCapMeridian_homology_positive x d (1:Circle)
  exact (congrArg (actualBoundaryCapH1 x d) hmu).symm.trans
    ((congrArg (actualBoundaryCapH1 x d) hm).trans (hl.trans hp))

theorem actualBoundaryCapH1_positive_anchor (anchor : Circle) :
    actualBoundaryCapH1 x d (originalExteriorPositiveMeridianClass d.representative anchor)=1 := by
  rw [originalPositiveMeridian_anchor_independent d.representative anchor 1]
  exact actualBoundaryCapH1_positive x d

theorem actualBoundaryCapH1_eq_original_integer (anchor : Circle) (D : GG19Data d.representative anchor) :
    actualBoundaryCapH1 x d = (originalExteriorIntegerEquiv d.representative anchor D).toAddMonoidHom :=
  originalExterior_integer_character_unique d.representative anchor D (actualBoundaryCapH1 x d)
    (actualBoundaryCapH1_positive_anchor x d anchor)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.actualBoundaryCapH1_positive
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.actualBoundaryCapH1_eq_original_integer
