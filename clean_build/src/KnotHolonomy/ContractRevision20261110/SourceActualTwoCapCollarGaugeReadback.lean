import KnotHolonomy.ContractRevision20261031.ActualBoundaryRootCharacter
import KnotHolonomy.ContractRevision20261109.SourceActualCapCyclicCover
import KnotHolonomy.ContractRevision20261109.SourceActualCapOriginalCollar

/-! The open interior of the same cyclic cover and the original point of its collar. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceActualTwoCapCollarGaugeReadback
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development FlatCorrespondence SingularAnalysis.CompatibleCover
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDNormalConventions
open ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover
open SourceActualCapSphereCoordinates SourceActualCapInteriorCollar SourceActualCapOriginalCollar

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)

def actualCapInteriorCoverOpen : TopologicalSpace.Opens (CapCyclicComplementCover x d n) :=
  ⟨{e | ((capCyclicCoverProjection x d n e).val : E4) ∈ capInteriorCollarOpen x d},
    (capInteriorCollarOpen x d).isOpen.preimage
      (continuous_subtype_val.comp
        (continuous_subtype_val.comp (capCyclicCoverProjection_continuous x d n)))⟩

abbrev ActualCapInteriorCover := actualCapInteriorCoverOpen x d n

def actualCapInteriorPoint : C(ActualCapInteriorCover x d n,capInteriorCollarOpen x d) where
  toFun a := ⟨((capCyclicCoverProjection x d n a.val).val : E4),a.property⟩
  continuous_toFun := (continuous_subtype_val.comp
    (continuous_subtype_val.comp
      ((capCyclicCoverProjection_continuous x d n).comp continuous_subtype_val))).subtype_mk _

variable (G : Completion.Geometry d.disk)

def actualCapInteriorOriginalPoint (a : ActualCapInteriorCover x d n) : ASDGeometry.Complement G :=
  ⟨((capOriginalCollarDiffeomorph x d G (actualCapInteriorPoint x d n a)).val).val,
    fun h => (capCyclicCoverProjection x d n a.val).property
      ((capOriginalCollar_divisor_iff x d G (actualCapInteriorPoint x d n a)).mp h)⟩

end KnotHolonomy.ContractRevision20261110.SourceActualTwoCapCollarGaugeReadback
