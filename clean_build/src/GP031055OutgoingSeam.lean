import GP031055IncomingSeam
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042RadialV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031054
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open Geometry.GP01
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)


open SourceActualCapAttachment

open KnotHolonomy.Geometry.SurfaceLocalGeometry
open Manifold
open scoped Manifold ContDiff
local notation "IP" => 𝓘(ℝ,Plane)

local notation "I4" => 𝓘(ℝ,V4)

def outgoingMeetsRetained : TopologicalSpace.Opens (outgoingParameterOpen x d) :=
  ⟨pushedOutgoingToFull x d G ⁻¹' range (retainedInDivisor x d G),
    (retainedInDivisor_open x d G).isOpen_range.preimage (pushedOutgoingToFull_isOpenEmbedding x d G).continuous⟩
def retainedMeetsOutgoing : TopologicalSpace.Opens (originalSurfacePortion x d G) :=
  ⟨retainedInDivisor x d G ⁻¹' range (pushedOutgoingToFull x d G),
    (pushedOutgoingToFull_isOpenEmbedding x d G).isOpen_range.preimage (retainedInDivisor_open x d G).continuous⟩
def toRetainedOuter (v : outgoingMeetsRetained x d G) : originalSurfacePortion x d G :=
  Classical.choose (show pushedOutgoingToFull x d G v.val ∈ range (retainedInDivisor x d G) from v.property)
def toSeifertOuter (v : retainedMeetsOutgoing x d G) : outgoingParameterOpen x d :=
  Classical.choose (show retainedInDivisor x d G v.val ∈ range (pushedOutgoingToFull x d G) from v.property)
theorem toRetainedOuter_eq (v : outgoingMeetsRetained x d G) :
    retainedInDivisor x d G (toRetainedOuter x d G v) = pushedOutgoingToFull x d G v.val := Classical.choose_spec v.property
theorem toSeifertOuter_eq (v : retainedMeetsOutgoing x d G) :
    pushedOutgoingToFull x d G (toSeifertOuter x d G v) = retainedInDivisor x d G v.val := Classical.choose_spec v.property
theorem toRetainedOuter_continuous : Continuous (toRetainedOuter x d G) := by
  apply (retainedInDivisor_open x d G).isEmbedding.isInducing.continuous_iff.mpr
  have E : (retainedInDivisor x d G ∘ toRetainedOuter x d G) = (pushedOutgoingToFull x d G ∘ Subtype.val) := funext (toRetainedOuter_eq x d G)
  rw [E]; exact (pushedOutgoingToFull_isOpenEmbedding x d G).continuous.comp continuous_subtype_val
theorem toSeifertOuter_continuous : Continuous (toSeifertOuter x d G) := by
  apply (pushedOutgoingToFull_isOpenEmbedding x d G).isEmbedding.isInducing.continuous_iff.mpr
  have E : (pushedOutgoingToFull x d G ∘ toSeifertOuter x d G) = (retainedInDivisor x d G ∘ Subtype.val) := funext (toSeifertOuter_eq x d G)
  rw [E]; exact (retainedInDivisor_open x d G).continuous.comp continuous_subtype_val
def outerSeamHomeomorph : outgoingMeetsRetained x d G ≃ₜ retainedMeetsOutgoing x d G where
  toFun a := ⟨toRetainedOuter x d G a,⟨a.val,(toRetainedOuter_eq x d G a).symm⟩⟩
  invFun b := ⟨toSeifertOuter x d G b,⟨b.val,(toSeifertOuter_eq x d G b).symm⟩⟩
  left_inv a := Subtype.ext ((pushedOutgoingToFull_isOpenEmbedding x d G).injective
    ((toSeifertOuter_eq x d G _).trans (toRetainedOuter_eq x d G a)))
  right_inv b := Subtype.ext ((retainedInDivisor_open x d G).injective
    ((toRetainedOuter_eq x d G _).trans (toSeifertOuter_eq x d G b)))
  continuous_toFun := (toRetainedOuter_continuous x d G).subtype_mk _
  continuous_invFun := (toSeifertOuter_continuous x d G).subtype_mk _
#print axioms outerSeamHomeomorph
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055
