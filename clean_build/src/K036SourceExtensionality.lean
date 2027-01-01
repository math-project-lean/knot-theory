import P053KernelApplication
import K036CapColumns
import K036LocalPhysicalSquare
import K036CapSourceOriginalRead
import K036IncomingCapSquare
import K036OutgoingCapSquare
set_option linter.unusedSectionVars false

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

section K036ReusedSlice0
section P043SourceWholeInverseAssemblyPart1


/-! Literal source/inverse helper assembly; original file scopes are isolated below. -/

/-! Original helper P043RotationCapDiagonals; exact post-import bytes follow. -/
section SourceAssemblyPart2

/-! Selected native extensionality identifies literal positive weight
multiplication from its actual scalar, one-form and alternating slots. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043WeightedSelectedCores
open Geometry.GG02.NormalizedFamily809 GG28Construction
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open P037SameWitness NativePositiveWeights
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "coordinates" => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7
local notation "Source" => P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (P).D28 (P).D29
variable (W : BaseWeight w.Q.D7.native)

theorem source_ext (s t : Source)
    (h : ∀i z,z∈w.Q.D7.native.domain i→∀v : Fin 1→E4,
      coordinates i (t.val i z v)=W.val (w.Q.D7.native.projection i z) • coordinates i (s.val i z v)) :
    t=coreEquiv ((P).D29.tensor.ordered 1).toNativeLinearTransport W s := by
  apply NativeCompactCore.ext_on
  intro i z hz
  apply ContinuousMultilinearMap.ext
  intro v
  apply (coordinates i).injective
  change coordinates i (t.val i z v)=
    coordinates i (W.val (w.Q.D7.native.projection i z) • s.val i z v)
  let scale := map_smul (coordinates i) (W.val (w.Q.D7.native.projection i z)) (s.val i z v)
  p053_kernel_application ((h i z hz v).trans scale.symm) []


#print axioms source_ext
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043WeightedSelectedCores

end
end SourceAssemblyPart2

end P043SourceWholeInverseAssemblyPart1
end K036ReusedSlice0

