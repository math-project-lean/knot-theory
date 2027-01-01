import P053KernelApplication
import K036OriginalWeightedSlots
import K036CapsWeightedSlots
set_option linter.unusedSectionVars false

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

section K036ReusedSlice1

/-! Original helper P043RotationCompactDiagonal; exact post-import bytes follow. -/
section SourceAssemblyPart3

/-! The actual compact diagonal of R Rinv. Each inverse factory reads as
the original fC or gC times the same full selected field. Full-arrow
transport and the actual cutoff circle identity close the whole core. -/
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
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactDiagonal
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre GG28Construction
open P037SameWitness P037PairedNative P037OriginalSourceSections
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
attribute [local instance] compactSlotTopology
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "Core" => P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29
local notation "full" s => P043RotationSelectedSource.fullSection x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29 s
local notation "data" s => P043RotationCompactToOriginal.fullData x d n S hS hAb anchor hn w pos hR s
local notation "proj" i => (normalized809Family x d n S hn w.Q.D7.charts.beta i).projection
local notation "dom" i => (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain
variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 1)

theorem selected_source_ext (lhs rhs : Core)
    (h : ∀ (i : w.Q.D7.native.Chart) (z : E4), z∈w.Q.D7.native.domain i → ∀ (v : Fin 1→E4),
      selectedCoordinates x d n S hS hAb anchor hn w.Q.D7 i (lhs.val i z v) =
      selectedCoordinates x d n S hS hAb anchor hn w.Q.D7 i (rhs.val i z v)) : lhs = rhs := by
  refine NativeCompactCore.ext_on ?_
  intro i z hz
  refine ContinuousMultilinearMap.ext ?_
  intro v
  refine (selectedCoordinates x d n S hS hAb anchor hn w.Q.D7 i).injective ?_
  exact h i z hz v

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactDiagonal

end
end SourceAssemblyPart3
end K036ReusedSlice1
