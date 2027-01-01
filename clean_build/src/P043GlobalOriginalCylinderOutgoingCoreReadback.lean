import P053KernelApplication
import P037DeferredProofConversion
import P043GlobalCapCylinderPhysicalReadback
import P043IncomingActualTwoInclusion

set_option maxErrors 1 -- Diagnostic first-error reporting; all proof/kernel/resource options stay unchanged.


/-! Preserved helper: P043GlobalOutgoingOriginalCoreReadback. -/
section P043GlobalOriginalForwardEnergyAssemblyPart3

/-! Literal original-to-cylinder source core readback, independent of the global norm estimates. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function Filter Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingOriginalBound
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG26CanonicalFibre Geometry.GG41Product
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P037OriginalFlat P037ActualNative P039FlatSignedSource
open Geometry.GG41Original (OutgoingBoundary outgoingBoundaryChartedSpace)
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor) (delta mu : ℝ)
local notation "Y" => OutgoingBoundary x d n
local instance : T2Space Y := by
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  exact (KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original.outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "J" => KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original.OutgoingNativeProductModel
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "cv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "Cs" => P043OutgoingCylinderAtlas.charts x d n hn
local notation "D" => P043OutgoingCylinderAtlas.coverData x d n hn S hS anchor w.B
local notation "F" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "deckZero" => P043PhysicalCylinderProjection.Outgoing.action_zero x d n hn
local notation "ha" => P043PhysicalCylinderProjection.Outgoing.action_add x d n hn
local notation "orbitType" => P043PhysicalCylinderProjection.Outgoing.orbit_type x d n hn
local notation "Q" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu
variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
local notation "forward" => P043OriginalOutgoingPhysicalForward.sourceLinear
  x d n S hS hAb pos anchor hn w D26 R1 delta mu

p043_original_cylinder_observe "cylinder_004_oldCore_read"
set_option maxHeartbeats 960000 in
def oldCore_read (s : OriginalCore S 1 R1) :=
  let hl := P043OriginalOutgoingPhysicalForward.source_lift_read
    x d n S hS hAb pos anchor hn w D26 R1 delta mu s
  let he := P043GlobalCapCylinderPhysicalReadback.Outgoing.cylinder_lift
    x d n hn S hS hAb anchor w.B D26 delta mu (forward s)
  he.symm.trans hl



#print axioms oldCore_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingOriginalBound

end
end P043GlobalOriginalForwardEnergyAssemblyPart3

