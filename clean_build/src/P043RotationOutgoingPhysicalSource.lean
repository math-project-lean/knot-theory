import P053KernelApplication
import P043OutgoingPhysicalSourceLift

set_option linter.unusedSectionVars false
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPhysicalSource
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary Geometry.GG26CanonicalFibre
open P037OriginalFlat P037OriginalSourceSections P037PairedNative P037ActualNative
open P043RotationNativeCoordinates

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [nz : NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local instance outgoingSourceT2 : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance outgoingSourceTopology : TopologicalSpace
    (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cover" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "Cs" => P043OutgoingPhysical.charts x d n hn S anchor w.B hS
local notation "D" => P043OutgoingPhysical.coverData x d n hn S anchor w.B hS
local notation "G" => outgoingCapFiniteDiffeomorph x d S hS anchor hn w.B
local notation "zeroLaw" => P043OutgoingPhysical.base_zero x d n hn S anchor w.B hS
local notation "addLaw" => P043OutgoingPhysical.base_add x d n hn S anchor w.B hS
local notation "orbitLaw" => P043OutgoingPhysical.base_orbit_type x d n hn S anchor w.B hS
local notation "QC" q => P043RotationLocalCore.QuotientCore x d S hS hAb anchor D26 (𝓡 4) Cs G D q

variable (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)

theorem one_smooth (s : QuotientCapCore x d n S hS hAb anchor hn w D26 1) (q : actual962FullPiece x d n) :
    ContDiffOn ℝ ∞ ((sourceSection x d n S hS hAb anchor hn w D26 pos hR s).one q)
      (outgoing809NormalizedChart x d n S hn q).domain := by
  p053_kernel_application (@P043RotationOutgoingCapSource.one_smooth.{u})
    [x,d,n,nz,S,hS,hAb,anchor,hn,w,oldCore (r := 1) x d n S hS hAb anchor hn w D26 s,q]

#print axioms one_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPhysicalSource
end
