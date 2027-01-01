import P053E29PhysicalNormSpec

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option maxErrors 1
open Set Function MeasureTheory Filter Manifold
open scoped ContDiff Topology BigOperators Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
open Geometry Geometry.GG26CanonicalFibre Geometry.GG26 Geometry.GG17
open GG41Original GG41Product P037OriginalFlat P037ActualNative
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary P037IncomingAuxiliary
open Geometry.GG41IncomingMeasure Geometry.GG41IncomingPhysicalMeasure
open Geometry.GG41OutgoingPhysicalMeasure
open Geometry.GG41CollarMeasure
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingPhysicalMeasure001
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open NativeFiniteJets NativeTargetJets NativeSobolevCompletion NativeEuclideanL2
open P038.LocalizedCompletion P053.RellichNativeFinite


universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor) (hn : 0 < n)
  (G : GG41OriginalSelection x d n S hn anchor)

variable (part : AuxiliaryComponent)
local notation "A" => atlas x d S hS anchor hn G part
local notation "V" => fibres x d S hS hAb anchor hn G part
local notation "B" => adjoint x d S hS hAb anchor hn G part
local notation "g" => metric x d S hS anchor hn G part

variable (H : NativeHodgeTwoData (atlas x d S hS anchor hn G part)
  (fibres x d S hS hAb anchor hn G part))

def signedSelfDual : Submodule ℝ (Core x d S hS hAb anchor D26 hn G part 2) :=
  (ActualNativeCores.selfDualSubmodule A V B
    (alternating x d S hS hAb anchor hn G part 2) H).comap
    (physicalSubmodule x d S hS hAb anchor D26 hn G part 2).subtype

abbrev GenuineCore := Core x d S hS hAb anchor D26 hn G part 0 ×
  signedSelfDual x d S hS hAb anchor D26 hn G part H

variable (N0 : PhysicalNorm x d S hS hAb anchor D26 hn G part 0)
  (N2 : PhysicalNorm x d S hS hAb anchor D26 hn G part 2)

def genuineForm (j : ℕ) : PreInnerProductSpace.Core ℝ
    (GenuineCore x d S hS hAb anchor D26 hn G part H) :=
  productPreInner (N0.form j)
    (pullbackPreInner (N2.form j) (signedSelfDual x d S hS hAb anchor D26 hn G part H).subtype)

/- Degree two already carries 1/(2!) in PhysicalNorm.physical_inner.
The genuine target therefore has the original one-half exterior factor. -/
theorem genuineForm_inner (j : ℕ)
    (a b : GenuineCore x d S hS hAb anchor D26 hn G part H) :
    (genuineForm x d S hS hAb anchor D26 hn G part H N0 N2 j).inner a b =
      (N0.form j).inner a.1 b.1 + (N2.form j).inner a.2.val b.2.val := rfl


end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
