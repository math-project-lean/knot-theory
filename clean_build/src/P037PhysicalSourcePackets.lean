import P037OriginalBandSourcePoints
import P037OriginalCalibratedCopy

/-! Genuine original physical SOURCE scalar, source one-form, and hodgeAt-SD2
copy into the same incoming cylinder and its own auxiliary cap. The literal
old physical frame and both actual base tangent slots are composed; no
product-coordinate self-duality is substituted for the SOURCE predicate. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalProduct
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure
open P037Matching P037Hodge P037BandPoints P037SameWitness
open P037OriginalFlat
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (hn : 0<n)
  (hAb : AbelianBoundary S) (anchor : Circle) [NeZero n]
  (w : Paired x d n S hn anchor) (hR : ReductionEndCondition S.bundle S.normalReduction)
local notation "F" => InitialFibre x d S hS hAb anchor

/-- Original SOURCE packet: the star is literally S.metricData's hodgeAt
at the original physical point; the one-form has the same true tangent. -/
def PhysicalSourcePacket (q : Complement S.completion) :=
  Fiber S.bundle q × (TangentSpace (𝓡 4) q →L[ℝ] Fiber S.bundle q) ×
    {A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] Fiber S.bundle q //
      hodgeAt S.completion S.metricData.metric q A=A}

abbrev IncomingPhysicalSourcePacket (y : Complement unknotRepresentative) (s : BandOffset w.B.gamma) :=
  PhysicalSourcePacket x d n S
    (incomingSourcePoint x d n S (incomingRegularBandParameter x d n S hn anchor w y s))

#print axioms PhysicalSourcePacket

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalProduct
