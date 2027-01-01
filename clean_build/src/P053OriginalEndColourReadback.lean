import P053OriginalPhysicalTensor
import P053OriginalDeepEndGeometry

/-! Read the same original compact-core tensor in the actual original
product-end tangent and colour frames.  Every tensor slot is transported.
The base point equality refers to the original physical maps; the native
tensor is not replaced by a freely chosen product section. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OriginalEndTensor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P026Ordinary P037OriginalProduct P037OriginalFlat P037SameWitness P037BandPoints P037ActualNative
open KnotHolonomy.P002I02 NativeFiniteJets P053OriginalDeepEnd P053OriginalProductMetric
universe u
variable (x : TargetSpectralPoint)
variable (d : SourceWorkingDisk x) (n : ℕ)
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
variable (hS : S.GeometryConditions) (hn : 0 < n)
variable (hAb : AbelianBoundary S) (anchor : Circle) [NeZero n]
variable (w : Paired x d n S hn anchor)


def incomingColour (hR : ReductionEndCondition S.bundle S.normalReduction)
    (p : Complement unknotRepresentative × Completion.PositiveTime) :
    AdjointModel ≃ₗᵢ[ℝ] InitialFibre x d S hS hAb anchor :=
  (actualOriginalFrame S.bundle (incomingSourcePoint x d n S p)).trans
    (incomingFibre x d n S hn anchor w hS hAb hR p.1 p.2).symm


def outgoingColour (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime) :
    AdjointModel ≃ₗᵢ[ℝ] InitialFibre x d S hS hAb anchor :=
  (actualOriginalFrame S.bundle (outgoingSourcePoint x d n S p)).trans
    (outgoingFibre x d n S hn anchor w hS hAb p.1 p.2).symm

#print axioms incomingColour
#print axioms outgoingColour
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OriginalEndTensor
