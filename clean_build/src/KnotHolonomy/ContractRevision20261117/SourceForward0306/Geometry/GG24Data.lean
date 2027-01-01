import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24FramePacket
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24NativePacket
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint EndpointIndexContracts
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open Geometry Geometry.GG24 GG20 GG22 GG26CanonicalFibre GG21PhysicalCoefficient GG13
universe u
structure GG24Data (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : AbelianBoundary S) (anchor : Circle)
    extends GG24FramePacket x d S hS hAb anchor, GG24NativePacket x d S hS hAb anchor
namespace GG24Data
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)

def ofActual : GG24Data x d S hS hAb anchor where
  toGG24FramePacket := GG24FramePacket.ofActual x d S hS hAb hPositive anchor D20
  toGG24NativePacket := GG24NativePacket.ofActual x d S hS hAb hPositive anchor D20
/-- The produced frame is fixed to the original canonical construction, not
an abstract frame whose alignment is supplied as a new premise. -/
def frame (_D : GG24Data x d S hS hAb anchor) :=
  actualCanonicalPhysicalFrame x d S hS hAb anchor

@[simp] theorem frame_eq (D : GG24Data x d S hS hAb anchor) :
    frame x d S hS hAb anchor D=actualCanonicalPhysicalFrame x d S hS hAb anchor := rfl
end GG24Data
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG24Data.ofActual
