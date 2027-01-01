import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24CanonicalFrameLaws
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24ConsumerGG25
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
set_option trace.profiler false in
structure GG24FramePacket (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : AbelianBoundary S) (anchor : Circle) where
  path_independent : ∀{a b : ActualBoundaryCover x d n}(p q : Path a b),
    actualCoverPathAction x d S hAb p=actualCoverPathAction x d S hAb q
  loop_identity : ∀(a : ActualBoundaryCover x d n)(p : Path a a),actualCoverPathAction x d S hAb p=1
  inverse_left : ∀e v,(actualCanonicalPhysicalFrame x d S hS hAb anchor e).symm (actualCanonicalPhysicalFrame x d S hS hAb anchor e v)=v
  inverse_right : ∀e v,actualCanonicalPhysicalFrame x d S hS hAb anchor e ((actualCanonicalPhysicalFrame x d S hS hAb anchor e).symm v)=v
  metric : ∀e a b,inner ℝ (actualCanonicalPhysicalFrame x d S hS hAb anchor e a) (actualCanonicalPhysicalFrame x d S hS hAb anchor e b)=inner ℝ a b
  bracket : ∀e a b,actualCanonicalPhysicalFrame x d S hS hAb anchor e (originalFibreBracket a b)=originalFibreBracket (actualCanonicalPhysicalFrame x d S hS hAb anchor e a) (actualCanonicalPhysicalFrame x d S hS hAb anchor e b)
  volume : ∀e a b c,(1/2:ℝ)*inner ℝ (originalFibreBracket (actualCanonicalPhysicalFrame x d S hS hAb anchor e a) (actualCanonicalPhysicalFrame x d S hS hAb anchor e b)) (actualCanonicalPhysicalFrame x d S hS hAb anchor e c)=fibreVolume S hS hAb anchor a b c
  initial_normalization : ∀(e : ActualPulledEndCover x d S)(v : AdjointModel),
    originalAdjointEndFrame S.bundle true e.val.2.val e.val.2.property (actualCanonicalPhysicalFrame x d S hS hAb anchor e (initialFrame S hS hAb anchor v))=
    actualChosenCoverModelFrame x d S hAb e.val.1
      (actualBoundaryPathAction x d S hAb (actualInitialBoundaryPath x d S hS hAb anchor)
        (actualInitialToEndTransition x d S hS hAb anchor v))
  projection_readback : ∀e : ActualPulledEndCover x d S,
    actualBoundaryCoverProjection x d n e.val.1=actualPhysicalEndProjection S.completion true e.val.2

namespace GG24FramePacket

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)

set_option trace.profiler false in
def ofActual : GG24FramePacket x d S hS hAb anchor where
  path_independent := actualCoverPathAction_independent_ofOriginal x d S hS hAb hPositive anchor D20
  loop_identity := actualCoverPathAction_loop_one x d S hS hAb hPositive anchor D20 (GG22Data.ofOriginal x d)
  inverse_left := actualCanonicalPhysicalFrame_inverse_left x d S hS hAb anchor
  inverse_right := actualCanonicalPhysicalFrame_inverse_right x d S hS hAb anchor
  metric := actualCanonicalPhysicalFrame_metric x d S hS hAb anchor
  bracket := actualCanonicalPhysicalFrame_bracket x d S hS hAb anchor
  volume := actualCanonicalPhysicalFrame_volume x d S hS hAb anchor
  initial_normalization := actualCanonicalPhysicalFrame_initial_normalization x d S hS hAb anchor
  projection_readback := fun e=>e.property
end GG24FramePacket
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG24FramePacket.ofActual
