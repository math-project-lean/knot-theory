import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ActualSigmaOriginalPositiveSurfaceCover
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualCapInteriorCollar SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
open Geometry.GP02
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

def sigmaCT08RetainedMap : C(originalSurfacePortion x d G, OriginalSigma x d G) :=
  ⟨retainedInDivisor x d G,(retainedInDivisor_open x d G).continuous⟩
def sigmaCT08IncomingMap : C(physicalIncomingDisk, OriginalSigma x d G) :=
  ⟨incomingDiskInDivisor x d G,(incomingDiskInDivisor_isOpenEmbedding x d G).continuous⟩
def sigmaCT08OutgoingMap : C(outgoingParameterOpen x d, OriginalSigma x d G) :=
  ⟨pushedOutgoingToFull x d G,(pushedOutgoingToFull_isOpenEmbedding x d G).continuous⟩

/-- The original three maps into the same physical Σ. The outgoing chain
is subtracted, not normalized by choosing the sign of a surface class. -/
def sigmaCT08ClosedChain
    (z : (integralSingularChains (originalSurfacePortion x d G)).X 2)
    (a : (integralSingularChains physicalIncomingDisk).X 2)
    (b : (integralSingularChains (outgoingParameterOpen x d)).X 2) :
    (integralSingularChains (OriginalSigma x d G)).X 2 :=
  (integralSingularChainMap (sigmaCT08RetainedMap x d G)).f 2 z +
  (integralSingularChainMap (sigmaCT08IncomingMap x d G)).f 2 a -
  (integralSingularChainMap (sigmaCT08OutgoingMap x d G)).f 2 b

theorem sigmaCT08ClosedChain_boundary
    (z : (integralSingularChains (originalSurfacePortion x d G)).X 2)
    (a : (integralSingularChains physicalIncomingDisk).X 2)
    (b : (integralSingularChains (outgoingParameterOpen x d)).X 2) :
    (integralSingularChains (OriginalSigma x d G)).d 2 1 (sigmaCT08ClosedChain x d G z a b) =
      (integralSingularChainMap (sigmaCT08RetainedMap x d G)).f 1
        ((integralSingularChains (originalSurfacePortion x d G)).d 2 1 z) +
      (integralSingularChainMap (sigmaCT08IncomingMap x d G)).f 1
        ((integralSingularChains physicalIncomingDisk).d 2 1 a) -
      (integralSingularChainMap (sigmaCT08OutgoingMap x d G)).f 1
        ((integralSingularChains (outgoingParameterOpen x d)).d 2 1 b) := by
  unfold sigmaCT08ClosedChain
  rw [map_sub,map_add,integralSingularChainMap_boundary,integralSingularChainMap_boundary,
    integralSingularChainMap_boundary]

/-- Literal closure upon agreement of the original pushed boundary one-chains.
No positivity or homology class equality is an input or a conclusion here. -/
theorem sigmaCT08ClosedChain_cycle
    (z : (integralSingularChains (originalSurfacePortion x d G)).X 2)
    (a : (integralSingularChains physicalIncomingDisk).X 2)
    (b : (integralSingularChains (outgoingParameterOpen x d)).X 2)
    (match_boundary :
      (integralSingularChainMap (sigmaCT08RetainedMap x d G)).f 1
        ((integralSingularChains (originalSurfacePortion x d G)).d 2 1 z) =
      (integralSingularChainMap (sigmaCT08OutgoingMap x d G)).f 1
        ((integralSingularChains (outgoingParameterOpen x d)).d 2 1 b) -
      (integralSingularChainMap (sigmaCT08IncomingMap x d G)).f 1
        ((integralSingularChains physicalIncomingDisk).d 2 1 a)) :
    (integralSingularChains (OriginalSigma x d G)).d 2 1 (sigmaCT08ClosedChain x d G z a b) = 0 := by
  rw [sigmaCT08ClosedChain_boundary,match_boundary,sub_add_cancel,sub_self]
#print axioms sigmaCT08ClosedChain_boundary
#print axioms sigmaCT08ClosedChain_cycle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
