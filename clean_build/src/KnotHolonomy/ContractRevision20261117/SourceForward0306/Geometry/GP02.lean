import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP02OriginalOrientationOnX
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP02ActualXCompact
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open Geometry.GP01 Geometry.GP02 SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
universe u

/-- The compact, oriented, ordinary smooth base on the literal original X.
The orientation is recorded by its positive tangent-ray, not by the density
of the original native metric. Neither topology nor physical pointmap is changed. -/
structure GP02Data (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (G : Completion.Geometry d.disk) where
  ordinaryCharts : ChartedSpace V4 (ActualTwoCapAttachment x d G)
  ordinaryCharts_eq : ordinaryCharts = actualPieceChartedSpace x d G
  ordinaryManifold :
    letI := ordinaryCharts
    IsManifold 𝓘(ℝ,V4) ∞ (ActualTwoCapAttachment x d G)
  hausdorff : T2Space (ActualTwoCapAttachment x d G)
  secondCountable : SecondCountableTopology (ActualTwoCapAttachment x d G)
  compact : CompactSpace (ActualTwoCapAttachment x d G)
  boundaryless :
    letI := ordinaryCharts
    BoundarylessManifold 𝓘(ℝ,V4) (ActualTwoCapAttachment x d G)
  positive : ActualTwoCapAttachment x d G → (Fin 4 → V4) → Prop
  positive_piece (p : Piece x d G) (v : Fin 4 → V4) :
    positive (collarQuotient (actualTwoCapOverlap x d G) p) v ↔ piecePositive x d G p v

def buildGP02 (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (G : Completion.Geometry d.disk) (P : GP01Data x d G) : GP02Data x d G where
  ordinaryCharts := actualPieceChartedSpace x d G
  ordinaryCharts_eq := rfl
  ordinaryManifold := actualOrdinaryIsManifold x d G P
  hausdorff := actualTwoCapAttachment_t2Space x d G
  secondCountable := actualTwoCapAttachment_secondCountable x d G
  compact := actualQuotient_compact x d G
  boundaryless := actualOrdinaryBoundaryless x d G P
  positive := positiveQuotientFrame x d G
  positive_piece := positiveQuotientFrame_piece x d G P

def actualGP02 (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega) : GP02Data x d S.completion :=
  buildGP02 x d S.completion (actualGP01 x d n S)

def nativeAtlasTopology {M : Type*} (t : TopologicalSpace M)
    (_ : @NativeAtlasData M t) : TopologicalSpace M := t

/-- The ordinary atlas and native atlas are on exactly the same quotient
topology. This identifies no differentiable structures across the divisor. -/
theorem gp02_native_topology_eq (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (G : Completion.Geometry d.disk) (_ : GP02Data x d G)
    (N : NativeAtlasData (ActualTwoCapAttachment x d G)) :
    quotientTopology x d G = nativeAtlasTopology (quotientTopology x d G) N := rfl

#print axioms actualGP02
#print axioms gp02_native_topology_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306
