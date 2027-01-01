import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03OriginalThreeSurfacePatches
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03ThreeActualBranchDiffeomorphisms
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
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
open Geometry.GP01 Geometry.GP02
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open SourceUnknotNormalCoordinates
open Geometry.GG01.IncomingSign
open KnotHolonomy.Dots.Development.FlatCorrespondence
local notation "J" => SurfaceAngleTimeModel
local notation "RP" => 𝓘(ℝ,ℝ×ℝ)


local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2


open KnotHolonomy.Geometry.SurfaceLocalGeometry

open Filter Topology
open scoped Topology
set_option quotPrecheck false
local notation "S" => (sourceCapSurface x).core.carrier
local notation "SC" => OpenPartialHomeomorph S HalfPlane





open SurfaceOrient
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
local notation "Y" => OriginalSigma x d G
variable (P : GP01Data x d G)
local notation "R" => actualSigmaRay x d G P
theorem actualSigmaSmoothOrientation (P : GP01Data x d G) :
    letI := originalSigmaChartedSpace x d G
    ∃O : SmoothOrientation (n:=2) Y,∀q w,0<O.topForm q w ↔ actualSigmaRay x d G P q w := by
  letI := originalSigmaChartedSpace x d G; letI := originalSigmaIsManifold x d G P
  letI := originalSigma_compact x d G; letI := originalSigmaHausdorff x d G
  apply compactRealization _ (actualSigmaRay_nonempty x d G P)
  intro q
  obtain ⟨z,rfl⟩ := surfacePiecePoint_surjective x d G q
  rcases z with (z|z)|z
  · exact actualOutgoingRealizedPatch x d G P z (outSigmaBranchDiffeomorph x d G P) (fun _=>rfl)
  · exact actualIncomingRealizedPatch x d G P z (inSigmaBranchDiffeomorph x d G P) (fun _=>rfl)
  · letI := G.surfaceCharts; letI := G.surfaceManifold
    exact actualRetainedRealizedPatch x d G P z (retSigmaBranchDiffeomorph x d G P) (fun _=>rfl)
#print axioms actualSigmaSmoothOrientation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
