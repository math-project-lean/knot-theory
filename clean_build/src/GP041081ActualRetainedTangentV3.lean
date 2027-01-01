import GP041078SamePPositiveClockV3
import Mathlib.LinearAlgebra.Dimension.Finrank
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041081
open GP041073 GP041070 GP041071 GP041072 GP031055 GP031059
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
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
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Geometry.SurfaceLocalGeometry
local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2
local notation "I4" => 𝓡 4
open SourceActualTwoCapDivisor001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045ReadbackV2
universe u
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open SourceActualIncomingBallNative001 SourceNativeComplexCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031060
open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 Geometry.GG02.FullFamily809
open Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013.ASDGeometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031062
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031063
open Geometry.GG02.Outgoing809
open SourceCapBranchedCarrier SourceActualCapCyclicCover SourceActualCapNormalCharts
open GP031057 GP031065 GP031061
variable (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
variable (D7 : GG07Data x d n S hn)
local instance : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer
open GP041075 GP041076 GP041077
def retainedOrdinaryTangent (z : originalSurfacePortion x d S.completion) : V4 ≃L[ℝ] V4 := by
  letI := S.completion.ambientCharts
  let L : V4 →L[ℝ] V4 := mfderiv I4 I4 (rightInclusion (actualTwoCapOverlap x d S.completion))
    (originalSurfacePointInPiece x d S.completion z)
  have hL : Bijective L := GP041071.openPiece_mfderiv_bijective
    (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion))
    (originalPieceDiffeomorph x d S.completion (GP031044Record.actual_same_completion x d n S))
    (fun _ => rfl) (originalSurfacePointInPiece x d S.completion z)
  exact (LinearEquiv.ofBijective L.toLinearMap hL).toContinuousLinearEquiv

def originalRetainedTangentPlane (z : originalSurfacePortion x d S.completion) : Submodule ℝ V4 := by
  letI := S.completion.surfaceCharts
  letI := S.completion.ambientCharts
  exact (mfderiv I2 I4 (Completion.surfaceMap d.disk) z.val).toLinearMap.range

theorem actual_retained_tangent_plane (z : originalSurfacePortion x d S.completion) :
    letI := S.completion.surfaceCharts
    letI := S.completion.ambientCharts
    actualTangentPlane x d n S (retainedInDivisor x d S.completion z) =
      ((retainedOrdinaryTangent x d n S z).toLinearMap.comp
        (mfderiv I2 I4 (Completion.surfaceMap d.disk) z.val).toLinearMap).range := by
  let := S.completion.surfaceCharts
  let := S.completion.ambientCharts
  let P0 := GP031044Record.actual_same_completion x d n S
  have sj := originalSigma_inclusion_smooth x d S.completion P0
  have sf := retainedInSigma_smooth x d S.completion P0 z
  have sur := ((actualBranch_bijective x d S.completion P0).2.2 z).2
  have hc := mfderiv_comp z ((sj _).mdifferentiableAt (by simp)) (sf.mdifferentiableAt (by simp))
  have hr : (mfderiv I2 I4 (originalSurfacePointInX x d S.completion) z).toLinearMap.range =
      actualTangentPlane x d n S (retainedInDivisor x d S.completion z) := by
    change (mfderiv I2 I4 ((Subtype.val : OriginalSigma x d S.completion → ActualTwoCapAttachment x d S.completion) ∘
      retainedInDivisor x d S.completion) z).toLinearMap.range = _
    rw [hc]
    ext v
    constructor
    · rintro ⟨w,rfl⟩; exact ⟨mfderiv I2 I2 (retainedInDivisor x d S.completion) z w,rfl⟩
    · rintro ⟨w,rfl⟩; obtain ⟨a,rfl⟩ := sur w; exact ⟨a,rfl⟩
  rw [originalSurfacePointInX_derivative x d S.completion P0 z] at hr
  exact hr.symm
#print axioms retainedOrdinaryTangent
#print axioms actual_retained_tangent_plane
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041081
