import GP041082ActualKernelEqualityV4
import Mathlib.LinearAlgebra.Dimension.Finrank
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041082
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
open Filter Topology
open GP041081
def sameSRetainedChartQuotientEquiv (C : AdaptedNormalChart S.completion)
    (z : originalSurfacePortion x d S.completion)
    (hz : Completion.surfaceMap d.disk z.val ∈ C.chart.target) :
    originalRetainedNormalFiber x d n S z ≃ₗ[ℝ] ℂ := by
  letI := S.completion.surfaceCharts; letI := S.completion.ambientCharts
  let L := retainedChartNormalDerivative x d S.completion C (Completion.surfaceMap d.disk z.val)
  have hk : L.toLinearMap.ker = originalRetainedTangentPlane x d n S z :=
    original_retained_normal_kernel_eq x d S.completion C z.val hz
  exact (Submodule.quotEquivOfEq _ _ hk.symm).trans
    (LinearMap.quotKerEquivOfSurjective L.toLinearMap
      (actual_retained_normal_derivative_surjective x d S.completion C _ hz))

def sameSFullRetainedChartQuotientEquiv (C : AdaptedNormalChart S.completion)
    (z : originalSurfacePortion x d S.completion)
    (hz : Completion.surfaceMap d.disk z.val ∈ C.chart.target) :
    physicalNormalFiber x d n S (retainedInDivisor x d S.completion z) ≃ₗ[ℝ] ℂ :=
  (retainedNormalQuotientEquiv x d n S z).trans
    (sameSRetainedChartQuotientEquiv x d n S C z hz)

theorem sameSFullRetainedChartQuotientEquiv_actual_readback (C : AdaptedNormalChart S.completion)
    (z : originalSurfacePortion x d S.completion)
    (hz : Completion.surfaceMap d.disk z.val ∈ C.chart.target) (v : V4) :
    sameSFullRetainedChartQuotientEquiv x d n S C z hz
      (physicalNormalProjection x d n S (retainedInDivisor x d S.completion z) v) =
      retainedChartNormalDerivative x d S.completion C (Completion.surfaceMap d.disk z.val)
        ((retainedOrdinaryTangent x d n S z).symm v) := rfl
#print axioms sameSRetainedChartQuotientEquiv
#print axioms sameSFullRetainedChartQuotientEquiv_actual_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041082
