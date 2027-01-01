import GP041082SameSActualConsumer
import Mathlib.LinearAlgebra.Dimension.Finrank
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041083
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
open GP041082
theorem actual_chart_inverse_derivative_identity (C : AdaptedNormalChart G)
    (p : Completion.Ambient d.disk) (hp : p ∈ C.chart.target) :
    letI := G.ambientCharts
    (mfderiv I4 I4 C.chart.symm p).comp
      (mfderiv I4 I4 C.chart (C.chart.symm p)) = ContinuousLinearMap.id ℝ V4 := by
  let := G.ambientCharts
  let q := C.chart.symm p
  have hq : q ∈ C.chart.source := C.chart.map_target hp
  have hf := (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have hi := (C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hp)).mdifferentiableAt (by simp)
  have hir : MDifferentiableAt I4 I4 C.chart.symm (C.chart q) := by
    simpa only [q,C.chart.right_inv hp] using hi
  have hc := mfderiv_comp q hir hf
  have hid : mfderiv I4 I4 (C.chart.symm ∘ C.chart) q = ContinuousLinearMap.id ℝ V4 := by
    rw [mfderiv_eq_fderiv]
    have he : (C.chart.symm ∘ C.chart) =ᶠ[𝓝 q] id := C.chart.eventually_left_inverse hq
    rw [he.fderiv_eq]
    exact fderiv_id
  rw [hid] at hc
  have hcp : C.chart q = p := C.chart.right_inv hp
  rw [hcp] at hc
  exact hc.symm

def actualRetainedNormalLift (C : AdaptedNormalChart G)
    (p : Completion.Ambient d.disk) : ℂ →L[ℝ] V4 := by
  letI := G.ambientCharts
  exact (mfderiv I4 I4 C.chart (C.chart.symm p)).comp incomingNormalEmbedding.toContinuousLinearMap

theorem actual_retained_normal_lift_readback (C : AdaptedNormalChart G)
    (p : Completion.Ambient d.disk) (hp : p ∈ C.chart.target) (w : ℂ) :
    retainedChartNormalDerivative x d G C p (actualRetainedNormalLift x d G C p w) = w := by
  let := G.ambientCharts
  have hi := actual_chart_inverse_derivative_identity x d G C p hp
  have hv := congrArg (fun L : V4 →L[ℝ] V4 => L (incomingNormalEmbedding w)) hi
  change incomingNormalCoordinate
    ((mfderiv I4 I4 C.chart.symm p)
      ((mfderiv I4 I4 C.chart (C.chart.symm p)) (incomingNormalEmbedding w))) = w
  rw [show (mfderiv I4 I4 C.chart.symm p)
      ((mfderiv I4 I4 C.chart (C.chart.symm p)) (incomingNormalEmbedding w)) =
      incomingNormalEmbedding w from hv]
  exact incomingNormalCoordinate_embedding w
#print axioms actual_retained_normal_lift_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041083
