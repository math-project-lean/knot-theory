import GP041082ActualNormalGermV3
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
def retainedChartNormalDerivative (C : AdaptedNormalChart G) (p : Completion.Ambient d.disk) : V4 →L[ℝ] ℂ := by
  letI := G.ambientCharts
  exact incomingNormalCoordinate.comp (mfderiv I4 I4 C.chart.symm p)

theorem original_retained_normal_derivative_comp_zero (C : AdaptedNormalChart G)
    (z : Completion.Surface d.disk) (hz : Completion.surfaceMap d.disk z ∈ C.chart.target) :
    letI := G.surfaceCharts; letI := G.ambientCharts
    (retainedChartNormalDerivative x d G C (Completion.surfaceMap d.disk z)).comp
      (mfderiv I2 I4 (Completion.surfaceMap d.disk) z) = 0 := by
  let := G.surfaceCharts; let := G.ambientCharts
  have hc := (C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hj := (G.surfaceEmbedding.contMDiff z).mdifferentiableAt (by simp)
  have he := mfderiv_comp z incomingNormalCoordinate.mdifferentiableAt (hc.comp z hj)
  have hn : mfderiv I4 𝓘(ℝ,ℂ) incomingNormalCoordinate (C.chart.symm (Completion.surfaceMap d.disk z)) = incomingNormalCoordinate := by
    rw [mfderiv_eq_fderiv]
    exact incomingNormalCoordinate.fderiv
  change mfderiv I2 𝓘(ℝ,ℂ) (incomingNormalCoordinate ∘ (C.chart.symm ∘ Completion.surfaceMap d.disk)) z =
    (mfderiv I4 𝓘(ℝ,ℂ) incomingNormalCoordinate (C.chart.symm (Completion.surfaceMap d.disk z))).comp
      (mfderiv I2 I4 (C.chart.symm ∘ Completion.surfaceMap d.disk) z) at he
  rw [hn,mfderiv_comp z hc hj] at he
  have hz0 := original_retained_normal_composite_derivative_zero x d G C z hz
  change mfderiv I2 𝓘(ℝ,ℂ) (incomingNormalCoordinate ∘ (C.chart.symm ∘ Completion.surfaceMap d.disk)) z = 0 at hz0
  rw [he] at hz0
  exact hz0

theorem original_retained_tangent_le_normal_kernel (C : AdaptedNormalChart G)
    (z : Completion.Surface d.disk) (hz : Completion.surfaceMap d.disk z ∈ C.chart.target) :
    letI := G.surfaceCharts; letI := G.ambientCharts
    (mfderiv I2 I4 (Completion.surfaceMap d.disk) z).toLinearMap.range ≤
      (retainedChartNormalDerivative x d G C (Completion.surfaceMap d.disk z)).toLinearMap.ker := by
  let := G.surfaceCharts; let := G.ambientCharts
  rintro v ⟨w,rfl⟩
  exact congrArg (fun L : V2 →L[ℝ] ℂ => L w)
    (original_retained_normal_derivative_comp_zero x d G C z hz)
#print axioms original_retained_normal_derivative_comp_zero
#print axioms original_retained_tangent_le_normal_kernel
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041082
