import GP041082ActualKernelInclusionV2
import GP041082ActualInverseDerivativeV3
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
theorem actual_retained_normal_derivative_surjective (C : AdaptedNormalChart G)
    (p : Completion.Ambient d.disk) (hp : p ∈ C.chart.target) :
    Surjective (retainedChartNormalDerivative x d G C p) := by
  let := G.ambientCharts
  have hn : Surjective incomingNormalCoordinate := fun w =>
    ⟨incomingNormalEmbedding w,incomingNormalCoordinate_embedding w⟩
  exact hn.comp (actual_adapted_inverse_derivative_surjective x d G C p hp)

theorem original_retained_normal_kernel_eq (C : AdaptedNormalChart G)
    (z : Completion.Surface d.disk) (hz : Completion.surfaceMap d.disk z ∈ C.chart.target) :
    letI := G.surfaceCharts; letI := G.ambientCharts
    (retainedChartNormalDerivative x d G C (Completion.surfaceMap d.disk z)).toLinearMap.ker =
      (mfderiv I2 I4 (Completion.surfaceMap d.disk) z).toLinearMap.range := by
  let := G.surfaceCharts; let := G.ambientCharts
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_eq (original_retained_tangent_le_normal_kernel x d G C z hz)
  have hs := G.surfaceEmbedding.isImmersion.mfderiv_injective (by simp) z
  have hr := LinearMap.finrank_range_of_inj hs
  have hsur := actual_retained_normal_derivative_surjective x d G C (Completion.surfaceMap d.disk z) hz
  have hk := (retainedChartNormalDerivative x d G C (Completion.surfaceMap d.disk z)).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur,finrank_top] at hk
  norm_num at hr hk ⊢
  apply hr.trans
  have hk' : 2 + Module.finrank ℝ (retainedChartNormalDerivative x d G C (Completion.surfaceMap d.disk z)).toLinearMap.ker = 4 := hk
  exact (Nat.add_left_cancel hk').symm
#print axioms original_retained_normal_kernel_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041082
