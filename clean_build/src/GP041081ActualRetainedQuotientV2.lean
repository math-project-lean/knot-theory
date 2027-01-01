import GP041081ActualRetainedTangentV3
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
abbrev originalRetainedNormalFiber (z : originalSurfacePortion x d S.completion) :=
  V4 ⧸ originalRetainedTangentPlane x d n S z

def retainedPhysicalNormalReadout (z : originalSurfacePortion x d S.completion) :
    V4 →ₗ[ℝ] originalRetainedNormalFiber x d n S z :=
  (originalRetainedTangentPlane x d n S z).mkQ.comp
    (retainedOrdinaryTangent x d n S z).symm.toLinearMap

theorem retainedPhysicalNormalReadout_kernel (z : originalSurfacePortion x d S.completion) :
    (retainedPhysicalNormalReadout x d n S z).ker =
      actualTangentPlane x d n S (retainedInDivisor x d S.completion z) := by
  let := S.completion.surfaceCharts
  let := S.completion.ambientCharts
  rw [actual_retained_tangent_plane]
  ext v
  change (originalRetainedTangentPlane x d n S z).mkQ ((retainedOrdinaryTangent x d n S z).symm v)=0 ↔
    ∃ w, retainedOrdinaryTangent x d n S z (mfderiv I2 I4 (Completion.surfaceMap d.disk) z.val w)=v
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w,(congrArg (retainedOrdinaryTangent x d n S z) hw).trans
      ((retainedOrdinaryTangent x d n S z).apply_symm_apply v)⟩
  · rintro ⟨w,rfl⟩
    exact ⟨w,((retainedOrdinaryTangent x d n S z).symm_apply_apply _).symm⟩

theorem retainedPhysicalNormalReadout_surjective (z : originalSurfacePortion x d S.completion) :
    Surjective (retainedPhysicalNormalReadout x d n S z) :=
  (Submodule.mkQ_surjective (originalRetainedTangentPlane x d n S z)).comp
    (retainedOrdinaryTangent x d n S z).symm.surjective

def retainedNormalQuotientEquiv (z : originalSurfacePortion x d S.completion) :
    physicalNormalFiber x d n S (retainedInDivisor x d S.completion z) ≃ₗ[ℝ]
      originalRetainedNormalFiber x d n S z :=
  (Submodule.quotEquivOfEq _ _ (retainedPhysicalNormalReadout_kernel x d n S z).symm).trans
    (LinearMap.quotKerEquivOfSurjective (retainedPhysicalNormalReadout x d n S z)
      (retainedPhysicalNormalReadout_surjective x d n S z))

theorem retainedNormalQuotientEquiv_projection (z : originalSurfacePortion x d S.completion) (v : V4) :
    retainedNormalQuotientEquiv x d n S z
      (physicalNormalProjection x d n S (retainedInDivisor x d S.completion z) v) =
      retainedPhysicalNormalReadout x d n S z v := rfl
#print axioms retainedPhysicalNormalReadout_kernel
#print axioms retainedNormalQuotientEquiv_projection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041081
