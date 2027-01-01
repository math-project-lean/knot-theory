import GP041078ActualFourSlotV4
import Mathlib.LinearAlgebra.Dimension.Finrank
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041078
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
theorem same_P_incoming_clock_normal_positive (P : GP03Data x d n S hn D7) :
    ∃ (OS : SmoothOrientation (n:=2) (OriginalSigma x d S.completion))
      (OX : SmoothOrientation (n:=4) (ActualTwoCapAttachment x d S.completion)),
      (∀ y w, 0 < OS.topForm y w ↔ actualSigmaRay x d S.completion (GP031044Record.actual_same_completion x d n S) y w) ∧
      (∀ y w, 0 < OX.topForm y w ↔ positiveQuotientFrame x d S.completion y w) ∧
      ∀ z : physicalIncomingDisk, ∃ A : (physicalNormalFiber x d n S (incomingDiskInDivisor x d S.completion z)) [⋀^Fin 2]→ₗ[ℝ] ℝ,
        A ≠ 0 ∧ 0 < A (incomingClockQuotientBasis x d n S z) ∧
        ∀ (b : Module.Basis (Fin 2) ℝ V2)
          (c : Module.Basis (Fin 2) ℝ (physicalNormalFiber x d n S (incomingDiskInDivisor x d S.completion z)))
          (h : Fin 2 → V4),
          (∀ i, physicalNormalProjection x d n S (incomingDiskInDivisor x d S.completion z) (h i) = c i) →
          OS.topForm (incomingDiskInDivisor x d S.completion z) b * A c =
            OX.topForm (incomingDiskInDivisor x d S.completion z).val
              (ambientWithLifts x d n S hn D7 P (incomingDiskInDivisor x d S.completion z) b h) := by
  obtain ⟨os,ox,hs,hx,ha⟩ := intrinsicPhysicalNormalArea x d n S hn D7 P
  refine ⟨os,ox,hs,hx,?_⟩
  intro z
  obtain ⟨A,hA,hcal⟩ := ha (incomingDiskInDivisor x d S.completion z)
  refine ⟨A,hA,?_,hcal⟩
  have sp := (hs _ _).mpr (incomingSurfaceBasis_positive x d n S z)
  have ap := (hx _ _).mpr (incomingActualFourFrame_positive x d n S z)
  have hc := hcal (incomingSurfaceBasis x d n S z) (incomingClockQuotientBasis x d n S z)
    (fun i => incomingNormalFrameLift x d n S z (Complex.orthonormalBasisOneI i))
    (incomingClockQuotientBasis_lifts x d n S z)
  rw [incoming_actual_four_slot_readback] at hc
  have hp : 0 < os.topForm (incomingDiskInDivisor x d S.completion z) (incomingSurfaceBasis x d n S z) * A (incomingClockQuotientBasis x d n S z) := hc.symm ▸ ap
  exact (mul_pos_iff_of_pos_left sp).mp hp
#print axioms same_P_incoming_clock_normal_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041078
