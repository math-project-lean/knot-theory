import P019NormalBundle
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P019NormalReceivers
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

open GP031067Consumer GP041070 GP041071 GP041073 GP031059
open TE09PhysicalNormal TE09NormalDensity
open Bundle Topology
open scoped Bundle

variable (P : GP03Data x d n S hn D7)
local instance : IsManifold I2 ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1


open P019NormalBundle

/-- The actual data required on the NE01 normal side.  Every carrier is fixed
in the type by the original X, Sigma, D7, and P. -/
structure NormalPort where
  quotient : ∀ y : OriginalSigma x d S.completion,
    V4 →ₗ[ℝ] physicalNormalFiber x d n S y
  quotient_original : quotient = physicalNormalProjection x d n S
  quotient_exact : ∀ y,
    (quotient y).ker = (mfderiv I2 I4
      (Subtype.val : OriginalSigma x d S.completion → ActualTwoCapAttachment x d S.completion)
      y).toLinearMap.range ∧ Surjective (quotient y)
  rank_two : ∀ y, Module.finrank ℝ (physicalNormalFiber x d n S y) = 2
/-- Production of the normal receiver data, without a new geometric assumption. -/
def actualNormalPort : NormalPort x d n S where
  quotient := physicalNormalProjection x d n S
  quotient_original := rfl
  quotient_exact := physicalNormal_exact x d n S
  rank_two := physicalNormal_rank_two x d n S hn D7 P

/-- NE01 uses this exact quotient map on the original ambient tangent vector. -/
def NE01_quotient (R : NormalPort x d n S)
    (y : OriginalSigma x d S.completion) (v : V4) : physicalNormalFiber x d n S y :=
  R.quotient y v

theorem NE01_actual_quotient (y : OriginalSigma x d S.completion) (v : V4) :
    NE01_quotient x d n S (actualNormalPort x d n S hn D7 P) y v =
      (actualTangentPlane x d n S y).mkQ v := rfl

/-- The actual section of the same normal bundle, as read by NE02. -/
abbrev NormalSection := ∀ y : OriginalSigma x d S.completion, physicalNormalFiber x d n S y

/-- NE02 graph point in the literal dependent total space. No tube is presupposed. -/
def NE02_graph (s : NormalSection x d n S) (y : OriginalSigma x d S.completion) :
    Bundle.TotalSpace V2 (physicalNormalFiber x d n S) := ⟨y,s y⟩

@[simp] theorem NE02_graph_base (s : NormalSection x d n S)
    (y : OriginalSigma x d S.completion) : (NE02_graph x d n S s y).proj = y := rfl

@[simp] theorem NE02_graph_fiber (s : NormalSection x d n S)
    (y : OriginalSigma x d S.completion) : (NE02_graph x d n S s y).2 = s y := rfl

/-- Local coefficients are read through the same positive physical quotient frame. -/
def NE02_coordinates (R : NormalPort x d n S)
    (s : NormalSection x d n S) (i : (positiveFrameCover x d n S hn D7 P).Index) (y : OriginalSigma x d S.completion) : V2 :=
  (positiveFrameCover x d n S hn D7 P).frame i y (s y)

theorem NE02_coordinates_zero_iff (R : NormalPort x d n S)
    (s : NormalSection x d n S) (i : (positiveFrameCover x d n S hn D7 P).Index) (y : OriginalSigma x d S.completion) :
    NE02_coordinates x d n S hn D7 P R s i y = 0 ↔ s y = 0 :=
  ((positiveFrameCover x d n S hn D7 P).frame i y).map_eq_zero_iff

theorem NE02_actual_coordinates_transition
    (s : NormalSection x d n S)
    (i j : (positiveFrameCover x d n S hn D7 P).Index)
    (y : OriginalSigma x d S.completion) :
    transition x d n S hn D7 P i j y
      (NE02_coordinates x d n S hn D7 P (actualNormalPort x d n S hn D7 P) s i y) =
      NE02_coordinates x d n S hn D7 P (actualNormalPort x d n S hn D7 P) s j y := by
  exact congrArg ((positiveFrameCover x d n S hn D7 P).frame j y)
    (((positiveFrameCover x d n S hn D7 P).frame i y).symm_apply_apply _)

/-- Positive scaling is the ordinary push-off direction of the same section. -/
def NE02_scaledSection (s : NormalSection x d n S) (epsilon : ℝ) : NormalSection x d n S :=
  fun y => epsilon • s y

theorem NE02_actual_scaled_coordinates (s : NormalSection x d n S) (epsilon : ℝ)
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (y : OriginalSigma x d S.completion) :
    NE02_coordinates x d n S hn D7 P (actualNormalPort x d n S hn D7 P)
      (NE02_scaledSection x d n S s epsilon) i y =
    epsilon • NE02_coordinates x d n S hn D7 P (actualNormalPort x d n S hn D7 P) s i y :=
  ((positiveFrameCover x d n S hn D7 P).frame i y).map_smul epsilon (s y)

theorem NE02_positive_scaling_nonzero (s : NormalSection x d n S) (epsilon : ℝ)
    (he : 0 < epsilon) (y : OriginalSigma x d S.completion) :
    NE02_scaledSection x d n S s epsilon y = 0 ↔ s y = 0 := by
  change epsilon • s y = 0 ↔ s y = 0
  simp only [smul_eq_zero, ne_of_gt he, false_or]

/-- PH08 receives the actual transition; it remains responsible for its theta,
orthonormalization, and connection equation. -/
def PH08_transition
    (i j : (positiveFrameCover x d n S hn D7 P).Index)
    (y : OriginalSigma x d S.completion) : V2 ≃L[ℝ] V2 :=
  transition x d n S hn D7 P i j y

theorem PH08_transition_positive
    (i j : (positiveFrameCover x d n S hn D7 P).Index)
    (y : OriginalSigma x d S.completion)
    (hi : y ∈ (positiveFrameCover x d n S hn D7 P).source i)
    (hj : y ∈ (positiveFrameCover x d n S hn D7 P).source j) :
    0 < (PH08_transition x d n S hn D7 P i j y : V2 →L[ℝ] V2).det :=
  transition_positive x d n S hn D7 P i j y hi hj

theorem PH08_transition_smooth
    (i j : (positiveFrameCover x d n S hn D7 P).Index) :
    ContMDiffOn I2 𝓘(ℝ,V2 →L[ℝ] V2) ∞
      (fun y => (PH08_transition x d n S hn D7 P i j y : V2 →L[ℝ] V2))
      ((positiveFrameCover x d n S hn D7 P).source i ∩
        (positiveFrameCover x d n S hn D7 P).source j) :=
  transition_smooth x d n S hn D7 P i j

#print axioms actualNormalPort
#print axioms NE01_actual_quotient
#print axioms NE02_actual_coordinates_transition
#print axioms NE02_positive_scaling_nonzero
#print axioms PH08_transition_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019NormalReceivers
