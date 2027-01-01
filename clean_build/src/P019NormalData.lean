import P019NormalTrivializations
import P019NormalReceivers
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P019NormalData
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


open P019NormalBundle P019NormalTrivializations

/-- Complete normal-bundle output on the unchanged physical quotient.
All fields are proved on the original ordinary atlas and the same D7/P. -/
structure NormalData : Prop where
  projection_exact (y : OriginalSigma x d S.completion) :
      (projection x d n S y).ker =
        (mfderiv I2 I4 (Subtype.val : OriginalSigma x d S.completion →
          ActualTwoCapAttachment x d S.completion) y).toLinearMap.range ∧
        Surjective (projection x d n S y)
  fiber_rank_two (y : OriginalSigma x d S.completion) :
      Module.finrank ℝ (Fiber x d n S y) = 2
  smooth_vector_bundle :
      letI := totalSpaceTopology x d n S hn D7 P
      letI := (prebundle x d n S hn D7 P).toFiberBundle
      letI := (prebundle x d n S hn D7 P).toVectorBundle
      ContMDiffVectorBundle ∞ V2 (Fiber x d n S) I2
  original_quotient_topology
      (y : OriginalSigma x d S.completion) :
      letI := totalSpaceTopology x d n S hn D7 P
      IsInducing (Bundle.TotalSpace.mk (F := V2) y : Fiber x d n S y →
        Bundle.TotalSpace V2 (Fiber x d n S))
  trivialization_projection
      (i : (positiveFrameCover x d n S hn D7 P).Index)
      (y : OriginalSigma x d S.completion) (v : V4) :
      (trivialization x d n S hn D7 P i ⟨y, projection x d n S y v⟩).2 =
        (positiveFrameCover x d n S hn D7 P).frame i y
          (physicalNormalProjection x d n S y v)
  positive_frame_projection_readback
      (i : (positiveFrameCover x d n S hn D7 P).Index)
      (y : OriginalSigma x d S.completion)
      (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i) (v : V4) :
      (positiveFrameCover x d n S hn D7 P).frame i y (projection x d n S y v) =
        TE09.LocalFrame.correction i.2
          (((actualNormalPatch x d n S hn D7 P i.1).block y).inverse
            (actualAmbientChange x d n S i.1 y v)).2
  positive_normal_basis
      (i : (positiveFrameCover x d n S hn D7 P).Index)
      (y : OriginalSigma x d S.completion)
      (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i) :
      0 < actualNormalForm x d n S hn D7 P y
        (TE09.LocalFrame.basis ((positiveFrameCover x d n S hn D7 P).frame i y))
  tangent_first_physical_orientation
      (i : (positiveFrameCover x d n S hn D7 P).Index)
      (y : OriginalSigma x d S.completion)
      (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i)
      (b : Module.Basis (Fin 2) ℝ V2)
      (hb : actualSigmaRay x d S.completion (GP031044Record.actual_same_completion x d n S) y b) :
      positiveQuotientFrame x d S.completion y.val
        (adaptedBasis x d n S hn D7 P y b
          (TE09.LocalFrame.basis ((positiveFrameCover x d n S hn D7 P).frame i y)))
  transition_identity
      (i : (positiveFrameCover x d n S hn D7 P).Index)
      (y : OriginalSigma x d S.completion) :
      transition x d n S hn D7 P i i y = ContinuousLinearEquiv.refl ℝ V2
  transition_cocycle
      (i j k : (positiveFrameCover x d n S hn D7 P).Index)
      (y : OriginalSigma x d S.completion) (v : V2) :
      transition x d n S hn D7 P j k y (transition x d n S hn D7 P i j y v) =
        transition x d n S hn D7 P i k y v
  transition_projection
      (i j : (positiveFrameCover x d n S hn D7 P).Index)
      (y : OriginalSigma x d S.completion) (v : V4) :
      transition x d n S hn D7 P i j y
        ((positiveFrameCover x d n S hn D7 P).frame i y (projection x d n S y v)) =
        (positiveFrameCover x d n S hn D7 P).frame j y (projection x d n S y v)
  transition_smooth
      (i j : (positiveFrameCover x d n S hn D7 P).Index) :
      ContMDiffOn I2 𝓘(ℝ,V2 →L[ℝ] V2) ∞
        (fun y => (transition x d n S hn D7 P i j y : V2 →L[ℝ] V2))
        ((positiveFrameCover x d n S hn D7 P).source i ∩
          (positiveFrameCover x d n S hn D7 P).source j)
  transition_positive
      (i j : (positiveFrameCover x d n S hn D7 P).Index)
      (y : OriginalSigma x d S.completion)
      (hi : y ∈ (positiveFrameCover x d n S hn D7 P).source i)
      (hj : y ∈ (positiveFrameCover x d n S hn D7 P).source j) :
      0 < (transition x d n S hn D7 P i j y : V2 →L[ℝ] V2).det
  actual_trivialization_transition
      (i j : (positiveFrameCover x d n S hn D7 P).Index)
      (y : OriginalSigma x d S.completion)
      (hi : y ∈ (positiveFrameCover x d n S hn D7 P).source i)
      (hj : y ∈ (positiveFrameCover x d n S hn D7 P).source j) :
      letI := totalSpaceTopology x d n S hn D7 P
      (trivialization x d n S hn D7 P i).coordChangeL ℝ
        (trivialization x d n S hn D7 P j) y = transition x d n S hn D7 P i j y
  actual_trivialization_transition_positive
      (i j : (positiveFrameCover x d n S hn D7 P).Index)
      (y : OriginalSigma x d S.completion)
      (hi : y ∈ (positiveFrameCover x d n S hn D7 P).source i)
      (hj : y ∈ (positiveFrameCover x d n S hn D7 P).source j) :
      letI := totalSpaceTopology x d n S hn D7 P
      0 < ((trivialization x d n S hn D7 P i).coordChangeL ℝ
        (trivialization x d n S hn D7 P j) y : V2 →L[ℝ] V2).det
  quotient_projection_chart_smooth
      (i : (positiveFrameCover x d n S hn D7 P).Index) :
      ContMDiffOn ((I2).prod I4) 𝓘(ℝ,V2) ∞
        (fun q : OriginalSigma x d S.completion × V4 =>
          (positiveFrameCover x d n S hn D7 P).frame i q.1
            (projection x d n S q.1
              ((actualAmbientChange x d n S i.1 q.1).inverse q.2)))
        ((positiveFrameCover x d n S hn D7 P).source i ×ˢ univ)
  positiveNormalLift_projection
      (i : (positiveFrameCover x d n S hn D7 P).Index)
      (y : OriginalSigma x d S.completion)
      (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i) (w : V2) :
      projection x d n S y (positiveNormalLift x d n S hn D7 P i y w) =
        ((positiveFrameCover x d n S hn D7 P).frame i y).symm w
  positiveNormalLift_chart_smooth
      (i : (positiveFrameCover x d n S hn D7 P).Index) :
      ContMDiffOn ((I2).prod 𝓘(ℝ,V2)) I4 ∞
        (fun q : OriginalSigma x d S.completion × V2 =>
          actualAmbientChange x d n S i.1 q.1
            (positiveNormalLift x d n S hn D7 P i q.1 q.2))
        ((positiveFrameCover x d n S hn D7 P).source i ×ˢ univ)

/-- The actual construction requires no new geometric or clock hypothesis. -/
theorem actualNormalData : NormalData x d n S hn D7 P where
  projection_exact := P019NormalBundle.projection_exact x d n S
  fiber_rank_two := P019NormalBundle.fiber_rank_two x d n S hn D7 P
  smooth_vector_bundle := P019NormalBundle.smooth_vector_bundle x d n S hn D7 P
  original_quotient_topology := P019NormalTrivializations.original_quotient_topology x d n S hn D7 P
  trivialization_projection := P019NormalBundle.trivialization_projection x d n S hn D7 P
  positive_frame_projection_readback := P019NormalBundle.positive_frame_projection_readback x d n S hn D7 P
  positive_normal_basis := P019NormalBundle.positive_normal_basis x d n S hn D7 P
  tangent_first_physical_orientation := P019NormalBundle.tangent_first_physical_orientation x d n S hn D7 P
  transition_identity := P019NormalBundle.transition_identity x d n S hn D7 P
  transition_cocycle := P019NormalBundle.transition_cocycle x d n S hn D7 P
  transition_projection := P019NormalBundle.transition_projection x d n S hn D7 P
  transition_smooth := P019NormalBundle.transition_smooth x d n S hn D7 P
  transition_positive := P019NormalBundle.transition_positive x d n S hn D7 P
  actual_trivialization_transition := P019NormalTrivializations.actual_trivialization_transition x d n S hn D7 P
  actual_trivialization_transition_positive := P019NormalTrivializations.actual_trivialization_transition_positive x d n S hn D7 P
  quotient_projection_chart_smooth := P019NormalBundle.quotient_projection_chart_smooth x d n S hn D7 P
  positiveNormalLift_projection := P019NormalBundle.positiveNormalLift_projection x d n S hn D7 P
  positiveNormalLift_chart_smooth := P019NormalBundle.positiveNormalLift_chart_smooth x d n S hn D7 P

#print axioms actualNormalData
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019NormalData
