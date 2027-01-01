import P019NormalBundle

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P019NormalTrivializations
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
open TE09PhysicalNormal TE09NormalDensity P019NormalBundle
open Bundle Topology
open scoped Bundle
variable (P : GP03Data x d n S hn D7)
local instance : IsManifold I2 ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1

instance trivialization_linear
    (i : (positiveFrameCover x d n S hn D7 P).Index) :
    letI := totalSpaceTopology x d n S hn D7 P
    (trivialization x d n S hn D7 P i).IsLinear ℝ :=
  (prebundle x d n S hn D7 P).linear_trivializationOfMemPretrivializationAtlas
    (mem_range_self i)

/-- The original quotient topology on each fiber is exactly the topology
induced by its inclusion in the constructed total space. -/
theorem original_quotient_topology
    (y : OriginalSigma x d S.completion) :
    letI := totalSpaceTopology x d n S hn D7 P
    IsInducing (Bundle.TotalSpace.mk (F := V2) y : Fiber x d n S y →
      Bundle.TotalSpace V2 (Fiber x d n S)) := by
  letI := totalSpaceTopology x d n S hn D7 P
  letI := (prebundle x d n S hn D7 P).toFiberBundle
  exact FiberBundle.totalSpaceMk_isInducing V2 (Fiber x d n S) y

/-- Exact inverse-coordinate readback of the genuine bundle trivialization. -/
theorem trivialization_inverse
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (y : OriginalSigma x d S.completion)
    (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i) (v : V2) :
    letI := totalSpaceTopology x d n S hn D7 P
    (trivialization x d n S hn D7 P i).symm y v =
      ((positiveFrameCover x d n S hn D7 P).frame i y).symm v := by
  letI := totalSpaceTopology x d n S hn D7 P
  apply ((positiveFrameCover x d n S hn D7 P).frame i y).injective
  have h := congrArg Prod.snd
    ((trivialization x d n S hn D7 P i).apply_mk_symm hy v)
  exact h.trans (((positiveFrameCover x d n S hn D7 P).frame i y).apply_symm_apply v).symm

/-- The genuine bundle coordinate change is exactly the transition already
proved smooth and positive in the original physical quotient. -/
theorem actual_trivialization_transition
    (i j : (positiveFrameCover x d n S hn D7 P).Index)
    (y : OriginalSigma x d S.completion)
    (hi : y ∈ (positiveFrameCover x d n S hn D7 P).source i)
    (hj : y ∈ (positiveFrameCover x d n S hn D7 P).source j) :
    letI := totalSpaceTopology x d n S hn D7 P
    (trivialization x d n S hn D7 P i).coordChangeL ℝ
      (trivialization x d n S hn D7 P j) y = transition x d n S hn D7 P i j y := by
  letI := totalSpaceTopology x d n S hn D7 P
  apply ContinuousLinearEquiv.ext
  funext v
  rw [Bundle.Trivialization.coordChangeL_apply' _ _ ⟨hi,hj⟩]
  rfl

/-- Positivity belongs to the actual mathlib bundle overlap map. -/
theorem actual_trivialization_transition_positive
    (i j : (positiveFrameCover x d n S hn D7 P).Index)
    (y : OriginalSigma x d S.completion)
    (hi : y ∈ (positiveFrameCover x d n S hn D7 P).source i)
    (hj : y ∈ (positiveFrameCover x d n S hn D7 P).source j) :
    letI := totalSpaceTopology x d n S hn D7 P
    0 < ((trivialization x d n S hn D7 P i).coordChangeL ℝ
      (trivialization x d n S hn D7 P j) y : V2 →L[ℝ] V2).det := by
  rw [actual_trivialization_transition x d n S hn D7 P i j y hi hj]
  exact transition_positive x d n S hn D7 P i j y hi hj

#print axioms original_quotient_topology
#print axioms actual_trivialization_transition
#print axioms actual_trivialization_transition_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019NormalTrivializations
