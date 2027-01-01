import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import P019ReceiverApplications
import NE01GC02ExactReplay
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE01OrthogonalPort

import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE01

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
open Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01

open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace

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


open P019NormalBundle P019NormalReceivers
local notation "Sigma" => OriginalSigma x d S.completion
local notation "X" => ActualTwoCapAttachment x d S.completion

local instance : IsManifold I4 ∞ X := by
  let m (C : ChartedSpace V4 X) : Prop :=
    @IsManifold ℝ _ V4 _ _ V4 _ (𝓘(ℝ, V4)) ∞ X
      (Geometry.GP02.quotientTopology x d S.completion) C
  have hh : m ((actualGP02 x d n S).ordinaryCharts) :=
    (actualGP02 x d n S).ordinaryManifold
  have he := congrArg m (P019AdoptedExact.atlas_eq x d n S)
  exact Eq.mp he hh

local instance : CompactSpace X := (actualGP02 x d n S).compact
local instance : T2Space X := (actualGP02 x d n S).hausdorff

variable (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
variable (D5 : GG05Data x d n S hn g D7.charts.beta)


open GC03 GC04

/-- One fixed real four-dimensional encoding of the original ambient chart. -/
def actualNormalExpChartEncoding : Coord 4 ≃L[ℝ] V4 :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp [GC03.Coord, KnotHolonomy.Dots.SharedGeometry.E4, Module.finrank_pi])

/-- Metric coefficients for the exact ordinary X chart of the already built
GC02 auxiliary metric, not an arbitrary model metric nor the native heat tensor. -/
def actualNormalExpMetricCoeff (a : X) : MetricCoeff 4 :=
  fun p i j =>
    let e := actualNormalExpChartEncoding
    let y := (extChartAt (M := X) I4 a).symm (e p)
    let T := GC02.chartTensorRepr I4 (actualAuxiliaryMetric x d n S g).metric a y
    T (e (Pi.single i (1 : ℝ))) (e (Pi.single j (1 : ℝ)))

/-- Coordinates of the exact base point of the physical normal fibre. -/
def actualNormalExpChartBase
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma) : Coord 4 :=
  actualNormalExpChartEncoding.symm (extChartAt (M := X) I4 i.1.val y.val)

/-- Encode the literal GC02-orthogonal lift of the same physical quotient
in the selected original GP04 frame and ambient tangent chart. -/
def actualNormalExpChartVelocity
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma) :
    V2 →L[ℝ] Coord 4 :=
  let L := actualOrthogonalRepresentative x d n S hn D7 P g D5 y
  let F := (positiveFrameCover x d n S hn D7 P).frame i y
  let R := actualAmbientChange x d n S i.1 y
  (actualNormalExpChartEncoding.symm.toLinearEquiv.toLinearMap.comp
    (R.toLinearMap.comp (L.comp F.symm.toLinearMap))).toContinuousLinearMap

theorem actualNormalExponentialMatchedChartZeroJet
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i)
    (K I O : Set (Coord 4))
    (D : GC03Data (actualNormalExpMetricCoeff x d n S g i.1.val) K I O)
    (A : GC04Data D)
    (hK : actualNormalExpChartBase x d n S hn D7 P i y ∈ K) :
    let p := actualNormalExpChartBase x d n S hn D7 P i y
    let L := actualNormalExpChartVelocity x d n S hn D7 P g D5 i y
    let f := fun w : V2 => normalizedExp D p (D.time / 2)
      (actualNormalExpChartEncoding.symm (correctedPositiveChartLift x d n S hn D7 P g i (y,w)))
    f 0 = p ∧ HasFDerivAt f L 0 := by
  let p := actualNormalExpChartBase x d n S hn D7 P i y
  let L := actualNormalExpChartVelocity x d n S hn D7 P g D5 i y
  let f := fun w : V2 => normalizedExp D p (D.time / 2)
    (actualNormalExpChartEncoding.symm (correctedPositiveChartLift x d n S hn D7 P g i (y,w)))
  change f 0 = p ∧ HasFDerivAt f L 0
  have hfun : f = (fun w : V2 => normalizedExp D p (D.time / 2) (L w)) := by
    funext w
    apply congrArg (normalizedExp D p (D.time / 2))
    change actualNormalExpChartEncoding.symm (correctedPositiveChartLift x d n S hn D7 P g i (y,w)) =
      actualNormalExpChartEncoding.symm ((actualAmbientChange x d n S i.1 y)
        (actualOrthogonalRepresentative x d n S hn D7 P g D5 y
          (((positiveFrameCover x d n S hn D7 P).frame i y).symm w)))
    exact congrArg actualNormalExpChartEncoding.symm
      (actualOrthogonalRepresentative_chart_readback x d n S hn D7 P g D5 i y hy w).symm
  have hzero : L (0 : V2) = 0 := L.map_zero
  have hval : normalizedExp D p (D.time / 2) (L 0) = p :=
    (congrArg (normalizedExp D p (D.time / 2)) hzero).trans (A.zero p hK)
  have h : HasFDerivAt (normalizedExp D p (D.time / 2))
      (ContinuousLinearMap.id ℝ (Coord 4)) (L 0) :=
    hzero.symm ▸ A.velocity p hK
  have hc := h.comp (0 : V2) L.hasFDerivAt
  have hd : HasFDerivAt
      (fun w : V2 => normalizedExp D p (D.time / 2) (L w)) L (0 : V2) := by
    have hmap := ContinuousLinearMap.id_comp L
    exact hmap ▸ hc
  exact ⟨(congrFun hfun (0 : V2)).trans hval, hfun.symm ▸ hd⟩

#print axioms actualNormalExponentialMatchedChartZeroJet
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01
