import Outgoing1103SelectedRegularChartV4
import Outgoing1103RegularRawRestrictionV2
import Outgoing1103RegularGaugeTransport
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G


open Geometry.GG02 SourceActualCapEvenlyCovered
open scoped ENNReal
open SourceActualIncomingBallNative001
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩


open GG09Selected1061
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

open Geometry.GG02.Outgoing809

open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983


open Geometry.GG02.Repair809 SourceCornerChartMeasure

open GG08Reentry1030

open GG08Reentry1031

/-- The normalized coordinate measure of the literal selected outgoing
regular chart pushes to the original sigma restricted to that chart's U.
No outgoing attachment patch or comparison with the ambient mu. -/
theorem outgoing1103_selected_regular_normalized_sigma (hn : 0 < n) (k : Circle)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (sigma : Measure (CapFilledCarrier x d n)) (nu : Measure ClosedBall4)
    (W : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (V : TopologicalSpace.Opens ClosedBall4)
    (phys : ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V)
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D)
    (i : Fin D.charts.finite.size)
    (e : SourceActualCapCyclicCover.CapCyclicComplementCover x d n)
    (hm : capCoverInclusion x d n e ∈ actual962FullPiece x d n)
    (hi : D.charts.finite.index i = Sum.inl ⟨capCoverInclusion x d n e, hm⟩) :
    let q : actual962FullPiece x d n := ⟨capCoverInclusion x d n e, hm⟩
    let E := (D.charts.chart i).domain
    let a := actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center
    let r := (_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry983.retained950NativeGauge a).symm
    let J := actual962Chart x d n hn q
    let A := r '' E
    let U := J '' A
    let lam : Measure E4 := (volume.restrict E).withDensity
      (gg09_1048GramDensity (M.metric.tensor i))
    sigma.restrict U = Measure.map (J ∘ r) lam := by
  intro q E a r J A U lam
  have chart := gg11_1103_selected_regular_chart x d n S hn g D M
  rcases chart i e hm hi with
    ⟨_, _, _, htensor, hE, hA, hU, _, hAs, hUt, _, hpre, _⟩
  let raw : Measure E4 := (volume.restrict A).withDensity
    (gg09_1048GramDensity (outgoing1030Tensor x d n hn g q))
  have push : Measure.map r lam = raw := by
    change Measure.map r ((volume.restrict E).withDensity
      (gg09_1048GramDensity (M.metric.tensor i))) = raw
    rw [htensor]
    exact outgoing1103_regular_gauge_transport x d n S hn g q E hE
  have pull : sigma.restrict U = Measure.map J raw :=
    outgoing1103_regular_raw_source_restriction x d n S hn k g sigma nu W V phys
      q A U hA hU hAs hUt hpre
  have hr : AEMeasurable (r : E4 → E4) lam := r.continuous.measurable.aemeasurable
  have hJ : AEMeasurable (J : E4 → CapFilledCarrier x d n) (Measure.map r lam) := by
    rw [push]
    exact ((J.continuousOn.mono hAs).aemeasurable hA.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  calc
    sigma.restrict U = Measure.map J raw := pull
    _ = Measure.map J (Measure.map r lam) := congrArg (Measure.map J) push.symm
    _ = Measure.map (J ∘ r) lam := ae1098_map_comp hr hJ

#print axioms outgoing1103_selected_regular_normalized_sigma
end KnotHolonomy.ContractRevision20261117.SourceForward0306
