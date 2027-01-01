import Outgoing1096CornerContinuous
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

/-- Raw restriction on the original corner over the literal selected regular
image. The caller obtains the source/target and exact preimage fields from
the selected chart; no fixed-deck or saturation hypothesis is needed. -/
theorem outgoing1103_regular_raw_source_restriction (hn : 0 < n) (k : Circle)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (sigma : Measure (CapFilledCarrier x d n)) (nu : Measure ClosedBall4)
    (W : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (V : TopologicalSpace.Opens ClosedBall4)
    (phys : ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V)
    (q : actual962FullPiece x d n) (A : Set E4)
    (U : Set (CapFilledCarrier x d n))
    (hA : IsOpen A) (hU : IsOpen U)
    (hAs : A ⊆ (actual962Chart x d n hn q).source)
    (hUt : U ⊆ (actual962Chart x d n hn q).target)
    (hpre : (actual962Chart x d n hn q).source ∩
      (actual962Chart x d n hn q) ⁻¹' U = A) :
    let := capFilledChartedSpace x d n hn
    let := capFilledIsManifold x d n hn
    sigma.restrict U = Measure.map (actual962Chart x d n hn q)
      ((volume.restrict A).withDensity
        (gg09_1048GramDensity (GG08Reentry1030.outgoing1030Tensor x d n hn g q))) := by
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  let j := actual962Chart x d n hn q
  let C := cornerChartTarget (𝓡∂4) q.val
  let p := cornerChartPoint (𝓡∂4) q.val
  let rho := cornerChartDensity (𝓡∂4) (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g q.val
  let den := gg09_1048GramDensity (outgoing1030Tensor x d n hn g q)
  have cm : MeasurableSet C := cornerChartTarget_measurable (𝓡∂4) q.val
  have um : MeasurableSet U := hU.measurableSet
  have am : MeasurableSet A := hA.measurableSet
  have sub : U ⊆ (chartAt (EuclideanHalfSpace 4) q.val).source :=
    hUt.trans (outgoing1094_target_parent_source x d n hn q)
  have loc : sigma.restrict U =
      (cornerChartMeasure (𝓡∂4) volume (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g q.val).restrict U := by
    apply Measure.ext
    intro B hB
    have eq := congrArg (fun mu : Measure (CapFilledCarrier x d n) => mu (B ∩ U))
      (phys.2.2.2.2.2.2.1 q.val)
    rw [Measure.restrict_apply (hB.inter um), inter_eq_left.mpr (fun _ hz => sub hz.2)] at eq
    rw [Measure.restrict_apply hB, Measure.restrict_apply hB]
    exact eq
  have active : C ∩ p ⁻¹' U = j.source ∩ j ⁻¹' U := by
    ext y
    constructor
    · intro hy
      have ht : p y ∈ j.target := hUt hy.2
      let u := j.symm (p y)
      have hs : u ∈ j.source := j.map_target ht
      have eq : p u = p y :=
        (outgoing1094_raw_corner_point x d n hn q u hs).symm.trans (j.right_inv ht)
      have ey : u = y := outgoing1096_corner_inj x d n hn q
        (outgoing1094_source_corner_target x d n hn q u hs) hy.1 eq
      have hys : y ∈ j.source := ey ▸ hs
      refine ⟨hys, ?_⟩
      change j y ∈ U
      rw [outgoing1094_raw_corner_point x d n hn q y hys]
      exact hy.2
    · intro hy
      refine ⟨outgoing1094_source_corner_target x d n hn q y hy.1, ?_⟩
      change cornerChartPoint (𝓡∂4) q.val y ∈ U
      rw [← outgoing1094_raw_corner_point x d n hn q y hy.1]
      exact hy.2
  have sets : p ⁻¹' U ∩ C = A := by
    rw [Set.inter_comm]
    exact active.trans hpre
  have pc : AEMeasurable p (volume.restrict C) :=
    (outgoing1096_corner_continuous x d n hn q).aemeasurable cm
  have pw : AEMeasurable p ((volume.restrict C).withDensity rho) :=
    pc.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [loc]
  change (Measure.map p ((volume.restrict C).withDensity rho)).restrict U =
    Measure.map j ((volume.restrict A).withDensity den)
  rw [ae1096_restrict_map pw um, restrict_withDensity', Measure.restrict_restrict' cm, sets]
  have de : (volume.restrict A).withDensity rho = (volume.restrict A).withDensity den := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem am] with y hy
    exact outgoing1095_raw_gram_density x d n hn g q y (hAs hy)
  rw [de]
  apply Measure.map_congr
  apply (withDensity_absolutelyContinuous (volume.restrict A) den).ae_le
  filter_upwards [ae_restrict_mem am] with y hy
  exact (outgoing1094_raw_corner_point x d n hn q y (hAs hy)).symm

#print axioms outgoing1103_regular_raw_source_restriction
end KnotHolonomy.ContractRevision20261117.SourceForward0306
