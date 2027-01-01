import P026GG28RetainedFibre
import P026GG28RetainedExtension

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

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809

open SourceCornerChartMeasure

open GG08Reentry1031

open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry987
open Geometry.GG02.OriginalBeta809 GG08Reentry1029

open Geometry.GG02.Reentry996 Geometry.GG13 Geometry.GG17
open KnotHolonomy.ContractRevision20261109 SourceFiniteFourier SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)





set_option maxRecDepth 4096

namespace P026GG28RetainedLocalFibre
open P026GG28RetainedFibre P026GG28RetainedExtension
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.OriginalFrame809

/-- Construct the full-axis smooth local fibre comparison for EVERY retained
normalized arrow from its actual original atlas overlap and actual target deck.
The readback is the literal original physical fibre, with its given equality
transport; no extension, frame, isotropy or regularity supplier is assumed. -/
theorem retained_local_fibre_exists
    (hn : 0 < n) (β : ℝ) (p q : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p) (bq : retained949Domain x d n S q)
    (P : OpenPartialHomeomorph E4 E4)
    (smooth : ContDiffOn ℝ ∞ P P.source)
    (source : P.source ⊆ (retained809NormalizedChart x d n S hn β p bp).domain)
    (target : P.target ⊆ (retained809NormalizedChart x d n S hn β q bq).domain)
    (projection : ∀ u ∈ P.source,
      (retained809NormalizedChart x d n S hn β q bq).projection (P u) =
      (retained809NormalizedChart x d n S hn β p bp).projection u)
    (z : E4) (hz : z ∈ P.source) :
    let ga := retained950NativeGauge (retained984Weight x d n S p bp.val)
    let gb := retained950NativeGauge (retained984Weight x d n S q bq.val)
    ∃ (U : Set E4) (E : E4 → AdjointModel ≃ₗᵢ[ℝ] AdjointModel),
      IsOpen U ∧ z ∈ U ∧ U ⊆ P.source ∧
      ContDiffOn ℝ ∞ (fun u => (E u).toContinuousLinearEquiv.toContinuousLinearMap) U ∧
      ContDiffOn ℝ ∞ (fun u => (E u).symm.toContinuousLinearEquiv.toContinuousLinearMap) U ∧
      (∀ u ∈ U,
        ∀ (zs : OffAxisSource n (S.atlas.charts p).chart)
          (zt : OffAxisSource n (S.atlas.charts q).chart),
          zs.val = ga.symm u → zt.val = gb.symm (P u) →
          ∀ (hbase : coverPoint n (S.atlas.charts q).chart zt =
            coverPoint n (S.atlas.charts p).chart zs)
            (T : Fiber S.bundle (coverPoint n (S.atlas.charts p).chart zs)),
            E u ((S.atlas.charts p).fiberIsometry zs T) =
              (S.atlas.charts q).fiberIsometry zt (hbase.symm ▸ T)) := by
  intro ga gb
  obtain ⟨F, k, U, oU, zU, sub, sourceF, readback⟩ :=
    retained_local_original_reference x d n S hn β p q bp bq P smooth source target projection z hz
  let E := representative x d n S p q F k ga
  have sm := representative_smooth x d n S p q F k ga U sourceF
  refine ⟨U, E, oU, zU, sub, sm.1, sm.2, ?_⟩
  intro u hu zs zt hzs hzt hbase T
  exact representative_actual x d n S p q F k ga gb P U sourceF readback
    u hu zs zt hzs hzt hbase T

#print axioms retained_local_fibre_exists
end P026GG28RetainedLocalFibre
end KnotHolonomy.ContractRevision20261117.SourceForward0306
