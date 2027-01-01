import P026GG28ArrowLocality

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
namespace P026GG28RetainedFibre
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.OriginalFrame809
open GG06.Reentry981

/-- Original overlap fibre isometry followed by the same actual target deck
isotropy; the coordinate gauge acts only on the base argument. -/
def representative (p q : Completion.Surface d.disk)
    (F : OrbifoldTransition S.bundle (S.atlas.charts p) (S.atlas.charts q))
    (k : ZMod n) (ga : E4 ≃L[ℝ] E4) (u : E4) : AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  (F.linear (ga.symm u)).trans ((S.atlas.charts q).isotropy (k.val : ℤ))

theorem representative_smooth (p q : Completion.Surface d.disk)
    (F : OrbifoldTransition S.bundle (S.atlas.charts p) (S.atlas.charts q))
    (k : ZMod n) (ga : E4 ≃L[ℝ] E4) (U : Set E4)
    (source : ∀ u ∈ U, ga.symm u ∈ F.change.source) :
    ContDiffOn ℝ ∞ (fun u => (representative x d n S p q F k ga u).toContinuousLinearEquiv.toContinuousLinearMap) U ∧
    ContDiffOn ℝ ∞ (fun u => (representative x d n S p q F k ga u).symm.toContinuousLinearEquiv.toContinuousLinearMap) U := by
  constructor
  · change ContDiffOn ℝ ∞ (fun u =>
      ((S.atlas.charts q).isotropy (k.val : ℤ)).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (F.linear (ga.symm u)).toContinuousLinearEquiv.toContinuousLinearMap) U
    exact contDiffOn_const.clm_comp
      (F.linear_smooth.comp ga.symm.contDiff.contDiffOn source)
  · change ContDiffOn ℝ ∞ (fun u =>
      (F.linear (ga.symm u)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((S.atlas.charts q).isotropy (k.val : ℤ)).symm.toContinuousLinearEquiv.toContinuousLinearMap) U
    exact (F.linear_inverse_smooth.comp ga.symm.contDiff.contDiffOn source).clm_comp contDiffOn_const

theorem transition_off_axis (p q : Completion.Surface d.disk)
    (F : OrbifoldTransition S.bundle (S.atlas.charts p) (S.atlas.charts q))
    (zs : OffAxisSource n (S.atlas.charts p).chart) (hz : zs.val ∈ F.change.source) :
    F.change zs.val ∈ OffAxisSource n (S.atlas.charts q).chart := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.completion.ambientT2
  have src : zs.val ∈ uniformizingSource S.completion n (S.atlas.charts p).chart ∧
      normalProjection zs.val ≠ 0 := by
    simpa only [GG13.actualOffAxisSource_eq, Set.mem_inter_iff, Set.mem_setOf_eq] using zs.property
  rw [GG13.actualOffAxisSource_eq]
  refine ⟨F.target_subset (F.change.map_source hz), ?_⟩
  intro hzero
  have surf := (actualUniformizingMap_surface_iff S.completion n (S.atlas.charts q).chart
    (F.change zs.val) (F.target_subset (F.change.map_source hz))).mpr hzero
  rw [F.base_agreement zs.val hz] at surf
  exact src.2 ((actualUniformizingMap_surface_iff S.completion n (S.atlas.charts p).chart
    zs.val src.1).mp surf)

private theorem fibre_transport_comp {X : Type*} (V : X → Type*)
    {a b c : X} (hba : b = a) (hcb : c = b) (hca : c = a) (v : V a) :
    (hcb.symm ▸ (hba.symm ▸ v)) = (hca.symm ▸ v) := by
  subst b
  subst c
  rfl

/-- Literal actual fibre readback on the regular locus of the same original
map. Both transports use the provided actual base equality. -/
theorem representative_actual (p q : Completion.Surface d.disk)
    (F : OrbifoldTransition S.bundle (S.atlas.charts p) (S.atlas.charts q))
    (k : ZMod n) (ga gb : E4 ≃L[ℝ] E4) (P : E4 → E4)
    (U : Set E4) (source : ∀ u ∈ U, ga.symm u ∈ F.change.source)
    (readback : ∀ u ∈ U, gb.symm (P u) =
      deckCoordinates n (k.val : ℤ) (F.change (ga.symm u)))
    (u : E4) (hu : u ∈ U)
    (zs : OffAxisSource n (S.atlas.charts p).chart)
    (zt : OffAxisSource n (S.atlas.charts q).chart)
    (sourceCoordinate : zs.val = ga.symm u)
    (targetCoordinate : zt.val = gb.symm (P u))
    (hbase : coverPoint n (S.atlas.charts q).chart zt =
      coverPoint n (S.atlas.charts p).chart zs)
    (T : Fiber S.bundle (coverPoint n (S.atlas.charts p).chart zs)) :
    representative x d n S p q F k ga u ((S.atlas.charts p).fiberIsometry zs T) =
      (S.atlas.charts q).fiberIsometry zt (hbase.symm ▸ T) := by
  have hF : zs.val ∈ F.change.source := sourceCoordinate.symm ▸ source u hu
  let zw : OffAxisSource n (S.atlas.charts q).chart :=
    ⟨F.change zs.val, transition_off_axis x d n S p q F zs hF⟩
  have hFbase : coverPoint n (S.atlas.charts q).chart zw =
      coverPoint n (S.atlas.charts p).chart zs :=
    Subtype.ext (F.base_agreement zs.val hF)
  have hdeck : zt.val = deckCoordinates n (k.val : ℤ) zw.val := by
    rw [targetCoordinate, readback u hu]
    change deckCoordinates n (k.val : ℤ) (F.change (ga.symm u)) = _
    rw [← sourceCoordinate]
  have hdeckbase : coverPoint n (S.atlas.charts q).chart zt =
      coverPoint n (S.atlas.charts q).chart zw := hbase.trans hFbase.symm
  have h₁ := F.actual_transition zs zw hF rfl hFbase T
  have h₂ := (S.atlas.charts q).deck_fibers (k.val : ℤ) zw zt hdeck hdeckbase (hFbase.symm ▸ T)
  change (S.atlas.charts q).isotropy (k.val : ℤ)
    (F.linear (ga.symm u) ((S.atlas.charts p).fiberIsometry zs T)) = _
  rw [← sourceCoordinate, h₁]
  exact h₂.symm.trans (congrArg ((S.atlas.charts q).fiberIsometry zt)
    (fibre_transport_comp (Fiber S.bundle) hFbase hdeckbase hbase T))

#print axioms representative_actual
#print axioms representative_smooth
end P026GG28RetainedFibre
end KnotHolonomy.ContractRevision20261117.SourceForward0306
