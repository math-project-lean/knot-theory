import P026GG28RetainedGlobal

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



namespace P026GG28RetainedGlue
open P026GG28RetainedGlobal P026GG28RetainedLocalFibre GG28Construction
open Filter

/-- Literal data of a fixed retained-to-retained base arrow.  Its fields are
already base-atlas data; there is no fibre extension or frame premise. -/
structure FixedArrow (hn : 0 < n) (β : ℝ) (p q : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p) (bq : retained949Domain x d n S q) where
  base : OpenPartialHomeomorph E4 E4
  smooth : ContDiffOn ℝ ∞ base base.source
  source : base.source ⊆ (retained809NormalizedChart x d n S hn β p bp).domain
  target : base.target ⊆ (retained809NormalizedChart x d n S hn β q bq).domain
  projection : ∀ u ∈ base.source,
    (retained809NormalizedChart x d n S hn β q bq).projection (base u) =
      (retained809NormalizedChart x d n S hn β p bp).projection u

namespace FixedArrow
variable {x d n S} {hn : 0 < n} {β : ℝ} {p q : Completion.Surface d.disk}
  {bp : retained949Domain x d n S p} {bq : retained949Domain x d n S q}

abbrev sourceGauge (_A : FixedArrow x d n S hn β p q bp bq) : E4 ≃L[ℝ] E4 :=
  retained950NativeGauge (retained984Weight x d n S p bp.val)

abbrev targetGauge (_A : FixedArrow x d n S hn β p q bp bq) : E4 ≃L[ℝ] E4 :=
  retained950NativeGauge (retained984Weight x d n S q bq.val)

def regularSet (A : FixedArrow x d n S hn β p q bp bq) : Set E4 :=
  {u | normalProjection (A.sourceGauge.symm u) ≠ 0}

theorem regularSet_dense (A : FixedArrow x d n S hn β p q bp bq) :
    Dense A.regularSet :=
  Geometry.GG02.Reentry981.retained950_normal_complement_dense.preimage
    A.sourceGauge.symm.toHomeomorph.isOpenMap

def regularPair (A : FixedArrow x d n S hn β p q bp bq) (u : E4)
    (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet) :
    RegularPair x d n S p q A.sourceGauge A.targetGauge A.base u :=
  Classical.choice (regularPair_exists x d n S hn β p q bp bq A.base
    A.source A.target A.projection u hu hr)

/-- The actual ordinary fibre comparison, wherever the physical points exist. -/
def raw (A : FixedArrow x d n S hn β p q bp bq) (u : E4) :
    AdjointModel →L[ℝ] AdjointModel := by
  classical
  exact if h : u ∈ A.base.source ∧ u ∈ A.regularSet then
    (physicalComparison x d n S p q A.sourceGauge A.targetGauge A.base u
      (A.regularPair u h.1 h.2)).toContinuousLinearEquiv.toContinuousLinearMap
    else ContinuousLinearMap.id ℝ AdjointModel

theorem raw_regular (A : FixedArrow x d n S hn β p q bp bq) (u : E4)
    (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet)
    (r : RegularPair x d n S p q A.sourceGauge A.targetGauge A.base u) :
    A.raw u = (physicalComparison x d n S p q A.sourceGauge A.targetGauge A.base u r
      ).toContinuousLinearEquiv.toContinuousLinearMap := by
  classical
  rw [raw, dite_eq_left ⟨hu,hr⟩]
  rw [regularPair_unique x d n S p q A.sourceGauge A.targetGauge A.base u
    (A.regularPair u hu hr) r]

/-- Every point, including each axis point, has a smooth genuine isometry germ
extending this SAME physical fibre comparison. -/
theorem local_exists (A : FixedArrow x d n S hn β p q bp bq)
    (z : E4) (hz : z ∈ A.base.source) :
    ∃ G : LocalFibreExtension A.base.source A.regularSet A.raw z,
      ContDiffOn ℝ ∞ (fun u => (G.equiv u).symm.toContinuousLinearEquiv.toContinuousLinearMap)
        G.domain := by
  obtain ⟨U,E,oU,zU,sub,sm,inv,readback⟩ := retained_local_fibre_exists
    x d n S hn β p q bp bq A.base A.smooth A.source A.target A.projection z hz
  refine ⟨⟨U,oU,zU,sub,E,sm,?_⟩,inv⟩
  intro u hu hr
  let r := A.regularPair u (sub hu) hr
  rw [A.raw_regular u (sub hu) hr r]
  apply ContinuousLinearMap.ext
  intro a
  change E u a = physicalComparison x d n S p q A.sourceGauge A.targetGauge A.base u r a
  rw [physicalComparison_apply]
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    readback u hu r.source r.target r.source_value r.target_value r.base_eq
      (((S.atlas.charts p).fiberIsometry r.source).symm a)

theorem germs (A : FixedArrow x d n S hn β p q bp bq) (z : E4)
    (hz : z ∈ A.base.source) : Nonempty (LocalFibreExtension A.base.source A.regularSet A.raw z) :=
  ⟨(A.local_exists z hz).choose⟩

/-- The full-source retained fibre transition, forced by original physical
readback on the dense ordinary locus. -/
def transition (A : FixedArrow x d n S hn β p q bp bq) (u : E4) :
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  glueFibreExtension A.base.source A.regularSet A.raw
    (LinearIsometryEquiv.refl ℝ AdjointModel) A.germs u

theorem transition_eq_local (A : FixedArrow x d n S hn β p q bp bq)
    {z : E4} (G : LocalFibreExtension A.base.source A.regularSet A.raw z)
    (u : E4) (hu : u ∈ G.domain) : A.transition u = G.equiv u :=
  glueFibreExtension_eq_local _ _ _ _ _ (fun _ _ => A.regularSet_dense _) G u hu

theorem transition_smooth (A : FixedArrow x d n S hn β p q bp bq) :
    ContDiffOn ℝ ∞ (fun u => (A.transition u).toContinuousLinearEquiv.toContinuousLinearMap)
      A.base.source :=
  glueFibreExtension_smooth _ _ _ _ _ (fun _ _ => A.regularSet_dense _)

theorem transition_inverse_smooth (A : FixedArrow x d n S hn β p q bp bq) :
    ContDiffOn ℝ ∞ (fun u => (A.transition u).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      A.base.source := by
  intro z hz
  obtain ⟨G,inv⟩ := A.local_exists z hz
  have eqnear :
      (fun u => (A.transition u).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      =ᶠ[𝓝 z] (fun u => (G.equiv u).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
    filter_upwards [G.open_domain.mem_nhds G.mem_domain] with u hu
    rw [A.transition_eq_local G u hu]
  exact ((inv.contDiffAt (G.open_domain.mem_nhds G.mem_domain)).congr_of_eventuallyEq
    eqnear).contDiffWithinAt

theorem transition_regular (A : FixedArrow x d n S hn β p q bp bq)
    (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet)
    (r : RegularPair x d n S p q A.sourceGauge A.targetGauge A.base u) :
    A.transition u = physicalComparison x d n S p q A.sourceGauge A.targetGauge A.base u r := by
  have he := glueFibreExtension_regular A.base.source A.regularSet A.raw
    (LinearIsometryEquiv.refl ℝ AdjointModel) A.germs u hu hr
  rw [A.raw_regular u hu hr r] at he
  apply LinearIsometryEquiv.ext
  intro a
  exact congrArg (fun f : AdjointModel →L[ℝ] AdjointModel => f a) he

/-- Exact readback on arbitrary actual physical source and target lifts. -/
theorem transition_actual (A : FixedArrow x d n S hn β p q bp bq)
    (u : E4) (hu : u ∈ A.base.source)
    (zs : OffAxisSource n (S.atlas.charts p).chart)
    (zt : OffAxisSource n (S.atlas.charts q).chart)
    (hs : zs.val = A.sourceGauge.symm u) (ht : zt.val = A.targetGauge.symm (A.base u))
    (hbase : coverPoint n (S.atlas.charts q).chart zt =
      coverPoint n (S.atlas.charts p).chart zs)
    (T : Fiber S.bundle (coverPoint n (S.atlas.charts p).chart zs)) :
    A.transition u ((S.atlas.charts p).fiberIsometry zs T) =
      (S.atlas.charts q).fiberIsometry zt (hbase.symm ▸ T) := by
  have hr : u ∈ A.regularSet := by
    have h := zs.property
    simp only [GG13.actualOffAxisSource_eq, Set.mem_inter_iff, Set.mem_setOf_eq] at h
    change normalProjection (A.sourceGauge.symm u) ≠ 0
    rw [← hs]
    exact h.2
  let r : RegularPair x d n S p q A.sourceGauge A.targetGauge A.base u :=
    ⟨zs,zt,hs,ht,hbase⟩
  rw [A.transition_regular u hu hr r]
  exact physicalComparison_read x d n S p q A.sourceGauge A.targetGauge A.base u r T

end FixedArrow
#print axioms FixedArrow.transition_actual
#print axioms FixedArrow.transition_smooth
#print axioms FixedArrow.transition_inverse_smooth
end P026GG28RetainedGlue
end KnotHolonomy.ContractRevision20261117.SourceForward0306
