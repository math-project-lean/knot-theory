import P026GG28RetainedLocalFibre
import P026FibreExtension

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


namespace P026GG28RetainedGlobal
open P026GG28RetainedFibre P026GG28RetainedExtension P026GG28RetainedLocalFibre
open GG28Construction Geometry.GG06.Reentry981 Geometry.GG02.Reentry982

/-- Equality transport in the same actual physical fibre, as a genuine isometry. -/
def equalityIsometry {B : Type*} (F : B → Type*)
    [∀ b, NormedAddCommGroup (F b)] [∀ b, InnerProductSpace ℝ (F b)]
    {a b : B} (h : a = b) : F a ≃ₗᵢ[ℝ] F b := by
  cases h
  exact LinearIsometryEquiv.refl ℝ _

theorem equalityIsometry_apply {B : Type*} (F : B → Type*)
    [∀ b, NormedAddCommGroup (F b)] [∀ b, InnerProductSpace ℝ (F b)]
    {a b : B} (h : a = b) (v : F a) : equalityIsometry F h v = h ▸ v := by
  cases h
  rfl

/-- The literal ordinary physical points under one actual retained arrow. -/
structure RegularPair (p q : Completion.Surface d.disk)
    (ga gb : E4 ≃L[ℝ] E4) (P : E4 → E4) (u : E4) where
  source : OffAxisSource n (S.atlas.charts p).chart
  target : OffAxisSource n (S.atlas.charts q).chart
  source_value : source.val = ga.symm u
  target_value : target.val = gb.symm (P u)
  base_eq : coverPoint n (S.atlas.charts q).chart target =
    coverPoint n (S.atlas.charts p).chart source

theorem regularPair_unique (p q : Completion.Surface d.disk)
    (ga gb : E4 ≃L[ℝ] E4) (P : E4 → E4) (u : E4)
    (a b : RegularPair x d n S p q ga gb P u) : a = b := by
  cases a with
  | mk zs zt hs ht hb =>
    cases b with
    | mk ws wt ks kt kb =>
      have es : zs = ws := Subtype.ext (hs.trans ks.symm)
      have et : zt = wt := Subtype.ext (ht.trans kt.symm)
      subst ws
      subst wt
      rfl

def physicalComparison (p q : Completion.Surface d.disk)
    (ga gb : E4 ≃L[ℝ] E4) (P : E4 → E4) (u : E4)
    (r : RegularPair x d n S p q ga gb P u) : AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  (((S.atlas.charts p).fiberIsometry r.source).symm.trans
    (equalityIsometry (Fiber S.bundle) r.base_eq.symm)).trans
      ((S.atlas.charts q).fiberIsometry r.target)

theorem physicalComparison_apply (p q : Completion.Surface d.disk)
    (ga gb : E4 ≃L[ℝ] E4) (P : E4 → E4) (u : E4)
    (r : RegularPair x d n S p q ga gb P u) (a : AdjointModel) :
    physicalComparison x d n S p q ga gb P u r a =
      (S.atlas.charts q).fiberIsometry r.target
        (r.base_eq.symm ▸ ((S.atlas.charts p).fiberIsometry r.source).symm a) := by
  simp only [physicalComparison, LinearIsometryEquiv.trans_apply, equalityIsometry_apply]

theorem physicalComparison_read (p q : Completion.Surface d.disk)
    (ga gb : E4 ≃L[ℝ] E4) (P : E4 → E4) (u : E4)
    (r : RegularPair x d n S p q ga gb P u)
    (a : Fiber S.bundle (coverPoint n (S.atlas.charts p).chart r.source)) :
    physicalComparison x d n S p q ga gb P u r
      ((S.atlas.charts p).fiberIsometry r.source a) =
      (S.atlas.charts q).fiberIsometry r.target (r.base_eq.symm ▸ a) := by
  rw [physicalComparison_apply, LinearIsometryEquiv.symm_apply_apply]

/-- A real regular pair exists at every regular source point of the unchanged
normalized arrow, by the original overlap lift, not by a new frame premise. -/
theorem regularPair_exists
    (hn : 0 < n) (β : ℝ) (p q : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p) (bq : retained949Domain x d n S q)
    (P : OpenPartialHomeomorph E4 E4)
    (source : P.source ⊆ (retained809NormalizedChart x d n S hn β p bp).domain)
    (target : P.target ⊆ (retained809NormalizedChart x d n S hn β q bq).domain)
    (projection : ∀ u ∈ P.source,
      (retained809NormalizedChart x d n S hn β q bq).projection (P u) =
      (retained809NormalizedChart x d n S hn β p bp).projection u)
    (u : E4) (hu : u ∈ P.source)
    (hr : normalProjection
      ((retained950NativeGauge (retained984Weight x d n S p bp.val)).symm u) ≠ 0) :
    Nonempty (RegularPair x d n S p q
      (retained950NativeGauge (retained984Weight x d n S p bp.val))
      (retained950NativeGauge (retained984Weight x d n S q bq.val)) P u) := by
  let ga := retained950NativeGauge (retained984Weight x d n S p bp.val)
  let gb := retained950NativeGauge (retained984Weight x d n S q bq.val)
  obtain ⟨hs, hps, _, _⟩ := retained996_readback x d n S hn β p bp u (source hu)
  obtain ⟨ht, hpt, _, _⟩ := retained996_readback x d n S hn β q bq (P u)
    (target (P.map_source hu))
  have same : retained949Map x d n S p ⟨ga.symm u, hs⟩ =
      retained949Map x d n S q ⟨gb.symm (P u), ht⟩ :=
    hps.symm.trans ((projection u hu).symm.trans hpt)
  obtain ⟨F, hF, value, _, _⟩ := retained982_actual_sameX_overlap x d n S p q
    ⟨ga.symm u, hs⟩ ⟨gb.symm (P u), ht⟩ same
  change ga.symm u ∈ F.change.source at hF
  change F.change (ga.symm u) = gb.symm (P u) at value
  have hsreg : ga.symm u ∈ OffAxisSource n (S.atlas.charts p).chart := by
    rw [GG13.actualOffAxisSource_eq]
    exact ⟨hs.1, hr⟩
  let zs : OffAxisSource n (S.atlas.charts p).chart := ⟨ga.symm u, hsreg⟩
  have htreg : gb.symm (P u) ∈ OffAxisSource n (S.atlas.charts q).chart := by
    rw [← value]
    exact transition_off_axis x d n S p q F zs hF
  let zt : OffAxisSource n (S.atlas.charts q).chart := ⟨gb.symm (P u), htreg⟩
  have hb : coverPoint n (S.atlas.charts q).chart zt =
      coverPoint n (S.atlas.charts p).chart zs := by
    apply Subtype.ext
    change uniformizingMap S.completion n (S.atlas.charts q).chart (gb.symm (P u)) =
      uniformizingMap S.completion n (S.atlas.charts p).chart (ga.symm u)
    rw [← value]
    exact F.base_agreement (ga.symm u) hF
  exact ⟨⟨zs, zt, rfl, rfl, hb⟩⟩

end P026GG28RetainedGlobal
end KnotHolonomy.ContractRevision20261117.SourceForward0306
