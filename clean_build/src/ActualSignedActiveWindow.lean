import Active795SmallSignedWindowPass3
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open ASDGeometry ASDAdjoint
open GG01 GG25Canonical ASDNormalConventions
open SourceCapBranchedTopology SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapFilledChartEmbedding
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceActualCapContractibleCharts
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

theorem original795_shrink_continuous {a:axisPlane} {r δ:ℝ} (h:δ≤r):
    Continuous (signed770_shrink (a:=a) h) := by
  exact ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
theorem original795_shrink_injective {a:axisPlane} {r δ:ℝ} (h:δ≤r):Injective (signed770_shrink (a:=a) h):=by
  intro u v e
  apply Prod.ext
  · exact Subtype.ext (congrArg (fun q:punctBox (a:=a) (R:=r)=>q.1.val) e)
  · exact Subtype.ext (congrArg (fun q:punctBox (a:=a) (R:=r)=>q.2.val) e)

def ActiveOriginalSignedSubbox (a:axisPlane) (r:ℝ) (K:punctBox (a:=a) (R:=r)→UnitS3 × capAttachmentTimeOpen x d) (β:ℝ):Prop:=
  ∃ δ:ℝ,0<δ ∧ ∃ hδ:δ≤r,∃ J:C(punctBox (a:=a) (R:=δ),{q|(K q).2.val<β}),
    Injective J ∧ ∀u,(J u).val=signed770_shrink hδ u ∧ origPunctPos (J u).val=origPunctPos u

theorem active795_original_smaller_signed_box
    (p : Completion.Surface d.disk) (a:axisPlane) (side:Bool)
    (ha:a.val∈(S.atlas.charts p).chart.chart.source)
    (k0:UnitS3 × capAttachmentTimeOpen x d)
    (at0:(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion side k0)
    (r:ℝ) (hr:0<r)
    (K:punctBox (a:=a) (R:=r)→UnitS3 × capAttachmentTimeOpen x d)
    (post:∀ q,originalCollarAmbient x d S.completion side (K q)=uniformizingMap S.completion n (S.atlas.charts p).chart (origPunctPos q))
    (β:ℝ) (inβ:k0.2.val<β):ActiveOriginalSignedSubbox x d a r K β:=by
  let Q:Set (UnitS3 × capAttachmentTimeOpen x d):={k|k.2.val<β}
  have oq:IsOpen Q:=isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  obtain ⟨δ,hpos,hδ,small⟩:=original795_both_sides_smaller_signed_box x d n S p a side ha k0 at0 r hr K post Q oq inβ
  let J:C(punctBox (a:=a) (R:=δ),{q|(K q).2.val<β}):=⟨fun u=>⟨signed770_shrink hδ u,small u⟩,(original795_shrink_continuous hδ).subtype_mk _⟩
  have inj:Injective J:=fun u v e=>original795_shrink_injective hδ (congrArg Subtype.val e)
  exact ⟨δ,hpos,hδ,J,inj,fun _=>⟨rfl,rfl⟩⟩
#print axioms active795_original_smaller_signed_box
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
