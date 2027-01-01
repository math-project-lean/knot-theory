import Original779SourceExtensionV2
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
open SourceActualSeifertCap
open GG01 GG25Canonical ASDNormalConventions
open SourceCapBranchedTopology SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceActualCapContractibleCharts
set_option maxHeartbeats 500000
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

theorem outgoing779_full_extension_injective
    (p : Completion.Surface d.disk) {a : axisPlane} {r ρ : ℝ} (hρ : ρ≤r)
    {U : Set (ActualOutgoingFilledSeam x d n)} (E : punctBox (a:=a) (R:=r) ≃ₜ U)
    (Z : C(axisBox a ρ,ActualOutgoingFilledSeam x d n))
    (agree : ∀ (q : axisBox a ρ) (hq : q.2.val≠0),Z q=(E (punct778_fromFull hρ q hq)).val)
    (post : ∀ q,originalCollarAmbient x d S.completion true (Z q).val.1 =
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q))
    (axis : ∀ q,(Z q).val.2∈range (capBranchInclusion x d n) ↔ q.2.val=0)
    (source : ∀ q : axisBox a ρ,originalBoxPos q∈uniformizingSource S.completion n (S.atlas.charts p).chart) :
    Injective Z := by
  intro q w eq
  have ez : (Z q).val.2=(Z w).val.2 := congrArg (fun z : ActualOutgoingFilledSeam x d n=>z.val.2) eq
  have za : q.2.val=0 ↔ w.2.val=0 := by
    rw [←axis q,←axis w,ez]
  by_cases hq : q.2.val=0
  · have hw := za.mp hq
    have ep : uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)=
        uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos w) := by
      rw [←post q,←post w,eq]
    have ec := (S.atlas.charts p).chart.chart.injOn (source q) (source w) ep
    change normalUniformizingCoordinates n (axisBoxJoin (q.1.val,q.2.val))=
      normalUniformizingCoordinates n (axisBoxJoin (w.1.val,w.2.val)) at ec
    rw [join_cov,join_cov] at ec
    have et := congrArg (fun v=>(boxSplit v).1) ec
    simp only [boxSplit_join] at et
    apply Prod.ext
    · exact Subtype.ext et
    · exact Subtype.ext (hq.trans hw.symm)
  · have hw : w.2.val≠0 := fun e=>hq (za.mpr e)
    have ee : E (punct778_fromFull hρ q hq)=E (punct778_fromFull hρ w hw) :=
      Subtype.ext ((agree q hq).symm.trans (eq.trans (agree w hw)))
    have e := E.injective ee
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun v=>v.1.val) e)
    · exact Subtype.ext (congrArg (fun v=>v.2.val) e)
#print axioms outgoing779_full_extension_injective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
