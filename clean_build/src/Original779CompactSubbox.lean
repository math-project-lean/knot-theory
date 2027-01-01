import Original779FullDeckV3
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

def full779_closedInclusion (a : axisPlane) {ρ s : ℝ} (h : s<ρ)
    (q : Metric.closedBall a s × Metric.closedBall (0:E2) s) : axisBox a ρ :=
  (⟨q.1.val,lt_of_le_of_lt q.1.property h⟩,
    ⟨q.2.val,lt_of_le_of_lt (by simpa only [Metric.mem_closedBall,dist_zero_right] using q.2.property) h⟩)

theorem full779_closedInclusion_continuous (a : axisPlane) {ρ s : ℝ} (h : s<ρ) :
    Continuous (full779_closedInclusion a h) :=
  ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _)

theorem full779_closedInclusion_injective (a : axisPlane) {ρ s : ℝ} (h : s<ρ) :
    Injective (full779_closedInclusion a h) := by
  intro q w eq
  exact Prod.ext (Subtype.ext (congrArg (fun v=>v.1.val) eq))
    (Subtype.ext (congrArg (fun v=>v.2.val) eq))

theorem outgoing779_compact_subbox_homeomorph
    {a : axisPlane} {ρ s : ℝ} (h : s<ρ)
    (Z : C(axisBox a ρ,ActualOutgoingFilledSeam x d n)) (inj : Injective Z) :
    ∃ H : (Metric.closedBall a s × Metric.closedBall (0:E2) s) ≃ₜ
        range (fun q=>Z (full779_closedInclusion a h q)),
      (∀ q,(H q).val=Z (full779_closedInclusion a h q)) ∧
      (∀ v,Z (full779_closedInclusion a h (H.symm v))=v.val) ∧
      (∀ q,H.symm (H q)=q) := by
  letI : T2Space (CapFilledCarrier x d n) := SourceCapFilledHausdorff.capFilled_t2Space x d n
  letI : CompactSpace (Metric.closedBall a s) := isCompact_iff_compactSpace.mp (isCompact_closedBall a s)
  letI : CompactSpace (Metric.closedBall (0:E2) s) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:E2) s)
  have ce := (Z.continuous.comp (full779_closedInclusion_continuous a h)).isClosedEmbedding
    (inj.comp (full779_closedInclusion_injective a h))
  let H := ce.isEmbedding.toHomeomorph
  refine ⟨H,fun _=>rfl,?_,H.symm_apply_apply⟩
  intro v
  exact congrArg Subtype.val (H.apply_symm_apply v)
theorem outgoing779_compact_fullcap_homeomorph
    {a : axisPlane} {ρ s : ℝ} (h : s<ρ)
    (Z : C(axisBox a ρ,ActualOutgoingFilledSeam x d n)) (inj : Injective Z) :
    ∃ H : (Metric.closedBall a s × Metric.closedBall (0:E2) s) ≃ₜ
        range (fun q=>(Z (full779_closedInclusion a h q)).val.2),
      (∀ q,(H q).val=(Z (full779_closedInclusion a h q)).val.2) ∧
      (∀ v,(Z (full779_closedInclusion a h (H.symm v))).val.2=v.val) ∧
      (∀ q,H.symm (H q)=q) := by
  letI : T2Space (CapFilledCarrier x d n) := SourceCapFilledHausdorff.capFilled_t2Space x d n
  letI : CompactSpace (Metric.closedBall a s) := isCompact_iff_compactSpace.mp (isCompact_closedBall a s)
  letI : CompactSpace (Metric.closedBall (0:E2) s) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:E2) s)
  have ct : Continuous (fun q : axisBox a ρ=>(Z q).val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp Z.continuous)
  have it : Injective (fun q : axisBox a ρ=>(Z q).val.2) :=
    (outgoing779_original_cap_component_injective x d n).comp inj
  have ce := (ct.comp (full779_closedInclusion_continuous a h)).isClosedEmbedding
    (it.comp (full779_closedInclusion_injective a h))
  let H := ce.isEmbedding.toHomeomorph
  refine ⟨H,fun _=>rfl,?_,H.symm_apply_apply⟩
  intro v
  exact congrArg Subtype.val (H.apply_symm_apply v)
#print axioms outgoing779_compact_subbox_homeomorph
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
