import Original792LocalCylinderV3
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
open GG13 GG17 GG13CoverNative
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
open SourceActualSeifertCap
open GG01 GG25Canonical ASDNormalConventions
open SourceCapBranchedTopology SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceActualCapContractibleCharts
set_option maxHeartbeats 500000
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

theorem box792_local_inclusion_iterate {a b : axisPlane} {ρ ε : ℝ}
    (J : axisBox b ε→axisBox a ρ)
    (coord : ∀ w,(J w).1.val=w.1.val ∧ (J w).2.val=w.2.val) (n : ℕ) (w : axisBox b ε) (j : ℕ) :
    J ((full779_positive n)^[j] w)=(full779_positive n)^[j] (J w) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',box792_local_inclusion_positive J coord,ih]

theorem outgoing792_cylinder_open (hn : 0<n) (p : Completion.Surface d.disk)
    {a b : axisPlane} {ρ ε : ℝ} (Z : C(axisBox a ρ,ActualOutgoingFilledSeam x d n))
    (post : ∀ q,originalCollarAmbient x d S.completion true (Z q).val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q))
    (source : ∀ q : axisBox a ρ,originalBoxPos q∈uniformizingSource S.completion n (S.atlas.charts p).chart)
    (iter : ∀ (q : axisBox a ρ) (j : ℕ),(Z ((full779_positive n)^[j] q)).val.2=
      (capFilledPositiveDeck x d n)^[j] (Z q).val.2)
    (J : C(axisBox b ε,axisBox a ρ))
    (coord : ∀ w,(J w).1.val=w.1.val ∧ (J w).2.val=w.2.val) :
    IsOpen (range (Z.comp J)) ∧ IsOpen (range (fun w=>(Z (J w)).val.2)) := by
  have eq (w : axisBox b ε) : originalBoxPos (J w)=originalBoxPos w :=
    congrArg axisBoxJoin (Prod.ext (coord w).1 (coord w).2)
  have pp (w : axisBox b ε) : originalCollarAmbient x d S.completion true ((Z.comp J) w).val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos w) :=
    (post (J w)).trans (congrArg (uniformizingMap S.completion n (S.atlas.charts p).chart) (eq w))
  have ss (w : axisBox b ε) : originalBoxPos w∈uniformizingSource S.completion n (S.atlas.charts p).chart :=
    eq w ▸ source (J w)
  have ii (w : axisBox b ε) (j : ℕ) : ((Z.comp J) ((full779_positive n)^[j] w)).val.2=
      (capFilledPositiveDeck x d n)^[j] ((Z.comp J) w).val.2 := by
    change (Z (J ((full779_positive n)^[j] w))).val.2=_
    rw [box792_local_inclusion_iterate J coord]
    exact iter (J w) j
  exact ⟨outgoing786_full_seam_open_range x d n S hn p (Z.comp J) pp ss ii,
    outgoing786_fullcap_open_range x d n S hn p (Z.comp J) pp ss ii⟩
#print axioms outgoing792_cylinder_open
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
