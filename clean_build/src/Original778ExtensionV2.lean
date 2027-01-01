import Original770SignedContainmentV5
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
set_option maxHeartbeats 2500000
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

def full778_shrink {a : axisPlane} {R ρ : ℝ} (h : ρ≤R) (q : axisBox a ρ) : axisBox a R :=
  (⟨q.1.val,lt_of_lt_of_le q.1.property h⟩,⟨q.2.val,lt_of_lt_of_le q.2.property h⟩)

theorem full778_shrink_continuous {a : axisPlane} {R ρ : ℝ} (h : ρ≤R) :
    Continuous (full778_shrink (a:=a) h) := by
  exact ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _)

def punct778_fromFull {a : axisPlane} {r ρ : ℝ} (h : ρ≤r)
    (q : axisBox a ρ) (hq : q.2.val≠0) : punctBox (a:=a) (R:=r) :=
  (⟨q.1.val,lt_of_lt_of_le q.1.property h⟩,⟨q.2.val,hq,lt_of_lt_of_le q.2.property h⟩)

def outgoing778_extension {a : axisPlane} {r ρ : ℝ} (h : ρ≤r)
    {U : Set (ActualOutgoingFilledSeam x d n)} (E : punctBox (a:=a) (R:=r) ≃ₜ U)
    (F : axisBox a ρ→CapFilledCarrier x d n) (q : axisBox a ρ) : CapFilledCarrier x d n :=
  if hz : q.2.val=0 then F q else (E (punct778_fromFull h q hz)).val.val.2

theorem outgoing778_extension_continuous (hn : 0<n)
    {a : axisPlane} {r ρ : ℝ} (h : ρ≤r)
    {U : Set (ActualOutgoingFilledSeam x d n)} (E : punctBox (a:=a) (R:=r) ≃ₜ U)
    (F : axisBox a ρ→CapFilledCarrier x d n) (cF : Continuous F)
    (axis : ∀ q : axisBox a ρ,q.2.val=0 → F q∈range (capBranchInclusion x d n))
    (proj : ∀ (q : axisBox a ρ) (hq : q.2.val≠0),
      capBranchedProjection x d n (E (punct778_fromFull h q hq)).val.val.2=
        capBranchedProjection x d n (F q)) :
    Continuous (outgoing778_extension x d n h E F) := by
  let A : Set (axisBox a ρ) := {q | q.2.val≠0}
  have hA : IsOpen A := isOpen_ne.preimage (continuous_subtype_val.comp continuous_snd)
  have cr : Continuous (fun q : A=>punct778_fromFull h q.val q.property) := by
    exact ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
  have cp : Continuous (fun q : A=>(E (punct778_fromFull h q.val q.property)).val.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp (E.continuous.comp cr)))
  have co : ContinuousOn (outgoing778_extension x d n h E F) A := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    convert cp using 1
    funext q
    exact dite_eq_right q.property
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases hq : q.2.val=0
  · obtain ⟨b,hb⟩ := axis q hq
    have e : outgoing778_extension x d n h E F q=capBranchInclusion x d n b := by
      rw [outgoing778_extension,dite_eq_left hq,hb]
    rw [ContinuousAt,e]
    apply original770_tendsto_branch_of_projection x d n hn b
    have ep : (fun w=>capBranchedProjection x d n (outgoing778_extension x d n h E F w))=
        (fun w=>capBranchedProjection x d n (F w)) := by
      funext w
      by_cases hw : w.2.val=0
      · rw [outgoing778_extension,dite_eq_left hw]
      · rw [outgoing778_extension,dite_eq_right hw,proj w hw]
    rw [ep,hb]
    exact ((capBranchedProjection_continuous x d n).comp cF).continuousAt
  · exact co.continuousAt (hA.mem_nhds hq)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
