import Original779FullInjectivityV2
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

def full779_positive (n : ℕ) {a : axisPlane} {ρ : ℝ} (q : axisBox a ρ) : axisBox a ρ :=
  if hq : q.2.val=0 then q else
    ((origPositive n (punct778_fromFull le_rfl q hq)).1,
      capDiskIncl (origPositive n (punct778_fromFull le_rfl q hq)).2)

theorem outgoing779_full_extension_deck
    {a : axisPlane} {r ρ : ℝ} (hρ : ρ≤r)
    {U : Set (ActualOutgoingFilledSeam x d n)} (E : punctBox (a:=a) (R:=r) ≃ₜ U)
    (Z : C(axisBox a ρ,ActualOutgoingFilledSeam x d n))
    (agree : ∀ (q : axisBox a ρ) (hq : q.2.val≠0),Z q=(E (punct778_fromFull hρ q hq)).val)
    (axis : ∀ q,(Z q).val.2∈range (capBranchInclusion x d n) ↔ q.2.val=0)
    (deck : ∀ q,(E (origPositive n q)).val.val.2=capFilledPositiveDeck x d n (E q).val.val.2)
    (q : axisBox a ρ) :
    (Z (full779_positive n q)).val.2=capFilledPositiveDeck x d n (Z q).val.2 := by
  by_cases hq : q.2.val=0
  · obtain ⟨b,hb⟩ := (axis q).mpr hq
    rw [full779_positive,dite_eq_left hq,←hb,capFilledPositiveDeck_axis]
  · have hr : (full779_positive n q).2.val≠0 := by
      rw [full779_positive,dite_eq_right hq]
      exact (origPositive n (punct778_fromFull le_rfl q hq)).2.property.1
    have er : punct778_fromFull hρ (full779_positive n q) hr=origPositive n (punct778_fromFull hρ q hq) := by
      simp only [full779_positive,dite_eq_right hq]
      rfl
    rw [agree _ hr,agree q hq,er]
    exact deck _

theorem outgoing779_full_extension_iterate
    {a : axisPlane} {r ρ : ℝ} (hρ : ρ≤r)
    {U : Set (ActualOutgoingFilledSeam x d n)} (E : punctBox (a:=a) (R:=r) ≃ₜ U)
    (Z : C(axisBox a ρ,ActualOutgoingFilledSeam x d n))
    (agree : ∀ (q : axisBox a ρ) (hq : q.2.val≠0),Z q=(E (punct778_fromFull hρ q hq)).val)
    (axis : ∀ q,(Z q).val.2∈range (capBranchInclusion x d n) ↔ q.2.val=0)
    (deck : ∀ q,(E (origPositive n q)).val.val.2=capFilledPositiveDeck x d n (E q).val.val.2)
    (q : axisBox a ρ) (j : ℕ) :
    (Z ((full779_positive n)^[j] q)).val.2=(capFilledPositiveDeck x d n)^[j] (Z q).val.2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      outgoing779_full_extension_deck x d n hρ E Z agree axis deck,ih]
theorem outgoing779_original_cap_component_injective :
    Injective (fun z : ActualOutgoingFilledSeam x d n=>z.val.2) := by
  intro z w h
  have ep : capAttachmentCapPoint x d z.val.1=capAttachmentCapPoint x d w.val.1 :=
    Subtype.ext (z.property.symm.trans
      ((congrArg (fun v=>(capBranchedProjection x d n v).val) h).trans w.property))
  apply Subtype.ext
  exact Prod.ext ((capAttachmentCapPoint_isOpenEmbedding x d).injective ep) h

def original779_fullSeamPositive (z : ActualOutgoingFilledSeam x d n) : ActualOutgoingFilledSeam x d n :=
  ⟨(z.val.1,capFilledPositiveDeck x d n z.val.2),by
    change (capBranchedProjection x d n (capFilledPositiveDeck x d n z.val.2)).val=_
    rw [capFilledPositiveDeck_projection]
    exact z.property⟩

theorem outgoing779_whole_seam_equivariance
    {a : axisPlane} {ρ : ℝ} (Z : C(axisBox a ρ,ActualOutgoingFilledSeam x d n))
    (deck : ∀ q,(Z (full779_positive n q)).val.2=capFilledPositiveDeck x d n (Z q).val.2)
    (q : axisBox a ρ) (j : ℕ) :
    Z ((full779_positive n)^[j] q)=(original779_fullSeamPositive x d n)^[j] (Z q) := by
  have gen (w : axisBox a ρ) : Z (full779_positive n w)=original779_fullSeamPositive x d n (Z w) :=
    outgoing779_original_cap_component_injective x d n (deck w)
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',gen,ih]

theorem outgoing779_full_extension_period
    {a : axisPlane} {ρ : ℝ} (Z : C(axisBox a ρ,ActualOutgoingFilledSeam x d n))
    (inj : Injective Z)
    (iter : ∀ (q : axisBox a ρ) (j : ℕ),(Z ((full779_positive n)^[j] q)).val.2=
      (capFilledPositiveDeck x d n)^[j] (Z q).val.2) (q : axisBox a ρ) :
    (full779_positive n)^[n] q=q := by
  apply inj
  apply outgoing779_original_cap_component_injective x d n
  change (Z ((full779_positive n)^[n] q)).val.2=(Z q).val.2
  rw [iter q n,SourceCapFilledDeckPeriod.capFilledPositiveDeck_iterate_period]
#print axioms outgoing779_full_extension_iterate
#print axioms outgoing779_full_extension_period
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
