import OriginalIncomingFilledCollarOpen
import OriginalR013PhysicalCompletionMeasure
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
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
open SourceCapBranchedTopology
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledCompact SourceCapFilledHausdorff
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod SourceCapMetricBoundaryCoverage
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
open SourceActualTwoCapActualPhysicalMeasure006

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (capAttachmentBall x d) := borel _
local instance : BorelSpace (capAttachmentBall x d) := ⟨rfl⟩
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCornerChartMeasure SourceChartMetricDensity
open SourceActualCapEvenlyCovered
open SourceActualTwoCapDivisor001 SourceActualSeifertCap

open SourceThreePieceOpenMeasureGlue001

theorem actualDirectPhysicalMeasure_divisorNull (hn:0<n) (gamma:ℝ) (nu:Measure ClosedBall4)
    (hnu:nu ((capPuncturedBallOpen x d:Set ClosedBall4)ᶜ)=0):
  actualDirectPhysicalMeasure x d S gamma nu (incomingActualPhysicalMeasure x d S hn)
      (actualTwoCapDivisor x d S.completion)=0 := by
  let D:=actualTwoCapDivisor x d S.completion
  have p:=attachment729_outgoing_divisor_mass x d n S nu hnu
  have m:=attachment729_incoming_divisor_mass x d n S hn
  have r:=attachment729_retained_divisor_mass x d n S gamma
  let R:=actualRetainedOriginalMeasureOnX x d S gamma
  let B:=actualMeasureOutgoing x d S.completion ∪ actualMeasureIncoming x d S.completion
  have r0:R.restrict Bᶜ D=0:=measure_mono_null (by rfl : D⊆D) (le_antisymm ((Measure.restrict_le_self : R.restrict Bᶜ ≤ R) D |>.trans (le_of_eq r)) (bot_le))
  change (actualOutgoingMeasureOnX x d S.completion nu + actualIncomingMeasureOnX x d S.completion
    (incomingActualPhysicalMeasure x d S hn) + R.restrict Bᶜ) D=0
  simp only [Measure.add_apply]
  change actualOutgoingMeasureOnX x d S.completion nu D=0 at p
  change actualIncomingMeasureOnX x d S.completion (incomingActualPhysicalMeasure x d S hn) D=0 at m
  rw [p,m,r0];simp

theorem actualDirectPhysicalMeasure_fullSupport (hS:S.GeometryConditions) (hn:0<n) (gamma:ℝ)
    (hg:0<gamma) (nu:Measure ClosedBall4) (np:∀U:Set ClosedBall4, IsOpen U→U.Nonempty→0<nu U):
    Measure.IsOpenPosMeasure (actualDirectPhysicalMeasure x d S gamma nu (incomingActualPhysicalMeasure x d S hn)) := by
  let P:=actualMeasureOutgoing x d S.completion
  let M:=actualMeasureIncoming x d S.completion
  let p:=actualOutgoingMeasureOnX x d S.completion nu
  let m:=actualIncomingMeasureOnX x d S.completion (incomingActualPhysicalMeasure x d S hn)
  let r:=actualRetainedOriginalMeasureOnX x d S gamma
  constructor
  intro U oU ne
  change (p+m+r.restrict (P∪ M)ᶜ) U≠0
  simp only [Measure.add_apply,ne_eq,add_eq_zero,not_and]
  rintro ⟨pzero,mzero⟩ rzero
  have disP:Disjoint U P:=by
    apply Set.disjoint_left.mpr
    rintro z zu ⟨a,rfl⟩
    exact (ne_of_gt (attachment733_outgoing_open_positive x d n S nu np U oU a zu)) pzero
  have disM:Disjoint U M:=by
    apply Set.disjoint_left.mpr
    rintro z zu ⟨a,rfl⟩
    exact (ne_of_gt (attachment733_incoming_open_positive x d n S hS hn U oU a zu)) mzero
  have sub:U⊆(P∪M)ᶜ:=by intro z zu h;exact h.elim (fun hp=>Set.disjoint_left.mp disP zu hp) (fun hm=>Set.disjoint_left.mp disM zu hm)
  obtain ⟨z,zu⟩:=ne
  have cover:z∈P∪M∪range (retainedOriginalInclusion x d S.completion gamma):=by
    change z∈actualMeasureOutgoing x d S.completion∪actualMeasureIncoming x d S.completion∪_
    rw [actualMeasureOutgoing,actualMeasureIncoming,actualTwoCap_shrunk_three_piece_cover x d S.completion gamma hg]; trivial
  obtain ⟨a,rfl⟩:=cover.resolve_left (sub zu)
  rw [Measure.restrict_apply oU.measurableSet,inter_eq_left.mpr sub] at rzero
  exact (ne_of_gt (attachment733_retained_open_positive x d n S hS gamma U oU a zu)) rzero
#print axioms actualDirectPhysicalMeasure_divisorNull
#print axioms actualDirectPhysicalMeasure_fullSupport
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
