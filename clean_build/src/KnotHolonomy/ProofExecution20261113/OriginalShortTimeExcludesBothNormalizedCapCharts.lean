import GeometryPhysicalMeasure
import NativeSites036
import ActualJacobian
import TwistedMatrix
import SaturatedSets
import K036RetainedPhysical
import P043SourceIncomingCanonicalReadPrefix
import P043GlobalOriginalCylinderOutgoingCoreReadback
import NeutralSpace036
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 300000

open Set Filter Topology MeasureTheory Function
open scoped Topology ContDiff RealInnerProductSpace
open Knot036.Chart
open Knot036.Trivial
open Knot036.Clear
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness P043NativeChannelCores
open NativeFiniteJets NativeTargetJets NativeInvariantSmoothing NativeExteriorJets
open I13OriginalNormalizedConjugation KnotHolonomy.P007I13.GaugeTrace GG29Construction
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapShrunkCover
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open SourceActualTwoCapSmooth001 SourceActualCapAttachment SourceOpenCollarGluing SourceActualTwoCapDivisor001
open Geometry.GG06 Geometry.GG06.Rescue809 OriginalFrame809 NormalizedFamily809

namespace KnotHolonomy.ProofExecution20261113.OriginalShortTimeExcludesBothNormalizedCapCharts

universe u

/- The time comparison takes place in the original ambient space.  The
   cap carrier only enters through the target of the gluing map, so that
   no chart-domain or regular-value assumption is needed here. -/
section Overlap

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (G : Completion.Geometry d.disk)

private theorem shifted_time_gt_two
    (t : capAttachmentTimeOpen x d) :
    2 < (capAttachmentShift x d t).val := by
  have ht : 0 < t.val := t.property.1
  change (2 : ℝ) < 2 + t.val
  exact lt_add_of_pos_right _ ht

private theorem outgoing_time
    (p : UnitS3 × capAttachmentTimeOpen x d) :
    actualAttachedTime d.disk (capAttachmentOriginalPoint x d G p).val =
      (capAttachmentShift x d p.2).val := by
  exact actualAttachedTime_openEnd_all d.disk true
    (p.1, capAttachmentShift x d p.2)

private theorem incoming_time
    (p : UnitS3 × capAttachmentTimeOpen x d) :
    actualAttachedTime d.disk
        (SourceActualIncomingAttachment001.incomingAttachmentOriginalPoint x d G p).val =
      (capAttachmentShift x d p.2).val := by
  exact actualAttachedTime_openEnd_all d.disk false
    (p.1, capAttachmentShift x d p.2)

private theorem parameter_time
    (p : actualTwoCapParameters x d) :
    2 < actualAttachedTime d.disk (actualTwoCapOriginalPoint x d G p).val := by
  cases p with
  | inl a =>
    change 2 < actualAttachedTime d.disk (capAttachmentOriginalPoint x d G a).val
    rw [outgoing_time]
    exact shifted_time_gt_two x d a.2
  | inr b =>
    change 2 < actualAttachedTime d.disk
      (SourceActualIncomingAttachment001.incomingAttachmentOriginalPoint x d G b).val
    rw [incoming_time]
    exact shifted_time_gt_two x d b.2

private theorem target_time
    (q : capAttachmentOriginalPiece x d G)
    (hq : q ∈ (actualTwoCapOverlap x d G).target) :
    2 < actualAttachedTime d.disk q.val := by
  rw [actualTwoCapOverlap_target] at hq
  obtain ⟨p, hp⟩ := hq
  rw [← hp]
  exact parameter_time x d G p

private theorem cross_target
    (a : actualTwoCapPieces x d)
    (q : capAttachmentOriginalPiece x d G)
    (h : leftInclusion (actualTwoCapOverlap x d G) a =
      rightInclusion (actualTwoCapOverlap x d G) q) :
    q ∈ (actualTwoCapOverlap x d G).target := by
  let e := actualTwoCapOverlap x d G
  obtain ⟨ha, hq⟩ := (left_right_eq_iff e a q).mp h
  exact hq ▸ e.map_source ha

private theorem retained_not_left
    (β : ℝ)
    (r : retainedOriginalOpen x d G β)
    (ht : actualAttachedTime d.disk
      (retainedOriginalAmbientPoint x d G β r) ≤ 2) :
    retainedOriginalInclusion x d G β r ∉
      range (leftInclusion (actualTwoCapOverlap x d G)) := by
  rintro ⟨a, ha⟩
  have hq := cross_target x d G a r.val ha
  have hgt := target_time x d G r.val hq
  exact (not_lt_of_ge ht) hgt

end Overlap

/- Work with the entire projection. Both native families have total
   functions even though the atlas axioms constrain only their domains.
   In particular precomposing by a gauge causes no membership obligation. -/
local instance (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (G : Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) :=
  originalNativeFilledAttachmentTopology x d G

section CapProjections

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)

private theorem sameX_left
    (q : Outgoing809.actual962FullPiece x d n)
    (v : Model 4) :
    Outgoing809.actual962SameX x d n S hn q v ∈
      range (leftInclusion (actualTwoCapOverlap x d S.completion)) := by
  let j := Outgoing809.actual962Chart x d n hn q
  let a := Outgoing809.actual962PiecePoint x d n q (j v)
  exact ⟨Sum.inl a, rfl⟩

private theorem outgoing_chart_left
    (q : Outgoing809.actual962FullPiece x d n)
    (v : Model 4) :
    (Outgoing809.actual966ChartAt x d n S hn q).projection v ∈
      range (leftInclusion (actualTwoCapOverlap x d S.completion)) := by
  -- The regular sheet and the fixed axis have different deck data.
  -- Expose each constructor before reducing their projections.
  rcases q with ⟨e | a, hm⟩
  · let b : Outgoing809.actual962FullPiece x d n := ⟨Sum.inl e, hm⟩
    change (Outgoing809.actual966ChartAtRegular x d n S hn e hm).projection v ∈ _
    exact sameX_left x d n S hn b v
  · let b : Outgoing809.actual962FullPiece x d n := ⟨Sum.inr a, hm⟩
    change (Outgoing809.actual962ChartAtAxis x d n S hn a hm).projection v ∈ _
    exact sameX_left x d n S hn b v

private theorem restrict_and_reframe_left
    (C : Registry809.Native949ChartData (ActualTwoCapAttachment x d S.completion))
    (V : Set (ActualTwoCapAttachment x d S.completion))
    (ho : IsOpen V)
    (L : Model 4 ≃L[ℝ] Model 4)
    (hC : ∀ v, C.projection v ∈
      range (leftInclusion (actualTwoCapOverlap x d S.completion)))
    (z : Model 4) :
    ((C.overOriginalOpen V ho).reframe L).projection z ∈
      range (leftInclusion (actualTwoCapOverlap x d S.completion)) := by
  exact hC (L z)

private theorem outgoing_normalized_left
    (q : Outgoing809.actual962FullPiece x d n)
    (z : Model 4) :
    (OriginalWeight809.outgoing809NormalizedChart x d n S hn q).projection z ∈
      range (leftInclusion (actualTwoCapOverlap x d S.completion)) := by
  unfold OriginalWeight809.outgoing809NormalizedChart
  dsimp only
  apply restrict_and_reframe_left
  exact outgoing_chart_left x d n S hn q

private theorem incoming_left
    (q : SourceActualIncomingUnknotCollar001.incomingCapBall)
    (z : Model 4) :
    (Incoming809.incoming949Chart x d n S hn q).projection z ∈
      range (leftInclusion (actualTwoCapOverlap x d S.completion)) := by
  let j := incoming863InverseChart q
  let a := SourceActualIncomingBallNative001.incomingNativeBallMap n (j z)
  exact ⟨Sum.inr a, rfl⟩

end CapProjections

/- Keep the dependent choice of a centre and a source vector together.
   The witness returned below will be substituted in both the domain and
   the evaluation of the family's projection in the selected atlas. -/
section Indices

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (β : ℝ)

private theorem index_dichotomy
    (j : Normalized809Index x d n S) :
    (∀ z, (normalized809Family x d n S hn β j).projection z ∈
      range (leftInclusion (actualTwoCapOverlap x d S.completion))) ∨
    (∃ k, j = Sum.inr (Sum.inr k)) := by
  cases j with
  | inl q =>
    left
    intro z
    change (OriginalWeight809.outgoing809NormalizedChart x d n S hn q).projection z ∈ _
    exact outgoing_normalized_left x d n S hn q z
  | inr tail =>
    cases tail with
    | inl q =>
      left
      intro z
      change (Incoming809.incoming949Chart x d n S hn q).projection z ∈ _
      exact incoming_left x d n S hn q z
    | inr k =>
      right
      exact ⟨k, rfl⟩

end Indices

/-- Every normalized index projecting to a retained original point at
    time at most two comes from one of the two original chart families.
    This includes the time-two level itself and all choices of beta. -/
theorem shortTimeIndexIsRetained :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (β : ℝ),
    letI := originalNativeFilledAttachmentTopology x d S.completion
    let g := retainedOriginalAmbientPoint x d S.completion β
    let inc := retainedOriginalInclusion x d S.completion β
    let f := normalized809Family x d n S hn β
    ∀ r, actualAttachedTime d.disk (g r) ≤ 2 →
      ∀ (j : Normalized809Index x d n S) (z : Model 4),
        (f j).projection z = inc r →
          ∃ k, j = Sum.inr (Sum.inr k) := by
  intro x d n S hn β g inc f r ht j z hz
  rcases index_dichotomy x d n S hn β j with hcap | hret
  · have hmem : inc r ∈ range (leftInclusion (actualTwoCapOverlap x d S.completion)) := by
      rw [← hz]
      exact hcap z
    exact (retained_not_left x d S.completion β r ht hmem).elim
  · exact hret

private theorem checkedExpected :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (β : ℝ),
    letI := originalNativeFilledAttachmentTopology x d S.completion
    let g := retainedOriginalAmbientPoint x d S.completion β
    let inc := retainedOriginalInclusion x d S.completion β
    let f := normalized809Family x d n S hn β
    ∀ r, actualAttachedTime d.disk (g r) ≤ 2 →
      ∀ (j : Normalized809Index x d n S) (z : Model 4),
        (f j).projection z = inc r →
          ∃ k, j = Sum.inr (Sum.inr k) := shortTimeIndexIsRetained.{u}

end KnotHolonomy.ProofExecution20261113.OriginalShortTimeExcludesBothNormalizedCapCharts
