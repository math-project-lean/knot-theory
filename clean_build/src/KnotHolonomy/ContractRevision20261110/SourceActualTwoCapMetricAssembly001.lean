import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001

/-!
Metric assembly on the fixed actual two-cap divisor complement.  The
three opens and their inverse maps are the literal quotient inclusions;
the retained metric is exactly S.metricData.metric pulled by its original
physical point map.  Same-piece agreement and disjoint cap images are
proved from those maps.  Only the two named actual collar comparisons
remain as inputs to this assembly step.

The outgoing comparison is supplied by
exists_actualOutgoingInverseMetric_refinement.  The incoming selected
metric construction must supply the incoming comparison before this
receiver is an unconditional SOURCE caller.  These comparisons are not
new Input hypotheses.  No physical measure, full-axis connection, H0,
closed D_X, heat result or index is inferred from ordinary metric assembly.

DRAFT_UNBUILT: kernel build and exact-owner recursive audit are pending.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 2048
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricAssembly001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open SourceActualTwoCapPieceDiffeomorph001 SourceActualTwoCapMetricPieces001
open SourceOpenMetricGlue001 SourcePartialMetricPullback001 SourceSmoothMetricQuadratic

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))

def OutgoingRetainedMetricAgreement
    (gamma : ℝ)
    (gOut : SmoothMetric (n := 4) (outgoingComplementOpen x d)) :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  Prop := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact ∀ (a : outgoingComplementOpen x d)
    (b : retainedOriginalComplementOpen x d S.completion gamma)
    (p : ActualTwoCapComplement x d S.completion),
    p ∈ (outgoingPieceDiffeomorph x d S.completion a).target →
    p ∈ (retainedPieceDiffeomorph x d S.completion gamma b).target →
    partialInverseMetric (𝓡 4) (outgoingPieceDiffeomorph x d S.completion a) gOut.tensor p =
      partialInverseMetric (𝓡 4) (retainedPieceDiffeomorph x d S.completion gamma b)
        (actualRetainedMetricTensor x d n S gamma) p

def IncomingRetainedMetricAgreement
    (gamma : ℝ)
    (gIn : SmoothMetric (n := 4) incomingComplementOpen) :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  Prop := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact ∀ (a : incomingComplementOpen)
    (b : retainedOriginalComplementOpen x d S.completion gamma)
    (p : ActualTwoCapComplement x d S.completion),
    p ∈ (incomingPieceDiffeomorph x d S.completion a).target →
    p ∈ (retainedPieceDiffeomorph x d S.completion gamma b).target →
    partialInverseMetric (𝓡 4) (incomingPieceDiffeomorph x d S.completion a) gIn.tensor p =
      partialInverseMetric (𝓡 4) (retainedPieceDiffeomorph x d S.completion gamma b)
        (actualRetainedMetricTensor x d n S gamma) p

variable (gamma : ℝ)
  (gOut : SmoothMetric (n := 4) (outgoingComplementOpen x d))
  (gIn : SmoothMetric (n := 4) incomingComplementOpen)
  (hOut : OutgoingRetainedMetricAgreement x d n S gamma gOut)
  (hIn : IncomingRetainedMetricAgreement x d n S gamma gIn)

include hOut hIn

/-- All nine comparisons are discharged by the actual inclusion laws and
the two metric-matching lemmas.  No arbitrary cover cocycle is requested. -/
theorem actualMetricPieceTensor_agree :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (i j : ActualMetricPieceIndex x d n S gamma)
    (p : ActualTwoCapComplement x d S.completion)
    (hi : p ∈ actualMetricPieceOpen x d n S gamma i)
    (hj : p ∈ actualMetricPieceOpen x d n S gamma j),
    actualMetricPieceTensor x d n S gamma gOut.tensor gIn.tensor i p =
      actualMetricPieceTensor x d n S gamma gOut.tensor gIn.tensor j p := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro i j p hi hj
  rcases i with a | a | a
  · rcases j with b | b | b
    · apply actualOutgoingInverseMetric_anchor_independent x d n S gOut.tensor a b p
      change p ∈ (outgoingPieceDiffeomorph x d S.completion a).target at hi
      rwa [outgoingPieceDiffeomorph_target] at hi
    · exact False.elim ((Set.disjoint_left.mp
        (actualMetricPieceOpen_outgoing_incoming_disjoint x d n S gamma a b)) hi hj)
    · exact hOut a b p hi hj
  · rcases j with b | b | b
    · exact False.elim ((Set.disjoint_left.mp
        (actualMetricPieceOpen_outgoing_incoming_disjoint x d n S gamma b a)) hj hi)
    · apply actualIncomingInverseMetric_anchor_independent x d n S gIn.tensor a b p
      change p ∈ (incomingPieceDiffeomorph x d S.completion a).target at hi
      rwa [incomingPieceDiffeomorph_target] at hi
    · exact hIn a b p hi hj
  · rcases j with b | b | b
    · exact (hOut b a p hj hi).symm
    · exact (hIn b a p hj hi).symm
    · apply actualRetainedInverseMetric_anchor_independent x d n S gamma a b p
      change p ∈ (retainedPieceDiffeomorph x d S.completion gamma a).target at hi
      rwa [retainedPieceDiffeomorph_target] at hi

variable (hgamma : 0 < gamma)

/-- The ordinary metric on the SAME M, with every actual piece pullback
fixed below.  This is conditional only on the two explicit construction
outputs; the final SOURCE tuple caller must supply both of them. -/
def actualTwoCapSmoothMetric :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  SmoothMetric (n := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact 4) (ActualTwoCapComplement x d S.completion) :=
  openSmoothMetric (actualMetricPieceOpen x d n S gamma)
    (actualMetricPieceOpen_cover x d n S gamma hgamma)
    (actualMetricPieceTensor x d n S gamma gOut.tensor gIn.tensor)
    (actualMetricPieceTensor_agree x d n S gamma gOut gIn hOut hIn)
    (fun i p _ a b => actualMetricPieceTensor_symmetric x d n S gamma
      gOut.tensor gIn.tensor gOut.symmetric gIn.symmetric i p a b)
    (actualMetricPieceTensor_positive x d n S gamma
      gOut.tensor gIn.tensor gOut.positive gIn.positive)
    (actualMetricPieceTensor_quadratic_smoothOn x d n S gamma
      gOut.tensor gIn.tensor (smoothMetricQuadratic_contMDiff gOut)
      (smoothMetricQuadratic_contMDiff gIn))

theorem actualTwoCapSmoothMetric_on :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (i : ActualMetricPieceIndex x d n S gamma)
    (p : ActualTwoCapComplement x d S.completion)
    (hp : p ∈ actualMetricPieceOpen x d n S gamma i),
    (actualTwoCapSmoothMetric x d n S gamma gOut gIn hOut hIn hgamma).tensor p =
      actualMetricPieceTensor x d n S gamma gOut.tensor gIn.tensor i p := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro i p hp
  exact openMetricTensor_on (actualMetricPieceOpen x d n S gamma)
    (actualMetricPieceOpen_cover x d n S gamma hgamma)
    (actualMetricPieceTensor x d n S gamma gOut.tensor gIn.tensor)
    (actualMetricPieceTensor_agree x d n S gamma gOut gIn hOut hIn) i p hp

theorem actualTwoCapSmoothMetric_outgoing :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (q : outgoingComplementOpen x d) (a b : TangentSpace (𝓡 4) q),
    (actualTwoCapSmoothMetric x d n S gamma gOut gIn hOut hIn hgamma).tensor
        (outgoingComplementInclusion x d S.completion q)
        (mfderiv (𝓡 4) (𝓡 4) (outgoingComplementInclusion x d S.completion) q a)
        (mfderiv (𝓡 4) (𝓡 4) (outgoingComplementInclusion x d S.completion) q b) =
      gOut.tensor q a b := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro q a b
  let e := outgoingPieceDiffeomorph x d S.completion q
  have he : (e : outgoingComplementOpen x d → ActualTwoCapComplement x d S.completion) =
      outgoingComplementInclusion x d S.completion :=
    funext (outgoingPieceDiffeomorph_apply x d S.completion q)
  have hp : outgoingComplementInclusion x d S.completion q ∈
      actualMetricPieceOpen x d n S gamma (.inl q) := by
    change outgoingComplementInclusion x d S.completion q ∈ e.target
    rw [outgoingPieceDiffeomorph_target]
    exact mem_range_self q
  have hg := actualTwoCapSmoothMetric_on x d n S gamma gOut gIn hOut hIn hgamma
    (.inl q) (outgoingComplementInclusion x d S.completion q) hp
  rw [hg]
  change partialInverseMetric (𝓡 4) e gOut.tensor
    (outgoingComplementInclusion x d S.completion q)
    (mfderiv (𝓡 4) (𝓡 4) (outgoingComplementInclusion x d S.completion) q a)
    (mfderiv (𝓡 4) (𝓡 4) (outgoingComplementInclusion x d S.completion) q b) = _
  rw [←he]
  exact partialInverseMetric_actual_readback (𝓡 4) e gOut.tensor q
    (outgoingPieceDiffeomorph_mem_source x d S.completion q q) a b

theorem actualTwoCapSmoothMetric_incoming :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (q : incomingComplementOpen) (a b : TangentSpace (𝓡 4) q),
    (actualTwoCapSmoothMetric x d n S gamma gOut gIn hOut hIn hgamma).tensor
        (incomingComplementInclusion x d S.completion q)
        (mfderiv (𝓡 4) (𝓡 4) (incomingComplementInclusion x d S.completion) q a)
        (mfderiv (𝓡 4) (𝓡 4) (incomingComplementInclusion x d S.completion) q b) =
      gIn.tensor q a b := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro q a b
  let e := incomingPieceDiffeomorph x d S.completion q
  have he : (e : incomingComplementOpen → ActualTwoCapComplement x d S.completion) =
      incomingComplementInclusion x d S.completion :=
    funext (incomingPieceDiffeomorph_apply x d S.completion q)
  have hp : incomingComplementInclusion x d S.completion q ∈
      actualMetricPieceOpen x d n S gamma (.inr (.inl q)) := by
    change incomingComplementInclusion x d S.completion q ∈ e.target
    rw [incomingPieceDiffeomorph_target]
    exact mem_range_self q
  have hg := actualTwoCapSmoothMetric_on x d n S gamma gOut gIn hOut hIn hgamma
    (.inr (.inl q)) (incomingComplementInclusion x d S.completion q) hp
  rw [hg]
  change partialInverseMetric (𝓡 4) e gIn.tensor
    (incomingComplementInclusion x d S.completion q)
    (mfderiv (𝓡 4) (𝓡 4) (incomingComplementInclusion x d S.completion) q a)
    (mfderiv (𝓡 4) (𝓡 4) (incomingComplementInclusion x d S.completion) q b) = _
  rw [←he]
  exact partialInverseMetric_actual_readback (𝓡 4) e gIn.tensor q
    (incomingPieceDiffeomorph_mem_source x d S.completion q q) a b

set_option maxHeartbeats 2200000 in
theorem actualTwoCapSmoothMetric_original :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (q : retainedOriginalComplementOpen x d S.completion gamma)
    (a b : TangentSpace (𝓡 4) q),
    (actualTwoCapSmoothMetric x d n S gamma gOut gIn hOut hIn hgamma).tensor
        (retainedOriginalComplementInclusion x d S.completion gamma q)
        (mfderiv (𝓡 4) (𝓡 4) (retainedOriginalComplementInclusion x d S.completion gamma) q a)
        (mfderiv (𝓡 4) (𝓡 4) (retainedOriginalComplementInclusion x d S.completion gamma) q b) =
      S.metricData.metric.tensor (actualRetainedOriginalPoint x d n S gamma q)
        (mfderiv (𝓡 4) (𝓡 4) (actualRetainedOriginalPoint x d n S gamma) q a)
        (mfderiv (𝓡 4) (𝓡 4) (actualRetainedOriginalPoint x d n S gamma) q b) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro q a b
  let e := retainedPieceDiffeomorph x d S.completion gamma q
  have he : (e : retainedOriginalComplementOpen x d S.completion gamma →
      ActualTwoCapComplement x d S.completion) =
        retainedOriginalComplementInclusion x d S.completion gamma :=
    funext (retainedPieceDiffeomorph_apply x d S.completion gamma q)
  have hp : retainedOriginalComplementInclusion x d S.completion gamma q ∈
      actualMetricPieceOpen x d n S gamma (.inr (.inr q)) := by
    change retainedOriginalComplementInclusion x d S.completion gamma q ∈ e.target
    rw [retainedPieceDiffeomorph_target]
    exact mem_range_self q
  have hg := actualTwoCapSmoothMetric_on x d n S gamma gOut gIn hOut hIn hgamma
    (.inr (.inr q)) (retainedOriginalComplementInclusion x d S.completion gamma q) hp
  rw [hg]
  change partialInverseMetric (𝓡 4) e (actualRetainedMetricTensor x d n S gamma)
    (retainedOriginalComplementInclusion x d S.completion gamma q)
    (mfderiv (𝓡 4) (𝓡 4) (retainedOriginalComplementInclusion x d S.completion gamma) q a)
    (mfderiv (𝓡 4) (𝓡 4) (retainedOriginalComplementInclusion x d S.completion gamma) q b) = _
  rw [←he]
  exact partialInverseMetric_actual_readback (𝓡 4) e (actualRetainedMetricTensor x d n S gamma) q
    (retainedPieceDiffeomorph_mem_source x d S.completion gamma q q) a b

#print axioms actualMetricPieceTensor_agree
#print axioms actualTwoCapSmoothMetric
#print axioms actualTwoCapSmoothMetric_outgoing
#print axioms actualTwoCapSmoothMetric_incoming
#print axioms actualTwoCapSmoothMetric_original
end KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricAssembly001
