import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
import KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetricMatch001
import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapSeamGeometry

/-!
The actual outgoing inverse metric and the original retained inverse metric
agree on their intersection in the SAME two-cap complement.  The proof uses
the original quotient equality to obtain a genuine punctured collar point,
then the selected metric's SAME V and the already constructed uniform beta.
All maps and every tangent slot are the actual inclusion mfderiv.

The matching width is chosen after V and before any point or chart anchor.
No equality on the whole old attachment seam is asserted.  No incoming
metric, global analytic domain, heat theorem or index is supplied here.
DRAFT_UNBUILT: kernel build and exact-owner recursive audit are pending.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceActualTwoCapOutgoingMetricGlue001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceSmoothTensorPullback
open SourceActualSeifertCap SourceCapBranchedCarrier SourceCapFullDiskTransition
open SourceCapFilledChartedSpace SourceCapFilledDeckSmooth SourceCapMatchedCollarMetric
open SourceActualCapPuncturedCollar SourceActualCapInteriorCollar SourceActualCapOriginalCollar
open SourceActualCapProductCoordinates SourceActualCapCollarMetric
open SourceActualCapAttachment SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open SourceActualTwoCapAssociatedSeam SourceActualTwoCapSeamGeometry
open SourceActualCapOrdinaryMetric001 SourceActualCapOrdinaryMetricMatch001
open SourceActualTwoCapPieceDiffeomorph001 SourceOpenInclusionSmooth001
open SourcePartialMetricPullback001 SourcePartialMetricCompatibility001
open SourceActualTwoCapMetricPieces001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (gamma : ℝ)

/-- The genuine overlap, viewed as an open subset of the outgoing piece.
The retained anchor only totalizes its inverse outside the image. -/
def actualOutgoingRetainedOverlapOpen
    (a : retainedOriginalComplementOpen x d S.completion gamma) :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  TopologicalSpace.Opens (outgoingComplementOpen x d) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact ⟨outgoingComplementInclusion x d S.completion ⁻¹'
      (retainedPieceDiffeomorph x d S.completion gamma a).target,
    (retainedPieceDiffeomorph x d S.completion gamma a).open_target.preimage
      (outgoingComplementInclusion_smooth x d S.completion).continuous⟩

def actualOutgoingRetainedToOutgoing
    (a : retainedOriginalComplementOpen x d S.completion gamma)
    (q : actualOutgoingRetainedOverlapOpen x d n S gamma a) :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  outgoingComplementOpen x d := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact q.val

theorem actualOutgoingRetainedToOutgoing_smooth :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (a : retainedOriginalComplementOpen x d S.completion gamma),
    ContMDiff (𝓡 4) (𝓡 4) ∞ (actualOutgoingRetainedToOutgoing x d n S gamma a) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro a
  exact contMDiff_subtype_val

def actualOutgoingRetainedToRetained
    (a : retainedOriginalComplementOpen x d S.completion gamma)
    (q : actualOutgoingRetainedOverlapOpen x d n S gamma a) :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  retainedOriginalComplementOpen x d S.completion gamma := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (retainedPieceDiffeomorph x d S.completion gamma a).symm
    (outgoingComplementInclusion x d S.completion q.val)

theorem actualOutgoingRetainedToRetained_smooth :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (a : retainedOriginalComplementOpen x d S.completion gamma),
    ContMDiff (𝓡 4) (𝓡 4) ∞ (actualOutgoingRetainedToRetained x d n S gamma a) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro a
  exact (retainedPieceDiffeomorph x d S.completion gamma a).contMDiffOn_invFun.comp_contMDiff
    ((outgoingComplementInclusion_smooth x d S.completion).comp contMDiff_subtype_val)
    (fun q => q.property)

theorem actualOutgoingRetained_quotient :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (a : retainedOriginalComplementOpen x d S.completion gamma)
    (q : actualOutgoingRetainedOverlapOpen x d n S gamma a),
    outgoingComplementInclusion x d S.completion q.val =
      retainedOriginalComplementInclusion x d S.completion gamma
        (actualOutgoingRetainedToRetained x d n S gamma a q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro a q
  exact ((retainedPieceDiffeomorph x d S.completion gamma a).right_inv q.property).symm.trans
    (retainedPieceDiffeomorph_apply x d S.completion gamma a _)

/-- The same ambient cap point, with collar membership supplied by the
literal equality in the original two-cap quotient. -/
def actualOutgoingRetainedToPunctured
    (a : retainedOriginalComplementOpen x d S.completion gamma)
    (q : actualOutgoingRetainedOverlapOpen x d n S gamma a) :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  capPuncturedCollarOpen x d := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact ⟨q.val.val.val,
    (actualOutgoingSeamOfOverlap x d n S q.val
      (actualOutgoingRetainedToRetained x d n S gamma a q).val
      (actualOutgoingRetained_quotient x d n S gamma a q)).property,
    q.val.property⟩

theorem actualOutgoingRetainedToPunctured_smooth :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (a : retainedOriginalComplementOpen x d S.completion gamma),
    ContMDiff (𝓡 4) (𝓡 4) ∞ (actualOutgoingRetainedToPunctured x d n S gamma a) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro a
  apply (ContMDiff.subtypeVal_comp_iff (capPuncturedCollarOpen x d) _).mp
  exact (contMDiff_subtype_val (U := capAttachmentBall x d)).comp
    ((contMDiff_subtype_val (U := outgoingComplementOpen x d)).comp contMDiff_subtype_val)

theorem actualOutgoingRetainedToPunctured_outgoing :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (a : retainedOriginalComplementOpen x d S.completion gamma)
    (q : actualOutgoingRetainedOverlapOpen x d n S gamma a),
    capPuncturedToOutgoing x d (actualOutgoingRetainedToPunctured x d n S gamma a q) =
      actualOutgoingRetainedToOutgoing x d n S gamma a q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro a q
  apply Subtype.ext
  apply Subtype.ext
  rfl

/-- The actual punctured collar map has exactly the original point selected
by the retained inverse, without a derivative or coordinate relabelling. -/
theorem actualOutgoingRetainedToPunctured_original :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (a : retainedOriginalComplementOpen x d S.completion gamma)
    (q : actualOutgoingRetainedOverlapOpen x d n S gamma a),
    capProductPhysicalPoint x d S.completion
        (actualOutgoingRetainedToPunctured x d n S gamma a q) =
      actualRetainedOriginalPoint x d n S gamma
        (actualOutgoingRetainedToRetained x d n S gamma a q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro a q
  let r := actualOutgoingRetainedToRetained x d n S gamma a q
  let h := actualOutgoingRetained_quotient x d n S gamma a q
  have hp := actualOutgoingSeamOfOverlap_physical x d n S q.val r.val h
  have hr := actualOutgoingSeamOriginalPoint_readback x d n S
    (actualOutgoingSeamOfOverlap x d n S q.val r.val h)
  apply Subtype.ext
  exact hr.symm.trans (congrArg Subtype.val hp)

variable (hn : 0 < n)
  (g : ∀ z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)

/-- This intermediate premise is the exact output of
exists_sameV_original_metric_refinement, applied below.  It is not an added
SOURCE/Input hypothesis. -/
theorem actualOutgoingRetained_common_metric :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (hcollar : ∀ (q : capPuncturedCollarOpen x d)
        (r : retainedOriginalComplementOpen x d S.completion gamma),
      outgoingComplementInclusion x d S.completion (capPuncturedToOutgoing x d q) =
          retainedOriginalComplementInclusion x d S.completion gamma r →
        ∀ a b : TangentSpace (𝓡 4) q,
          actualOutgoingMetricTensor x d n hn g (capPuncturedToOutgoing x d q)
            (mfderiv (𝓡 4) (𝓡 4) (capPuncturedToOutgoing x d) q a)
            (mfderiv (𝓡 4) (𝓡 4) (capPuncturedToOutgoing x d) q b) =
              capMetricTensor x d S q a b)
    (a : retainedOriginalComplementOpen x d S.completion gamma),
    smoothTensorPullback (𝓡 4) (𝓡 4) (actualOutgoingRetainedToOutgoing x d n S gamma a)
        (actualOutgoingMetricTensor x d n hn g) =
      smoothTensorPullback (𝓡 4) (𝓡 4) (actualOutgoingRetainedToRetained x d n S gamma a)
        (actualRetainedMetricTensor x d n S gamma) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hcollar a
  let f := actualOutgoingRetainedToPunctured x d n S gamma a
  let r := actualOutgoingRetainedToRetained x d n S gamma a
  have hfo : capPuncturedToOutgoing x d ∘ f =
      actualOutgoingRetainedToOutgoing x d n S gamma a :=
    funext (actualOutgoingRetainedToPunctured_outgoing x d n S gamma a)
  have hfr : capProductPhysicalPoint x d S.completion ∘ f =
      actualRetainedOriginalPoint x d n S gamma ∘ r :=
    funext (actualOutgoingRetainedToPunctured_original x d n S gamma a)
  have hf := (actualOutgoingRetainedToPunctured_smooth x d n S gamma a).mdifferentiable (by simp)
  have hr := (actualOutgoingRetainedToRetained_smooth x d n S gamma a).mdifferentiable (by simp)
  calc
    _ = smoothTensorPullback (𝓡 4) (𝓡 4) f
        (smoothTensorPullback (𝓡 4) (𝓡 4) (capPuncturedToOutgoing x d)
          (actualOutgoingMetricTensor x d n hn g)) := by
      rw [smoothTensorPullback_comp (𝓡 4) (𝓡 4) (𝓡 4) f
        (capPuncturedToOutgoing x d) _ hf
        ((capPuncturedToOutgoing_smooth x d).mdifferentiable (by simp)),hfo]
    _ = smoothTensorPullback (𝓡 4) (𝓡 4) f (capMetricTensor x d S) := by
      funext q
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro v
      apply hcollar (f q) (r q)
      rw [actualOutgoingRetainedToPunctured_outgoing]
      exact actualOutgoingRetained_quotient x d n S gamma a q
    _ = smoothTensorPullback (𝓡 4) (𝓡 4)
        (capProductPhysicalPoint x d S.completion ∘ f) S.metricData.metric.tensor :=
      smoothTensorPullback_comp (𝓡 4) (𝓡 4) (𝓡 4) f
        (capProductPhysicalPoint x d S.completion) S.metricData.metric.tensor hf
        ((capProductPhysicalPoint_smooth x d S.completion).mdifferentiable (by simp))
    _ = smoothTensorPullback (𝓡 4) (𝓡 4)
        (actualRetainedOriginalPoint x d n S gamma ∘ r) S.metricData.metric.tensor := by rw [hfr]
    _ = smoothTensorPullback (𝓡 4) (𝓡 4) r (actualRetainedMetricTensor x d n S gamma) :=
      (smoothTensorPullback_comp (𝓡 4) (𝓡 4) (𝓡 4) r
        (actualRetainedOriginalPoint x d n S gamma) S.metricData.metric.tensor hr
        ((actualRetainedOriginalPoint_smooth x d n S gamma).mdifferentiable (by simp))).symm

theorem actualOutgoingRetainedInverseMetric_agree_of_collar :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (hcollar : ∀ (q : capPuncturedCollarOpen x d)
        (r : retainedOriginalComplementOpen x d S.completion gamma),
      outgoingComplementInclusion x d S.completion (capPuncturedToOutgoing x d q) =
          retainedOriginalComplementInclusion x d S.completion gamma r →
        ∀ a b : TangentSpace (𝓡 4) q,
          actualOutgoingMetricTensor x d n hn g (capPuncturedToOutgoing x d q)
            (mfderiv (𝓡 4) (𝓡 4) (capPuncturedToOutgoing x d) q a)
            (mfderiv (𝓡 4) (𝓡 4) (capPuncturedToOutgoing x d) q b) =
              capMetricTensor x d S q a b)
    (a : outgoingComplementOpen x d)
    (b : retainedOriginalComplementOpen x d S.completion gamma)
    (p : ActualTwoCapComplement x d S.completion)
    (hp : p ∈ (outgoingPieceDiffeomorph x d S.completion a).target)
    (hp' : p ∈ (retainedPieceDiffeomorph x d S.completion gamma b).target),
    partialInverseMetric (𝓡 4) (outgoingPieceDiffeomorph x d S.completion a)
        (actualOutgoingMetricTensor x d n hn g) p =
      partialInverseMetric (𝓡 4) (retainedPieceDiffeomorph x d S.completion gamma b)
        (actualRetainedMetricTensor x d n S gamma) p := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hcollar a b p hp hp'
  let e := outgoingPieceDiffeomorph x d S.completion a
  let e' := retainedPieceDiffeomorph x d S.completion gamma b
  let f := actualOutgoingRetainedToOutgoing x d n S gamma b
  let f' := actualOutgoingRetainedToRetained x d n S gamma b
  have hq : outgoingComplementInclusion x d S.completion (e.symm p) = p :=
    (outgoingPieceDiffeomorph_apply x d S.completion a (e.symm p)).symm.trans (e.right_inv hp)
  let q : actualOutgoingRetainedOverlapOpen x d n S gamma b :=
    ⟨e.symm p, by
      change outgoingComplementInclusion x d S.completion (e.symm p) ∈ e'.target
      rw [hq]
      exact hp'⟩
  have hpoint (r : actualOutgoingRetainedOverlapOpen x d n S gamma b) :
      e (f r) = e' (f' r) := by
    rw [outgoingPieceDiffeomorph_apply,retainedPieceDiffeomorph_apply]
    exact actualOutgoingRetained_quotient x d n S gamma b r
  have hmetric (r : actualOutgoingRetainedOverlapOpen x d n S gamma b)
      (u v : TangentSpace (𝓡 4) r) :
      actualOutgoingMetricTensor x d n hn g (f r)
          (mfderiv (𝓡 4) (𝓡 4) f r u) (mfderiv (𝓡 4) (𝓡 4) f r v) =
        actualRetainedMetricTensor x d n S gamma (f' r)
          (mfderiv (𝓡 4) (𝓡 4) f' r u) (mfderiv (𝓡 4) (𝓡 4) f' r v) :=
    congrArg (fun A => A r u v)
      (actualOutgoingRetained_common_metric x d n S gamma hn g hcollar b)
  have heD : (mfderiv (𝓡 4) (𝓡 4) (e : outgoingComplementOpen x d →
      ActualTwoCapComplement x d S.completion) (f q)).IsInvertible :=
    ⟨(e.isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞
      (outgoingPieceDiffeomorph_mem_source x d S.completion a (f q))).mfderivToContinuousLinearEquiv (by simp),rfl⟩
  have hfD : (mfderiv (𝓡 4) (𝓡 4) f q).IsInvertible :=
    ⟨((openInclusion_isLocalDiffeomorph_smooth (𝓡 4)
      (actualOutgoingRetainedOverlapOpen x d n S gamma b)) q).mfderivToContinuousLinearEquiv (by simp),rfl⟩
  have hcompD := TauCeti.isInvertible_mfderiv_comp heD hfD
  have honto : Surjective (mfderiv (𝓡 4) (𝓡 4)
      ((e : outgoingComplementOpen x d → ActualTwoCapComplement x d S.completion) ∘ f) q) := by
    obtain ⟨D,hD⟩ := hcompD
    rw [←hD]
    exact D.surjective
  have h := partialInverseMetric_eq_of_common_pullback (𝓡 4) e e'
    (actualOutgoingMetricTensor x d n hn g) (actualRetainedMetricTensor x d n S gamma)
    f f' (actualOutgoingRetainedToOutgoing_smooth x d n S gamma b)
    (actualOutgoingRetainedToRetained_smooth x d n S gamma b)
    (fun r => outgoingPieceDiffeomorph_mem_source x d S.completion a (f r))
    (fun r => retainedPieceDiffeomorph_mem_source x d S.completion gamma b (f' r))
    hpoint hmetric q honto
  change partialInverseMetric (𝓡 4) e (actualOutgoingMetricTensor x d n hn g) (e (e.symm p)) =
    partialInverseMetric (𝓡 4) e' (actualRetainedMetricTensor x d n S gamma) (e (e.symm p)) at h
  have hep : e (e.symm p) = p := e.right_inv hp
  rw [hep] at h
  exact h

/-- Actual outgoing compatibility on every sufficiently small refinement.
The SAME already selected V supplies beta uniformly before anchors/points.
All intermediate matching premises above are discharged here. -/
theorem exists_actualOutgoingInverseMetric_refinement :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (hS : S.GeometryConditions) (anchor : Circle)
    (hdeck : letI := capFilledChartedSpace x d n hn
      ∀ z : CapFilledCarrier x d n, ∀ a b : TangentSpace (𝓡∂ 4) z,
        g (capFilledPositiveDeck x d n z)
          (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z a)
          (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z b) = g z a b)
    (W : Set (CapFilledCarrier x d n)) (V : TopologicalSpace.Opens ClosedBall4)
    (hg : ∀ z ∈ W, g z = capMatchedCollarTensor x d n hn S anchor z)
    (hVW : capBranchedProjection x d n ⁻¹' (V : Set ClosedBall4) ⊆ W)
    (hV : ∀ y : ClosedBall4, ‖y.val‖ = 1 → y ∈ V),
    ∃ beta : ℝ, 0 < beta ∧ beta < capAttachmentWidth x d ∧
      ∀ gamma : ℝ, 0 < gamma → gamma ≤ beta →
        ∀ (a : outgoingComplementOpen x d)
          (b : retainedOriginalComplementOpen x d S.completion gamma)
          (p : ActualTwoCapComplement x d S.completion),
          p ∈ (outgoingPieceDiffeomorph x d S.completion a).target →
          p ∈ (retainedPieceDiffeomorph x d S.completion gamma b).target →
          partialInverseMetric (𝓡 4) (outgoingPieceDiffeomorph x d S.completion a)
              (actualOutgoingMetricTensor x d n hn g) p =
            partialInverseMetric (𝓡 4) (retainedPieceDiffeomorph x d S.completion gamma b)
              (actualRetainedMetricTensor x d n S gamma) p := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hS anchor hdeck W V hg hVW hV
  obtain ⟨beta,hpos,hsmall,hm⟩ :=
    exists_sameV_original_metric_refinement x d n hn S hS anchor g hdeck W V hg hVW hV
  refine ⟨beta,hpos,hsmall,?_⟩
  intro gamma hgamma hgb a b p hp hp'
  exact actualOutgoingRetainedInverseMetric_agree_of_collar x d n S gamma hn g
    (hm gamma hgamma hgb).2 a b p hp hp'

#print axioms actualOutgoingRetainedToRetained_smooth
#print axioms actualOutgoingRetainedToPunctured_original
#print axioms actualOutgoingRetained_common_metric
#print axioms actualOutgoingRetainedInverseMetric_agree_of_collar
#print axioms exists_actualOutgoingInverseMetric_refinement
end KnotHolonomy.ContractRevision20261110.SourceActualTwoCapOutgoingMetricGlue001
