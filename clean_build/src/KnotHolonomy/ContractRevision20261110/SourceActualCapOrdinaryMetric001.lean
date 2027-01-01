import KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetricSmooth001
import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapComplement
import KnotHolonomy.ContractRevision20261109.SourceActualCapChartMetric

/-!
The SAME descended cap tensor on the actual ordinary outgoing piece of
the already fixed two-cap complement.  Its tangent map into the actual
ClosedBall4 is used in both slots.  The ordinary and half-space models
are never identified by relabelling their tangent coordinates.

The later same-V collar comparison supplies the original metric readback
on a refined open cover of the SAME X.  This file does not assert that
the selected cap metric matches on the entire old attachment overlap.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapFilledDeckSmooth SourceCapFullDiskTransition
open SourceActualBallSmoothInclusion SourceActualCapChartMetric SourceSmoothTensorPullback
open SourceActualCapEvenlyCovered SourceActualCapAttachment SourceActualTwoCapComplement
open SourceActualCapProjectionMetric001 SourceActualCapProjectionMetricSmooth001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def actualOutgoingClosedBallPoint (q : outgoingComplementOpen x d) : ClosedBall4 :=
  ⟨q.val.val,Metric.ball_subset_closedBall q.val.property⟩

theorem actualOutgoingClosedBallPoint_offAxis (q : outgoingComplementOpen x d) :
    (actualOutgoingClosedBallPoint x d q).val ∉ sourceCapDivisor x d :=
  q.property

theorem actualOutgoingAmbientPoint_smooth :
    ContMDiff (𝓡 4) 𝓘(ℝ,E4) ∞
      (fun q : outgoingComplementOpen x d => q.val.val) :=
  (contMDiff_subtype_val (U := capAttachmentBall x d)).comp
    (contMDiff_subtype_val (U := outgoingComplementOpen x d))

theorem actualOutgoingClosedBallPoint_smooth :
    ContMDiff (𝓡 4) (𝓡∂ 4) ∞ (actualOutgoingClosedBallPoint x d) := by
  apply (actualBall_contMDiff_iff_ambient (𝓡 4) _).mpr
  exact actualOutgoingAmbientPoint_smooth x d

theorem actualOutgoingAmbientPoint_derivative_injective (q : outgoingComplementOpen x d) :
    Injective (mfderiv (𝓡 4) 𝓘(ℝ,E4)
      (fun q : outgoingComplementOpen x d => q.val.val) q) := by
  have houterSmooth := contMDiff_subtype_val (I := 𝓘(ℝ,E4)) (U := capAttachmentBall x d) (n := ∞)
  have hinnerSmooth := contMDiff_subtype_val (I := 𝓡 4) (U := outgoingComplementOpen x d) (n := ∞)
  have houter := (houterSmooth q.val).mdifferentiableAt (by simp)
  have hinner := (hinnerSmooth q).mdifferentiableAt (by simp)
  change Injective (mfderiv (𝓡 4) 𝓘(ℝ,E4)
    ((Subtype.val : capAttachmentBall x d → E4) ∘
      (Subtype.val : outgoingComplementOpen x d → capAttachmentBall x d)) q)
  rw [mfderiv_comp q houter hinner]
  exact ((Manifold.IsSmoothEmbedding.of_opens (I := 𝓘(ℝ,E4)) (n := ∞)
    (capAttachmentBall x d)).isImmersion.mfderiv_injective (by simp) q.val).comp
    ((Manifold.IsSmoothEmbedding.of_opens (I := 𝓡 4) (n := ∞)
      (outgoingComplementOpen x d)).isImmersion.mfderiv_injective (by simp) q)

theorem actualOutgoingClosedBallPoint_derivative_injective (q : outgoingComplementOpen x d) :
    Injective (mfderiv (𝓡 4) (𝓡∂ 4) (actualOutgoingClosedBallPoint x d) q) := by
  have hchain := mfderiv_comp q
    ((actualBallSubtype_contMDiff _).mdifferentiableAt (by simp))
    ((actualOutgoingClosedBallPoint_smooth x d q).mdifferentiableAt (by simp))
  have hinj := actualOutgoingAmbientPoint_derivative_injective x d q
  change Injective (mfderiv (𝓡 4) 𝓘(ℝ,E4)
    ((Subtype.val : ClosedBall4 → E4) ∘ actualOutgoingClosedBallPoint x d) q) at hinj
  rw [hchain] at hinj
  exact Function.Injective.of_comp hinj

variable (n : ℕ) (hn : 0 < n)

variable (g : ∀ z : CapFilledCarrier x d n,
  E4 →L[ℝ] E4 →L[ℝ] ℝ)

def actualOutgoingMetricTensor (q : outgoingComplementOpen x d) :
    TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
  smoothTensorPullback (𝓡 4) (𝓡∂ 4) (actualOutgoingClosedBallPoint x d)
    (capDownstairsMetric x d n hn g) q

theorem actualOutgoingMetricTensor_apply (q : outgoingComplementOpen x d)
    (u v : TangentSpace (𝓡 4) q) :
    actualOutgoingMetricTensor x d n hn g q u v =
      capDownstairsMetric x d n hn g (actualOutgoingClosedBallPoint x d q)
        (mfderiv (𝓡 4) (𝓡∂ 4) (actualOutgoingClosedBallPoint x d) q u)
        (mfderiv (𝓡 4) (𝓡∂ 4) (actualOutgoingClosedBallPoint x d) q v) := rfl

theorem actualOutgoingMetricTensor_symmetric
    (hs : ∀ z : CapFilledCarrier x d n, ∀ u v, g z u v = g z v u)
    (q : outgoingComplementOpen x d) (u v : TangentSpace (𝓡 4) q) :
    actualOutgoingMetricTensor x d n hn g q u v =
      actualOutgoingMetricTensor x d n hn g q v u :=
  capDownstairsMetric_symmetric x d n hn g hs _ _ _

theorem actualOutgoingMetricTensor_positive
    (hp : ∀ z : CapFilledCarrier x d n, ∀ u, u ≠ 0 → 0 < g z u u)
    (q : outgoingComplementOpen x d) (u : TangentSpace (𝓡 4) q) (hu : u ≠ 0) :
    0 < actualOutgoingMetricTensor x d n hn g q u u := by
  apply capDownstairsMetric_positive x d n hn g hp _
    (actualOutgoingClosedBallPoint_offAxis x d q)
  intro he
  exact hu ((actualOutgoingClosedBallPoint_derivative_injective x d q)
    (he.trans (map_zero _).symm))

variable
  (hdeck : letI := capFilledChartedSpace x d n hn
    ∀ z : CapFilledCarrier x d n, ∀ u v : TangentSpace (𝓡∂ 4) z,
    g (capFilledPositiveDeck x d n z)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z u)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z v) = g z u v)
  (hq : letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiff (𝓡∂ 4).tangent 𝓘(ℝ,ℝ) ∞
    (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n) => g z.proj z.2 z.2))

include hdeck hq in
theorem actualOutgoingMetricTensor_quadratic_smooth :
    ContMDiff (𝓡 4).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 4) (outgoingComplementOpen x d) =>
        actualOutgoingMetricTensor x d n hn g z.proj z.2 z.2) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  have ht := (actualOutgoingClosedBallPoint_smooth x d).contMDiff_tangentMap (m := ∞) (by simp)
  exact (capDownstairsMetric_quadratic_smooth x d n hn g hdeck hq).comp_contMDiff ht
    (fun z => actualOutgoingClosedBallPoint_offAxis x d z.proj)

def actualOutgoingSmoothMetric
    (hs : ∀ z : CapFilledCarrier x d n, ∀ u v, g z u v = g z v u)
    (hp : ∀ z : CapFilledCarrier x d n, ∀ u, u ≠ 0 → 0 < g z u u) :
    SmoothMetric (n := 4) (outgoingComplementOpen x d) where
  tensor := actualOutgoingMetricTensor x d n hn g
  symmetric := actualOutgoingMetricTensor_symmetric x d n hn g hs
  positive := actualOutgoingMetricTensor_positive x d n hn g hp
  coefficients_smooth a i j := by
    have hc (v : Model 4) :=
      ((actualOutgoingMetricTensor_quadratic_smooth x d n hn g hdeck hq).comp_contMDiffOn
        (chartVector_smooth a v)).contDiffOn
    have h := (((hc (EuclideanSpace.basisFun (Fin 4) ℝ i + EuclideanSpace.basisFun (Fin 4) ℝ j)).sub
      (hc (EuclideanSpace.basisFun (Fin 4) ℝ i))).sub
      (hc (EuclideanSpace.basisFun (Fin 4) ℝ j))).div_const 2
    apply h.congr
    intro z hz
    simp only [Function.comp_apply,chartFrame,map_add,add_apply]
    rw [actualOutgoingMetricTensor_symmetric x d n hn g hs _
      (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm z
        ((NormedSpace.fromTangentSpace z).symm (EuclideanSpace.basisFun (Fin 4) ℝ j)))
      (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm z
        ((NormedSpace.fromTangentSpace z).symm (EuclideanSpace.basisFun (Fin 4) ℝ i)))]
    ring

#print axioms actualOutgoingClosedBallPoint_derivative_injective
#print axioms actualOutgoingMetricTensor_positive
#print axioms actualOutgoingSmoothMetric
end KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
