import KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionOrbits001
import KnotHolonomy.ContractRevision20261109.SourceActualCapEvenlyCovered
import KnotHolonomy.ContractRevision20261109.SourceSmoothTensorPullback

/-!
Descend the SAME filled-cap invariant tensor through the literal covering
projection.  The actual inverse tangent derivative is used in BOTH slots.
The actual finite-fiber orbit theorem proves independence of the sheet.

The resulting field is a metric only away from the actual divisor.  Its
full uniformizing tensor is the original smooth filled-cap tensor g;
no differentiability of the branched base projection at the axis is used.
The original g/measure/matching tuple will be extended by the caller,
without selecting a second metric or adding a SOURCE assumption.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover
open SourceActualCapPositiveDeck SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapFilledDeckSmooth SourceCapFullDiskTransition
open SourceCapFilledDeckPeriod SourceCapPuncturedProjection SourceActualCapEvenlyCovered
open SourceActualCapProjectionOrbits001 SourceSmoothTensorPullback

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def capProjectionTangentEquiv (e : CapCyclicComplementCover x d n) :
    E4 ≃L[ℝ] E4 := by
  letI := capFilledChartedSpace x d n hn
  let D : E4 →L[ℝ] E4 :=
    mfderiv (𝓡∂ 4) (𝓡∂ 4) (capBranchedProjection x d n) (capCoverInclusion x d n e)
  have hD : Bijective D := capBranchedProjection_derivative_bijective_cover x d n hn e
  exact ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr hD.1) (LinearMap.range_eq_top.mpr hD.2)

theorem capProjectionTangentEquiv_apply (e : CapCyclicComplementCover x d n)
    (u : E4) :
    letI := capFilledChartedSpace x d n hn
    capProjectionTangentEquiv x d n hn e u =
      mfderiv (𝓡∂ 4) (𝓡∂ 4) (capBranchedProjection x d n) (capCoverInclusion x d n e) u := by
  letI := capFilledChartedSpace x d n hn
  rfl

variable (g : ∀ z : CapFilledCarrier x d n,
  E4 →L[ℝ] E4 →L[ℝ] ℝ)

def capProjectionPushedMetric (e : CapCyclicComplementCover x d n) :
    E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  let D := (capProjectionTangentEquiv x d n hn e).symm.toContinuousLinearMap
  (D.precomp ℝ).comp ((g (capCoverInclusion x d n e)).comp D)

theorem capProjectionPushedMetric_apply (e : CapCyclicComplementCover x d n)
    (u v : E4) :
    capProjectionPushedMetric x d n hn g e u v =
      g (capCoverInclusion x d n e)
        ((capProjectionTangentEquiv x d n hn e).symm u)
        ((capProjectionTangentEquiv x d n hn e).symm v) := rfl

theorem capProjectionPushedMetric_pullback (e : CapCyclicComplementCover x d n)
    (u v : E4) :
    letI := capFilledChartedSpace x d n hn
    capProjectionPushedMetric x d n hn g e
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capBranchedProjection x d n) (capCoverInclusion x d n e) u)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capBranchedProjection x d n) (capCoverInclusion x d n e) v) =
      g (capCoverInclusion x d n e) u v := by
  letI := capFilledChartedSpace x d n hn
  change g (capCoverInclusion x d n e)
    ((capProjectionTangentEquiv x d n hn e).symm (capProjectionTangentEquiv x d n hn e u))
    ((capProjectionTangentEquiv x d n hn e).symm (capProjectionTangentEquiv x d n hn e v)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]

variable (hdeck : letI := capFilledChartedSpace x d n hn
  ∀ z : CapFilledCarrier x d n, ∀ u v : TangentSpace (𝓡∂ 4) z,
  g (capFilledPositiveDeck x d n z)
    (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z u)
    (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z v) = g z u v)

include hdeck in
theorem capMetric_deck_iterate (k : ℕ) (z : CapFilledCarrier x d n)
    (u v : E4) :
    letI := capFilledChartedSpace x d n hn
    g ((capFilledPositiveDeck x d n)^[k] z)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) ((capFilledPositiveDeck x d n)^[k]) z u)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) ((capFilledPositiveDeck x d n)^[k]) z v) = g z u v := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  induction k with
  | zero => simp only [Function.iterate_zero,mfderiv_id,ContinuousLinearMap.id_apply,id_eq]
  | succ k ih =>
      have he : (capFilledPositiveDeck x d n)^[k+1] =
          capFilledPositiveDeck x d n ∘ (capFilledPositiveDeck x d n)^[k] :=
        funext (Function.iterate_succ_apply' (capFilledPositiveDeck x d n) k)
      rw [he,mfderiv_comp z
        ((capFilledPositiveDeck_smooth x d n hn).mdifferentiable (by simp) _)
        ((capFilledPositiveDeck_iterate_smooth x d n hn k).mdifferentiable (by simp) z)]
      change g (capFilledPositiveDeck x d n ((capFilledPositiveDeck x d n)^[k] z))
        (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) _
          (mfderiv (𝓡∂ 4) (𝓡∂ 4) ((capFilledPositiveDeck x d n)^[k]) z u))
        (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) _
          (mfderiv (𝓡∂ 4) (𝓡∂ 4) ((capFilledPositiveDeck x d n)^[k]) z v)) = _
      exact (hdeck _ _ _).trans ih

theorem capProjection_deck_iterate_tangent (e : CapCyclicComplementCover x d n) (k : ℕ) :
    letI := capFilledChartedSpace x d n hn
    (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capBranchedProjection x d n)
      ((capFilledPositiveDeck x d n)^[k] (capCoverInclusion x d n e))).comp
        (mfderiv (𝓡∂ 4) (𝓡∂ 4) ((capFilledPositiveDeck x d n)^[k])
          (capCoverInclusion x d n e)) =
      mfderiv (𝓡∂ 4) (𝓡∂ 4) (capBranchedProjection x d n) (capCoverInclusion x d n e) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  have hπ : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) (capBranchedProjection x d n)
      ((capFilledPositiveDeck x d n)^[k] (capCoverInclusion x d n e)) := by
    rw [capFilledPositiveDeck_iterate_cover]
    exact (capBranchedProjection_smoothAt_cover x d n hn _).mdifferentiableAt (by simp)
  have hD := (capFilledPositiveDeck_iterate_smooth x d n hn k).mdifferentiable (by simp)
  have he : capBranchedProjection x d n ∘ (capFilledPositiveDeck x d n)^[k] =
      capBranchedProjection x d n :=
    funext (fun z => capFilledPositiveDeck_iterate_projection x d n z k)
  rw [← mfderiv_comp _ hπ (hD _),he]

include hdeck in
theorem capProjectionPushedMetric_deck_iterate (e : CapCyclicComplementCover x d n) (k : ℕ) :
    capProjectionPushedMetric x d n hn g ((capPositiveDeck x d n)^[k] e) =
      capProjectionPushedMetric x d n hn g e := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let a := capCoverInclusion x d n e
  let f := (capPositiveDeck x d n)^[k] e
  let b := capCoverInclusion x d n f
  let D := mfderiv (𝓡∂ 4) (𝓡∂ 4) ((capFilledPositiveDeck x d n)^[k]) a
  have hb : (capFilledPositiveDeck x d n)^[k] a = b :=
    capFilledPositiveDeck_iterate_cover x d n e k
  have hchain := capProjection_deck_iterate_tangent x d n hn e k
  rw [hb] at hchain
  have hinv (v : E4) :
      D ((capProjectionTangentEquiv x d n hn e).symm v) =
        (capProjectionTangentEquiv x d n hn f).symm v := by
    apply (capProjectionTangentEquiv x d n hn f).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    have h := congrArg (fun L => L ((capProjectionTangentEquiv x d n hn e).symm v)) hchain
    change capProjectionTangentEquiv x d n hn f
      (D ((capProjectionTangentEquiv x d n hn e).symm v)) =
        capProjectionTangentEquiv x d n hn e ((capProjectionTangentEquiv x d n hn e).symm v) at h
    exact h.trans ((capProjectionTangentEquiv x d n hn e).apply_symm_apply v)
  ext u v
  change g b ((capProjectionTangentEquiv x d n hn f).symm u)
    ((capProjectionTangentEquiv x d n hn f).symm v) =
      g a ((capProjectionTangentEquiv x d n hn e).symm u)
        ((capProjectionTangentEquiv x d n hn e).symm v)
  rw [← hinv u,← hinv v,← hb]
  exact capMetric_deck_iterate x d n hn g hdeck k a _ _

include hdeck in
theorem capProjectionPushedMetric_same_fiber (e f : CapCyclicComplementCover x d n)
    (hef : capCyclicCoverProjection x d n e = capCyclicCoverProjection x d n f) :
    capProjectionPushedMetric x d n hn g e = capProjectionPushedMetric x d n hn g f := by
  obtain ⟨k,_hk,hk⟩ := capCyclic_same_fiber_positive_orbit x d n hn e f hef
  have h := capProjectionPushedMetric_deck_iterate x d n hn g hdeck e k
  rw [hk] at h
  exact h.symm

def capDownstairsPreferredLift (y : SourceCapComplement x d) : CapCyclicComplementCover x d n :=
  (capCyclicCoverProjection_surjective x d n y).choose

theorem capDownstairsPreferredLift_projection (y : SourceCapComplement x d) :
    capCyclicCoverProjection x d n (capDownstairsPreferredLift x d n y) = y :=
  (capCyclicCoverProjection_surjective x d n y).choose_spec

def capDownstairsMetric (y : ClosedBall4) :
    E4 →L[ℝ] E4 →L[ℝ] ℝ := by
  classical
  exact if h : y.val ∉ sourceCapDivisor x d then
    capProjectionPushedMetric x d n hn g (capDownstairsPreferredLift x d n ⟨y,h⟩)
  else 0

include hdeck in
theorem capDownstairsMetric_readback (e : CapCyclicComplementCover x d n) :
    capDownstairsMetric x d n hn g (capCyclicCoverProjection x d n e).val =
      capProjectionPushedMetric x d n hn g e := by
  rw [capDownstairsMetric,dif_pos (capCyclicCoverProjection x d n e).property]
  apply capProjectionPushedMetric_same_fiber x d n hn g hdeck
  exact capDownstairsPreferredLift_projection x d n _

include hdeck in
theorem capDownstairsMetric_actual_pullback (e : CapCyclicComplementCover x d n)
    (u v : E4) :
    letI := capFilledChartedSpace x d n hn
    capDownstairsMetric x d n hn g (capBranchedProjection x d n (capCoverInclusion x d n e))
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capBranchedProjection x d n) (capCoverInclusion x d n e) u)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capBranchedProjection x d n) (capCoverInclusion x d n e) v) =
      g (capCoverInclusion x d n e) u v := by
  letI := capFilledChartedSpace x d n hn
  rw [capBranchedProjection_cover,capDownstairsMetric_readback x d n hn g hdeck e]
  exact capProjectionPushedMetric_pullback x d n hn g e u v

theorem capDownstairsMetric_symmetric
    (hs : ∀ z : CapFilledCarrier x d n, ∀ u v, g z u v = g z v u)
    (y : ClosedBall4) (u v : E4) :
    capDownstairsMetric x d n hn g y u v = capDownstairsMetric x d n hn g y v u := by
  classical
  by_cases hy : y.val ∉ sourceCapDivisor x d
  · rw [capDownstairsMetric,dif_pos hy]
    exact hs _ _ _
  · rw [capDownstairsMetric,dif_neg hy]
    rfl

theorem capDownstairsMetric_positive
    (hp : ∀ z : CapFilledCarrier x d n, ∀ u, u ≠ 0 → 0 < g z u u)
    (y : ClosedBall4) (hy : y.val ∉ sourceCapDivisor x d)
    (u : E4) (hu : u ≠ 0) :
    0 < capDownstairsMetric x d n hn g y u u := by
  rw [capDownstairsMetric,dif_pos hy,capProjectionPushedMetric_apply]
  apply hp
  intro hzero
  exact hu ((capProjectionTangentEquiv x d n hn (capDownstairsPreferredLift x d n ⟨y,hy⟩)).symm.injective
    (hzero.trans (map_zero _).symm))

#print axioms capProjectionPushedMetric_same_fiber
#print axioms capDownstairsMetric_actual_pullback
#print axioms capDownstairsMetric_symmetric
#print axioms capDownstairsMetric_positive
end KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
