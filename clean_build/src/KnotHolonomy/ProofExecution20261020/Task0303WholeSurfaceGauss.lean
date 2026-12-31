import KnotHolonomy.ProofExecution20261020.Task0303ActualPairing
import KnotHolonomy.ProofExecution20261020.Task0303TorusFirstConcat

/-! The actual whole-surface Gauss map and its entire loop-map factorization.
The first point is pushed at raw negative time; the second is the base point.
Joint continuity and whole-surface separation supply normalization internally. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
open CategoryTheory Set Topology
open scoped Manifold ContDiff

namespace KnotHolonomy.ProofExecution20261020.Task0303WholeSurfaceGauss
open KnotHolonomy.ProofContracts20261013.Classical
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open TargetLinkingGaussMap TargetSeifertPairing
open Task0303ActualPairing Task0303TorusFirstConcat

variable (m : ℕ) (hm : 0 < m)

private def wholeSurfaceDifference (eps : ℝ) :
    C(PositiveCarrier m hm × PositiveCarrier m hm, TargetLinkingGaussMap.E3) where
  toFun q := r3ToE3 (q.2 : Space) - r3ToE3 (rawNormalOffset m hm (-eps) q.1)
  continuous_toFun := by
    let : ChartedSpace NativeHalfSpace (PositiveCarrier m hm) := positiveChartedSpace m hm
    let : IsManifold (𝓡∂ 2) ∞ (PositiveCarrier m hm) := positive_isManifold m hm
    have hy : Continuous (fun q : PositiveCarrier m hm × PositiveCarrier m hm =>
        (q.2 : Space)) :=
      (positiveInclusion_contMDiff m hm).continuous.comp continuous_snd
    have hx : Continuous (fun q : PositiveCarrier m hm × PositiveCarrier m hm =>
        rawNormalOffset m hm (-eps) q.1) :=
      (rawNormalOffset_contMDiff m hm (-eps)).continuous.comp continuous_fst
    exact (r3ToE3.continuous.comp hy).sub (r3ToE3.continuous.comp hx)

private theorem wholeSurfaceDifference_ne_zero (eps : ℝ)
    (heps : eps ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (q : PositiveCarrier m hm × PositiveCarrier m hm) :
    wholeSurfaceDifference m hm eps q ≠ 0 := by
  intro hzero
  change r3ToE3 (q.2 : Space) - r3ToE3 (rawNormalOffset m hm (-eps) q.1) = 0 at hzero
  have heq : r3ToE3 (q.2 : Space) = r3ToE3 (rawNormalOffset m hm (-eps) q.1) :=
    sub_eq_zero.mp hzero
  have hraw := r3ToE3_injective heq
  have hn := TargetPushOffSeparation.rawNormalOffset_small_not_mem m hm (-eps)
    (by simpa only [abs_neg, abs_of_pos heps.1] using heps.2)
    (neg_ne_zero.mpr (ne_of_gt heps.1)) q.1
  apply hn
  rw [← hraw]
  exact q.2.property

/-- The actual normalized difference on the whole ordered surface product. -/
def wholeSurfaceGaussMap (eps : ℝ)
    (heps : eps ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) :
    C(PositiveCarrier m hm × PositiveCarrier m hm, Sphere2) :=
  normalizeToSphere2 (wholeSurfaceDifference m hm eps)
    (wholeSurfaceDifference m hm eps).continuous
    (wholeSurfaceDifference_ne_zero m hm eps heps)

/-- Every original loop Gauss map is this whole-surface map on its literal pair. -/
theorem actualLoopGaussMap_eq_wholeSurface_comp
    {a b : PositiveCarrier m hm} (alpha : Path a a) (beta : Path b b)
    (eps : ℝ) (heps : eps ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) :
    actualLoopGaussMap m hm alpha beta eps heps =
      (wholeSurfaceGaussMap m hm eps heps).comp (loopPairMap alpha beta) := by
  apply ContinuousMap.ext
  intro q
  apply Subtype.ext
  rfl

end KnotHolonomy.ProofExecution20261020.Task0303WholeSurfaceGauss