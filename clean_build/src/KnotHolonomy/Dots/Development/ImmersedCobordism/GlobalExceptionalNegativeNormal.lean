import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalExceptionalFrameChart

/-! # Actual negative transverse exceptional normal data in the global manifold

The derivatives below are of the actual global sphere maps in an actual compatible
global chart. The chart is the canonical base-first south chart followed only by
a constant translation. This is a geometric transverse-frame result, with no
abstract Euler-class or global homological intersection identification asserted.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem globalExceptionalSouthCoordinates_fderiv (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    fderiv ℝ (globalExceptionalSouthCoordinates d y) 0 =
      complexFour.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ ℂ ℂ) := by
  rw [(globalExceptionalSouthCoordinates_eventuallyEq d y).fderiv_eq]
  exact ((complexFour.hasFDerivAt.comp (0 : ℂ) (ContinuousLinearMap.inl ℝ ℂ ℂ).hasFDerivAt).const_add
    (complexFour (1, 0))).fderiv

theorem globalPerturbedSouthCoordinates_fderiv (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) :
    fderiv ℝ (globalPerturbedSouthCoordinates d y ε hε) 0 =
      complexFour.toContinuousLinearMap.comp (exceptionalPerturbationDifferential ε) := by
  rw [(globalPerturbedSouthCoordinates_eventuallyEq d y ε hε).fderiv_eq]
  exact ((complexFour.hasFDerivAt.comp (0 : ℂ) (exceptionalPerturbation_south_chart_hasFDerivAt ε)).const_add
    (complexFour (1, 0))).fderiv

/-- Sum of the actual two tangent maps in the actual global extended chart. -/
def globalExceptionalTangentSum (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) : (ℂ × ℂ) →L[ℝ] E4 :=
  (fderiv ℝ (globalExceptionalSouthCoordinates d y) 0).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
    (fderiv ℝ (globalPerturbedSouthCoordinates d y ε hε) 0).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)

theorem globalExceptionalTangentSum_eq (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) :
    globalExceptionalTangentSum d y ε hε = complexFour.toContinuousLinearMap.comp (exceptionalTangentSum ε) := by
  rw [globalExceptionalTangentSum, globalExceptionalSouthCoordinates_fderiv, globalPerturbedSouthCoordinates_fderiv]
  apply ContinuousLinearMap.ext
  intro v
  change complexFour ((ContinuousLinearMap.inl ℝ ℂ ℂ) v.1) + complexFour (exceptionalPerturbationDifferential ε v.2) =
    complexFour ((ContinuousLinearMap.inl ℝ ℂ ℂ) v.1 + exceptionalPerturbationDifferential ε v.2)
  exact (map_add complexFour _ _).symm

/-- Actual transversality: the two tangent planes span the actual global four-dimensional chart. -/
theorem globalExceptionalTangentSum_bijective (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) (hε0 : ε ≠ 0) :
    Bijective (globalExceptionalTangentSum d y ε hε) := by
  rw [globalExceptionalTangentSum_eq]
  exact complexFour.bijective.comp (exceptionalTangentSum_bijective ε hε0)

/-- Surface-first/exceptional-second determinant of actual global derivatives in the canonical oriented chart. -/
def globalExceptionalIntersectionFrame (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) : ℝ :=
  ambientFrameDet ![
    (fderiv ℝ (globalPerturbedSouthCoordinates d y ε hε) 0) 1,
    (fderiv ℝ (globalPerturbedSouthCoordinates d y ε hε) 0) Complex.I,
    (fderiv ℝ (globalExceptionalSouthCoordinates d y) 0) 1,
    (fderiv ℝ (globalExceptionalSouthCoordinates d y) 0) Complex.I]

theorem globalExceptionalIntersectionFrame_det (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) :
    globalExceptionalIntersectionFrame d y ε hε = -(ε ^ 2) := by
  rw [globalExceptionalIntersectionFrame, globalPerturbedSouthCoordinates_fderiv, globalExceptionalSouthCoordinates_fderiv]
  convert exceptionalPerturbation_frame_det ε using 1
  congr 1
  funext i
  fin_cases i <;> rfl

theorem globalExceptionalIntersectionFrame_negative (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) (hε0 : ε ≠ 0) :
    globalExceptionalIntersectionFrame d y ε hε < 0 := by
  rw [globalExceptionalIntersectionFrame_det]
  exact neg_neg_of_pos (sq_pos_of_ne_zero hε0)

/-- Every actual exceptional sphere has a genuinely embedded small perturbation with one negative transverse global intersection. -/
theorem exists_global_negative_exceptional_perturbation (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ∃ ε : ℝ, ∃ hε : |ε| < (disjointDoublePointSites d y).radius,
      0 < ε ∧ IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ (globalExceptionalMap d y) ∧
      IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ (globalExceptionalPerturbation d y ε hε) ∧
      range (globalExceptionalPerturbation d y ε hε) ∩ range (globalExceptionalMap d y) =
        {globalExceptionalMap d y (southSphere 0)} ∧
      Bijective (globalExceptionalTangentSum d y ε hε) ∧ globalExceptionalIntersectionFrame d y ε hε < 0 := by
  let ε := (disjointDoublePointSites d y).radius / 2
  have hp : 0 < ε := half_pos (disjointDoublePointSites d y).radius_pos
  have hr : |ε| < (disjointDoublePointSites d y).radius := by
    rw [abs_of_pos hp]
    exact half_lt_self (disjointDoublePointSites d y).radius_pos
  exact ⟨ε, hr, hp, globalExceptionalMap_isSmoothEmbedding d y,
    globalExceptionalPerturbation_isSmoothEmbedding d y ε hr,
    globalExceptionalPerturbation_inter_exceptional d y ε hr hp.ne',
    globalExceptionalTangentSum_bijective d y ε hr hp.ne',
    globalExceptionalIntersectionFrame_negative d y ε hr hp.ne'⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism
