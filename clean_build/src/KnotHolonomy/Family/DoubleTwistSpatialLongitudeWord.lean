import KnotHolonomy.Family.DoubleTwistParallelFraming
import Mathlib.Topology.Subpath
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Actual based spatial parallel for the fixed positive double-twist family

This module works with the literal parallel and fixed access of
DoubleTwistBoundaryLongitudeTrace. Its loop is a real path in SpatialComplement,
not a formal word. The exact four-cut word and unconditional preferred/eigenphase
consumers remain a connected production obligation until proved here.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped unitInterval

namespace KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistComplementCover DoubleTwistCutOrientation
open DoubleTwistBoundaryLongitudeTrace DoubleTwistParallelFraming
open DoubleTwistComplementPushout DoubleTwistPresentationComparison
open DoubleTwistPieceData DoubleTwistEmbedding DoubleTwistCutMeridians
open DoubleTwistIntervals DoubleTwistPieceEvaluations DoubleTwistPieceSeparation
open KnotHolonomy.Topology.CircleFundamentalGroup
open DoubleTwistUntwistedFactorGeometry (LeftFactor RightFactor LeftPlanarFactor RightPlanarFactor
  leftUntwistHomeomorph rightUntwistHomeomorph)

/-- A genuine positive radius satisfying the already proved whole-tube bound. -/
def actualParallelRadius (m : ℕ) : ℝ := parallelRadiusBound m / 2

theorem actualParallelRadius_pos (m : ℕ) : 0 < actualParallelRadius m :=
  half_pos (parallelRadiusBound_pos m)

theorem actualParallelRadius_le (m : ℕ) : actualParallelRadius m ≤ parallelRadiusBound m := by
  unfold actualParallelRadius
  linarith [parallelRadiusBound_pos m]

/-- The literal positive source turn, starting at the fixed original cut source j0. -/
def actualSpatialSourceLoop (m : ℕ) : Path (cutSource m 0) (cutSource m 0) :=
  (positiveLoop.map (diagramSourceRotation m).continuous).cast
    (diagramSourceRotation_base m).symm (diagramSourceRotation_base m).symm

theorem actualSpatialSourceLoop_apply (m : ℕ) (t : unitInterval) :
    actualSpatialSourceLoop m t = cutSource m 0 * Circle.exp (2 * Real.pi * (t : ℝ)) := rfl

theorem actualSpatialSourceLoop_class (m : ℕ) :
    FundamentalGroup.fromPath ⟦actualSpatialSourceLoop m⟧ = diagramSourceClass m := by
  unfold diagramSourceClass
  rw [FundamentalGroup.mapOfEq_apply]
  rfl

/-- The full actual offset loop; membership in the actual complement uses the global tube theorem. -/
def actualSpatialParallelLoop (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ parallelRadiusBound m) :
    Path (diagramParallelMap m δ hδ hmax (cutSource m 0))
      (diagramParallelMap m δ hδ hmax (cutSource m 0)) :=
  (actualSpatialSourceLoop m).map (diagramParallelMap m δ hδ hmax).continuous

theorem actualSpatialParallelLoop_coordinates (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ parallelRadiusBound m) (t : unitInterval) :
    (actualSpatialParallelLoop m δ hδ hmax t : Space) =
      rawParallel m δ (cutSource m 0 * Circle.exp (2 * Real.pi * (t : ℝ))) := rfl

theorem actualSpatialParallelLoop_class (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ parallelRadiusBound m) :
    FundamentalGroup.fromPath ⟦actualSpatialParallelLoop m δ hδ hmax⟧ =
      FundamentalGroup.map (diagramParallelMap m δ hδ hmax) (cutSource m 0) (diagramSourceClass m) := by
  rw [← actualSpatialSourceLoop_class m]
  rfl

/-- Actual fixed whisker, complete positive parallel, then the same whisker in reverse. -/
def actualBasedSpatialParallelLoop (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ parallelRadiusBound m) : Path (coverBasePoint m) (coverBasePoint m) :=
  (diagramSpatialAccess m δ hδ hmax).trans
    ((actualSpatialParallelLoop m δ hδ hmax).trans (diagramSpatialAccess m δ hδ hmax).symm)

theorem actualBasedSpatialParallelLoop_endpoints (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ parallelRadiusBound m) :
    actualBasedSpatialParallelLoop m δ hδ hmax 0 = coverBasePoint m ∧
      actualBasedSpatialParallelLoop m δ hδ hmax 1 = coverBasePoint m :=
  ⟨Path.source _, Path.target _⟩

/-- Exact identification with the fixed spatial class, retaining the actual based access. -/
theorem diagramSpatialClass_eq_actualBasedLoop (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ parallelRadiusBound m) :
    diagramSpatialClass m δ hδ hmax =
      FundamentalGroup.fromPath ⟦actualBasedSpatialParallelLoop m δ hδ hmax⟧ := by
  unfold diagramSpatialClass
  rw [← actualSpatialParallelLoop_class m δ hδ hmax]
  rfl

/-- The word receiver is applied to the actual based loop, not to an arbitrary formal path. -/
def actualSpatialCutLoopClass (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ parallelRadiusBound m) : CutPresented m :=
  spatialPi1EquivCutPresented m (FundamentalGroup.fromPath ⟦actualBasedSpatialParallelLoop m δ hδ hmax⟧)

theorem actualSpatialCutLoopClass_eq_fixed (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ parallelRadiusBound m) :
    actualSpatialCutLoopClass m δ hδ hmax =
      spatialPi1EquivCutPresented m (diagramSpatialClass m δ hδ hmax) := by
  rw [diagramSpatialClass_eq_actualBasedLoop]
  rfl

theorem actualSpatialCutLoopClass_radius_independent (m : ℕ) (δ δ' : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m)
    (hδ' : 0 < δ') (hmax' : δ' ≤ parallelRadiusBound m) :
    actualSpatialCutLoopClass m δ hδ hmax = actualSpatialCutLoopClass m δ' hδ' hmax' := by
  rw [actualSpatialCutLoopClass_eq_fixed, actualSpatialCutLoopClass_eq_fixed,
    diagramSpatialClass_radius_independent m δ δ' hδ hmax hδ' hmax']


/-- Ordered actual source clocks, with the last source event in the next period. -/
def spatialCutCycleClock (m : ℕ) : Fin 5 → ℝ :=
  ![cutClock m 0, cutClock m 1, cutClock m 2, cutClock m 3, period m + cutClock m 0]

theorem spatialCutCycleClock_castSucc (m : ℕ) (j : Fin 4) :
    spatialCutCycleClock m j.castSucc = cutClock m j := by
  fin_cases j <;> rfl

theorem spatialCutCycleClock_strictMono (m : ℕ) : StrictMono (spatialCutCycleClock m) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at hij <;>
    dsimp [spatialCutCycleClock, cutClock, period] <;> linarith [width_ge_two m]

/-- Exact positive traversal times of every cut event, including the closed seam. -/
def spatialCutCycleTime (m : ℕ) (j : Fin 5) : ℝ :=
  (spatialCutCycleClock m j - spatialCutCycleClock m 0) / period m

theorem spatialCutCycleTime_mem (m : ℕ) (j : Fin 5) : spatialCutCycleTime m j ∈ Icc (0 : ℝ) 1 := by
  have hp := period_pos m
  have hlo := (spatialCutCycleClock_strictMono m).monotone (Fin.zero_le j)
  have hhi := (spatialCutCycleClock_strictMono m).monotone (show j ≤ (4 : Fin 5) from Fin.le_last j)
  have hspan : spatialCutCycleClock m 4 - spatialCutCycleClock m 0 = period m := by
    dsimp [spatialCutCycleClock]
    ring
  constructor
  · exact div_nonneg (sub_nonneg.mpr hlo) hp.le
  · apply (div_le_iff₀ hp).mpr
    change spatialCutCycleClock m j - spatialCutCycleClock m 0 ≤ 1 * period m
    linarith

theorem spatialCutCycleTime_zero (m : ℕ) : spatialCutCycleTime m 0 = 0 := by
  simp [spatialCutCycleTime]

theorem spatialCutCycleTime_last (m : ℕ) : spatialCutCycleTime m 4 = 1 := by
  simp [spatialCutCycleTime, spatialCutCycleClock, ne_of_gt (period_pos m)]

def spatialCutCycleParameter (m : ℕ) (j : Fin 5) : unitInterval :=
  ⟨spatialCutCycleTime m j, spatialCutCycleTime_mem m j⟩

theorem actualSpatialSourceLoop_lifted_clock (m : ℕ) (t : unitInterval) :
    actualSpatialSourceLoop m t =
      Circle.exp (2 * Real.pi / period m * (cutClock m 0 + period m * (t : ℝ))) := by
  rw [actualSpatialSourceLoop_apply, cutSource]
  calc
    Circle.exp (2 * Real.pi / period m * cutClock m 0) * Circle.exp (2 * Real.pi * (t : ℝ)) =
        Circle.exp (2 * Real.pi / period m * cutClock m 0 + 2 * Real.pi * (t : ℝ)) :=
      (Circle.exp_add _ _).symm
    _ = _ := by
      congr 1
      field_simp [ne_of_gt (period_pos m)]

/-- Every endpoint of the decomposition is the actual fixed original cut source. -/
theorem actualSpatialSourceLoop_cut_event (m : ℕ) (j : Fin 4) :
    actualSpatialSourceLoop m (spatialCutCycleParameter m j.castSucc) = cutSource m j := by
  rw [actualSpatialSourceLoop_lifted_clock, cutSource]
  have hclock : cutClock m 0 + period m * (spatialCutCycleParameter m j.castSucc : ℝ) = cutClock m j := by
    change cutClock m 0 + period m * spatialCutCycleTime m j.castSucc = cutClock m j
    unfold spatialCutCycleTime
    rw [spatialCutCycleClock_castSucc]
    change cutClock m 0 + period m * ((cutClock m j - cutClock m 0) / period m) = cutClock m j
    field_simp [ne_of_gt (period_pos m)]
    ring
  rw [hclock]

/-- The next-period clock closes at the same actual source; no arbitrary word seam is substituted. -/
theorem actualSpatialSourceLoop_closed_seam (m : ℕ) :
    actualSpatialSourceLoop m (spatialCutCycleParameter m 4) = cutSource m 0 := by
  have hlast : spatialCutCycleParameter m 4 = (1 : unitInterval) :=
    Subtype.ext (spatialCutCycleTime_last m)
  rw [hlast]
  exact Path.target _

theorem actualSpatialParallelLoop_cut_event (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ parallelRadiusBound m) (j : Fin 4) :
    (actualSpatialParallelLoop m δ hδ hmax (spatialCutCycleParameter m j.castSucc) : Space) =
      rawParallel m δ (cutSource m j) := by
  change rawParallel m δ (actualSpatialSourceLoop m (spatialCutCycleParameter m j.castSucc)) = _
  rw [actualSpatialSourceLoop_cut_event]


@[simp] theorem spatialCutCycleParameter_zero (m : ℕ) : spatialCutCycleParameter m 0 = (0 : unitInterval) :=
  Subtype.ext (spatialCutCycleTime_zero m)

@[simp] theorem spatialCutCycleParameter_last (m : ℕ) : spatialCutCycleParameter m 4 = (1 : unitInterval) :=
  Subtype.ext (spatialCutCycleTime_last m)

/-- Literal forward subpaths of the actual parallel, one for each consecutive pair of cuts. -/
def actualSpatialCutArc (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) (j : Fin 4) :
    Path (actualSpatialParallelLoop m δ hδ hmax (spatialCutCycleParameter m j.castSucc))
      (actualSpatialParallelLoop m δ hδ hmax (spatialCutCycleParameter m j.succ)) :=
  (actualSpatialParallelLoop m δ hδ hmax).subpath
    (spatialCutCycleParameter m j.castSucc) (spatialCutCycleParameter m j.succ)

/-- Concatenation of all four physical arcs, with only actual endpoint casts at the closed seam. -/
def actualFourCutParallelLoop (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    Path (diagramParallelMap m δ hδ hmax (cutSource m 0))
      (diagramParallelMap m δ hδ hmax (cutSource m 0)) :=
  (Path.concat
    (fun j : Fin 5 => actualSpatialParallelLoop m δ hδ hmax (spatialCutCycleParameter m j))
    (actualSpatialCutArc m δ hδ hmax)).cast
    (by rw [spatialCutCycleParameter_zero]; exact (Path.source _).symm)
    (by change _ = actualSpatialParallelLoop m δ hδ hmax (spatialCutCycleParameter m 4)
        rw [spatialCutCycleParameter_last]; exact (Path.target _).symm)

/-- This is a homotopy of actual complement paths, not equality of an assigned formal word. -/
theorem actualFourCutParallelLoop_homotopic (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ parallelRadiusBound m) :
    (actualFourCutParallelLoop m δ hδ hmax).Homotopic (actualSpatialParallelLoop m δ hδ hmax) := by
  let γ := actualSpatialParallelLoop m δ hδ hmax
  let τ := spatialCutCycleParameter m
  have h := Path.Homotopic.concat_subpath γ τ
  have hs : diagramParallelMap m δ hδ hmax (cutSource m 0) = γ (τ 0) := by
    change _ = actualSpatialParallelLoop m δ hδ hmax (spatialCutCycleParameter m 0)
    rw [spatialCutCycleParameter_zero]
    exact (Path.source _).symm
  have ht : diagramParallelMap m δ hδ hmax (cutSource m 0) = γ (τ 4) := by
    change _ = actualSpatialParallelLoop m δ hδ hmax (spatialCutCycleParameter m 4)
    rw [spatialCutCycleParameter_last]
    exact (Path.target _).symm
  have heq : (γ.subpath (τ 0) (τ 4)).cast hs ht = γ := by
    apply Path.ext
    funext t
    change γ (Icc.convexComb (τ 0) (τ 4) t) = γ t
    simp [τ]
  have hh : ((Path.concat (γ ∘ τ) (fun k => γ.subpath (τ k.castSucc) (τ k.succ))).cast hs ht).Homotopic
      ((γ.subpath (τ 0) (τ 4)).cast hs ht) := h.pathCast hs ht
  rw [heq] at hh
  exact hh

/-- Exact based four-arc loop using the unchanged original access and its reverse. -/
def actualFourCutBasedLoop (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    Path (coverBasePoint m) (coverBasePoint m) :=
  (diagramSpatialAccess m δ hδ hmax).trans
    ((actualFourCutParallelLoop m δ hδ hmax).trans (diagramSpatialAccess m δ hδ hmax).symm)

theorem actualFourCutBasedLoop_homotopic (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ parallelRadiusBound m) :
    (actualFourCutBasedLoop m δ hδ hmax).Homotopic (actualBasedSpatialParallelLoop m δ hδ hmax) :=
  (Path.Homotopic.refl _).hcomp
    ((actualFourCutParallelLoop_homotopic m δ hδ hmax).hcomp (Path.Homotopic.refl _))

/-- The actual π1 class is now reduced to the four ordered physical cut arcs. -/
theorem diagramSpatialClass_eq_actualFourCutLoop (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ parallelRadiusBound m) :
    diagramSpatialClass m δ hδ hmax = FundamentalGroup.fromPath ⟦actualFourCutBasedLoop m δ hδ hmax⟧ := by
  rw [diagramSpatialClass_eq_actualBasedLoop]
  exact (Quotient.sound (actualFourCutBasedLoop_homotopic m δ hδ hmax)).symm


/-- Every original cut has a genuine affine collar, including both reversed runs. -/
theorem actualCutRun_affine_collar (m : ℕ) (j : Fin 4) :
    EqOn (runPoint m (cutRun j)) (runAffine m (cutRun j))
      (Icc (cutClock m j - 1 / 2) (cutClock m j + 1 / 2)) := by
  intro t ht
  fin_cases j
  · have hc : correction m 0 (t - 1) = 0 := by
      apply correction_zero_collar
      right
      norm_num [cutClock] at ht
      dsimp [width] at ht
      linarith [ht.1]
    simp [cutRun, runPoint, runCorrection, hc]
  · have hc0 : correction m 0 (3 * width m + 9 - t) = 0 := by
      apply correction_zero_collar
      left
      norm_num [cutClock] at ht
      linarith [ht.1]
    have hc1 : correction m 1 (4 * width m + 13 - t) = 0 := by
      apply correction_zero_collar
      right
      norm_num [cutClock] at ht
      dsimp [width] at ht ⊢
      linarith [ht.2]
    simp [cutRun, runPoint, runCorrection, hc0, hc1]
  · have hc : correction m 1 (t - 5 * width m - 25) = 0 := by
      apply correction_zero_collar
      left
      norm_num [cutClock] at ht
      linarith [ht.2]
    simp [cutRun, runPoint, runCorrection, hc]
  · simp [cutRun, runPoint, runCorrection]

/-- The complete three-coordinate tangent is the signed x-axis at all four cuts. -/
theorem actualRawCurve_cut_tangent (m : ℕ) (j : Fin 4) :
    deriv (rawCurve m) (cutClock m j) = cutDirection j • (Pi.single 0 1 : Space) := by
  rw [rawCurve_deriv_eq_runPoint m (cutRun j) _ (cutClock_mem_run m j)]
  have hd := deriv_eq_of_eqOn_Icc
    (by linarith : cutClock m j - 1 / 2 < cutClock m j + 1 / 2)
    (runPoint_smooth m (cutRun j)) (runAffine_smooth m (cutRun j))
    (actualCutRun_affine_collar m j)
    (by constructor <;> linarith : cutClock m j ∈ Icc (cutClock m j - 1 / 2) (cutClock m j + 1 / 2))
  rw [hd]
  have ha : HasDerivAt (runAffine m (cutRun j)) (cutDirection j • (Pi.single 0 1 : Space))
      (cutClock m j) := by
    fin_cases j
    · apply hasDerivAt_pi.mpr
      intro i
      fin_cases i
      · convert! hasDerivAt_id (cutClock m 0) using 1
        simp [cutDirection]
      · simpa [runAffine, cutRun, cutDirection] using hasDerivAt_const (cutClock m 0) (1 : ℝ)
      · simpa [runAffine, cutRun, cutDirection] using hasDerivAt_const (cutClock m 0) (0 : ℝ)
    · apply hasDerivAt_pi.mpr
      intro i
      fin_cases i
      · simpa [runAffine, cutRun, cutDirection] using
          (hasDerivAt_id (cutClock m 1)).const_sub (4 * width m + 14)
      · simpa [runAffine, cutRun, cutDirection] using hasDerivAt_const (cutClock m 1) (-1 : ℝ)
      · simpa [runAffine, cutRun, cutDirection] using hasDerivAt_const (cutClock m 1) (0 : ℝ)
    · apply hasDerivAt_pi.mpr
      intro i
      fin_cases i
      · simpa [runAffine, cutRun, cutDirection] using
          ((hasDerivAt_id (cutClock m 2)).sub_const (4 * width m)).sub_const 20
      · simpa [runAffine, cutRun, cutDirection] using hasDerivAt_const (cutClock m 2) (-3 : ℝ)
      · simpa [runAffine, cutRun, cutDirection] using hasDerivAt_const (cutClock m 2) (0 : ℝ)
    · apply hasDerivAt_pi.mpr
      intro i
      fin_cases i
      · simpa [runAffine, cutRun, cutDirection] using
          (hasDerivAt_id (cutClock m 3)).const_sub (8 * width m + 41)
      · simpa [runAffine, cutRun, cutDirection] using hasDerivAt_const (cutClock m 3) (4 : ℝ)
      · simpa [runAffine, cutRun, cutDirection] using hasDerivAt_const (cutClock m 3) (0 : ℝ)
  exact ha.deriv

/-- This angular tangent uses the actual positive Circle source clock. -/
theorem actualAngular_cut_tangent (m : ℕ) (j : Fin 4) :
    rawAngularTangent m (cutSource m j) =
      sourceClockScale m • (cutDirection j • (Pi.single 0 1 : Space)) := by
  have hd := spatialAngular_hasDerivAt m (cutClock m j) (cutClock_mem_Ico m j)
  rw [actualRawCurve_cut_tangent] at hd
  exact hd.deriv

/-- Actual leftward planar normal: positive y on runs 0/2 and negative y on 1/3. -/
theorem actualDiagram_cut_direction (m : ℕ) (j : Fin 4) :
    diagramDirection m (cutSource m j) =
      sourceClockScale m • (cutDirection j • (Pi.single 1 1 : Space)) := by
  ext i
  fin_cases i <;> simp [diagramDirection, actualAngular_cut_tangent]

/-- All four parallel endpoints are literally on the original cut plane at signed radius. -/
theorem actualParallel_cut_coordinates (m : ℕ) (δ : ℝ) (j : Fin 4) :
    rawParallel m δ (cutSource m j) =
      ![cutAxis m, cutY j + cutDirection j * diagramCutRadius m δ, 0] := by
  have hg : circleCurve m (cutSource m j) = cutPoint m j :=
    (circleCurve_scaled_exp m _ (cutClock_mem_Ico m j)).trans (rawCurve_cutClock m j)
  rw [rawParallel, hg, actualDiagram_cut_direction]
  ext i
  fin_cases i
  · simp [cutPoint, diagramCutRadius]
  · simp [cutPoint, diagramCutRadius]
    ring
  · simp [cutPoint, diagramCutRadius]

/-- The four actual parallel cut events have those literal signed endpoints. -/
theorem actualSpatialParallel_cut_coordinates (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ parallelRadiusBound m) (j : Fin 4) :
    (actualSpatialParallelLoop m δ hδ hmax (spatialCutCycleParameter m j.castSucc) : Space) =
      ![cutAxis m, cutY j + cutDirection j * diagramCutRadius m δ, 0] := by
  change rawParallel m δ (actualSpatialSourceLoop m (spatialCutCycleParameter m j.castSucc)) = _
  rw [actualSpatialSourceLoop_cut_event, actualParallel_cut_coordinates]


/-- The endpoint phase is retained literally: the reversed runs start at phase pi. -/
def actualCutEndpointPhase (j : Fin 4) : Circle :=
  Circle.exp (if cutDirection j = 1 then 0 else Real.pi)

theorem actualCutEndpointPhase_re (j : Fin 4) :
    (actualCutEndpointPhase j : ℂ).re = cutDirection j := by
  fin_cases j <;> norm_num [actualCutEndpointPhase, cutDirection, Circle.coe_exp, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem actualCutEndpointPhase_im (j : Fin 4) :
    (actualCutEndpointPhase j : ℂ).im = 0 := by
  fin_cases j <;> norm_num [actualCutEndpointPhase, cutDirection, Circle.coe_exp, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Every actual endpoint is the original punctured cut inclusion, at its actual signed phase. -/
theorem actualCutEndpoint_planeSpatialMap (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ parallelRadiusBound m) (j : Fin 4) :
    planeSpatialMap m (circleAtRadius j (diagramCutRadius m δ)
      (diagramCutRadius_pos m δ hδ) (diagramCutRadius_le_quarter m δ hδ hmax)
      (actualCutEndpointPhase j)) = diagramParallelMap m δ hδ hmax (cutSource m j) := by
  apply Subtype.ext
  rw [show (diagramParallelMap m δ hδ hmax (cutSource m j) : Space) =
    rawParallel m δ (cutSource m j) from rfl, actualParallel_cut_coordinates]
  change ![cutAxis m, _, _] = _
  simp [circleAtRadius, actualCutEndpointPhase_re, actualCutEndpointPhase_im, mul_comm]

/-- The next-period seam keeps the same actual offset endpoint and the positive phase. -/
theorem actualSpatialParallel_closed_seam_coordinates (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ parallelRadiusBound m) :
    (actualSpatialParallelLoop m δ hδ hmax (spatialCutCycleParameter m 4) : Space) =
      ![cutAxis m, cutY 0 + diagramCutRadius m δ, 0] := by
  change rawParallel m δ (actualSpatialSourceLoop m (spatialCutCycleParameter m 4)) = _
  rw [actualSpatialSourceLoop_closed_seam, rawParallel_cut_zero]


/-- The two right factor clock windows are verified on every actual run and rounded corner. -/
theorem actualRawCurve_right_clock_windows (m : ℕ) (t : ℝ)
    (ht : t ∈ Icc 0 (period m))
    (hwindow : t ∈ Icc (cutClock m 0) (cutClock m 1) ∨
      t ∈ Icc (cutClock m 2) (cutClock m 3)) : cutAxis m ≤ rawCurve m t 0 := by
  rcases hwindow with hw | hw
  all_goals
    rcases source_interval_cover_closed m t ht with ⟨r, hr⟩ | ⟨i, hi⟩
    · rw [rawCurve_eq_runPoint m r t hr, runPoint_axial]
      fin_cases r <;>
        norm_num [runInterval, runStart, runEnd, cornerStart, cornerEnd, cornerTime, radius,
          runAffine, cutClock, cutAxis] at hr hw ⊢ <;> linarith [width_ge_two m]
    · rw [rawCurve_eq_cornerCurve m i t hi]
      have hc := (DoubleTwistRegions.mem_cornerCube_iff m i _).mp (cornerCurve_mem_cornerCube m i t hi) 0
      fin_cases i <;>
        norm_num [cornerInterval, cornerStart, cornerEnd, cornerTime, cornerPoint, radius,
          cutClock, cutAxis] at hi hc hw ⊢ <;> linarith [width_ge_two m]

/-- Both halves of the original closed seam belong to the same left factor. -/
theorem actualRawCurve_left_clock_windows (m : ℕ) (t : ℝ)
    (ht : t ∈ Icc 0 (period m))
    (hwindow : t ∈ Icc 0 (cutClock m 0) ∨
      t ∈ Icc (cutClock m 1) (cutClock m 2) ∨
      t ∈ Icc (cutClock m 3) (period m)) : rawCurve m t 0 ≤ cutAxis m := by
  rcases hwindow with hw | hw | hw
  all_goals
    rcases source_interval_cover_closed m t ht with ⟨r, hr⟩ | ⟨i, hi⟩
    · rw [rawCurve_eq_runPoint m r t hr, runPoint_axial]
      fin_cases r <;>
        norm_num [runInterval, runStart, runEnd, cornerStart, cornerEnd, cornerTime, radius,
          runAffine, cutClock, cutAxis] at hr hw ⊢ <;> linarith [width_ge_two m]
    · rw [rawCurve_eq_cornerCurve m i t hi]
      have hc := (DoubleTwistRegions.mem_cornerCube_iff m i _).mp (cornerCurve_mem_cornerCube m i t hi) 0
      fin_cases i <;>
        norm_num [cornerInterval, cornerStart, cornerEnd, cornerTime, cornerPoint, radius,
          cutClock, cutAxis] at hi hc hw ⊢ <;> linarith [width_ge_two m]

/-- A real uniform displacement bound follows from the actual continuous direction on Circle. -/
theorem exists_actual_direction_coordinate_bound (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : Circle, |diagramDirection m s 0| < B := by
  have hc : Continuous (fun s : Circle => diagramDirection m s 0) :=
    (continuous_apply 0).comp (diagramDirection_contMDiff m).continuous
  obtain ⟨B, hB, hbound⟩ := (isCompact_range hc).isBounded.exists_pos_norm_lt
  refine ⟨B, hB, fun s => ?_⟩
  simpa only [Real.norm_eq_abs] using hbound _ ⟨s, rfl⟩

def actualDirectionCoordinateBound (m : ℕ) : ℝ :=
  Classical.choose (exists_actual_direction_coordinate_bound m)

theorem actualDirectionCoordinateBound_pos (m : ℕ) : 0 < actualDirectionCoordinateBound m :=
  (Classical.choose_spec (exists_actual_direction_coordinate_bound m)).1

theorem actualDirectionCoordinateBound_spec (m : ℕ) (s : Circle) :
    |diagramDirection m s 0| < actualDirectionCoordinateBound m :=
  (Classical.choose_spec (exists_actual_direction_coordinate_bound m)).2 s

/-- Chosen from proved geometric bounds, with no desired word among the choice premises. -/
def actualFactorRadius (m : ℕ) : ℝ :=
  min (parallelRadiusBound m / 2) (1 / (2 * actualDirectionCoordinateBound m))

theorem actualFactorRadius_pos (m : ℕ) : 0 < actualFactorRadius m :=
  lt_min (half_pos (parallelRadiusBound_pos m))
    (div_pos (by norm_num) (mul_pos (by norm_num) (actualDirectionCoordinateBound_pos m)))

theorem actualFactorRadius_le (m : ℕ) : actualFactorRadius m ≤ parallelRadiusBound m :=
  (min_le_left _ _).trans (by linarith [parallelRadiusBound_pos m])

/-- The literal x-displacement is at most half the actual overlap width. -/
theorem actualParallel_displacement_bound (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hsmall : δ ≤ actualFactorRadius m) (s : Circle) :
    |δ * diagramDirection m s 0| ≤ 1 / 2 := by
  have hB := actualDirectionCoordinateBound_pos m
  have hδB : δ ≤ 1 / (2 * actualDirectionCoordinateBound m) :=
    hsmall.trans (min_le_right _ _)
  have hprod := mul_le_mul_of_nonneg_right hδB hB.le
  have hinv : (1 / (2 * actualDirectionCoordinateBound m)) *
      (2 * actualDirectionCoordinateBound m) = 1 :=
    div_mul_cancel₀ 1 (ne_of_gt (mul_pos (by norm_num) hB))
  have hx := mul_le_mul_of_nonneg_left (actualDirectionCoordinateBound_spec m s).le hδ.le
  rw [abs_mul, abs_of_pos hδ]
  nlinarith

/-- All actual parallel points in either right clock window lie strictly in the real right region. -/
theorem actualParallel_right_clock_windows (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hsmall : δ ≤ actualFactorRadius m) (t : ℝ) (ht : t ∈ Ico 0 (period m))
    (hwindow : t ∈ Icc (cutClock m 0) (cutClock m 1) ∨
      t ∈ Icc (cutClock m 2) (cutClock m 3)) :
    cutAxis m - 1 < rawParallel m δ (Circle.exp (2 * Real.pi / period m * t)) 0 := by
  have hraw := actualRawCurve_right_clock_windows m t ⟨ht.1, ht.2.le⟩ hwindow
  have hdis := (abs_le.mp (actualParallel_displacement_bound m δ hδ hsmall
    (Circle.exp (2 * Real.pi / period m * t)))).1
  simp only [rawParallel, Pi.add_apply, Pi.smul_apply, smul_eq_mul, circleCurve_scaled_exp m t ht]
  linarith

/-- The actual parallel also stays in the left factor on all three original clock windows. -/
theorem actualParallel_left_clock_windows (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hsmall : δ ≤ actualFactorRadius m) (t : ℝ) (ht : t ∈ Ico 0 (period m))
    (hwindow : t ∈ Icc 0 (cutClock m 0) ∨
      t ∈ Icc (cutClock m 1) (cutClock m 2) ∨
      t ∈ Icc (cutClock m 3) (period m)) :
    rawParallel m δ (Circle.exp (2 * Real.pi / period m * t)) 0 < cutAxis m + 1 := by
  have hraw := actualRawCurve_left_clock_windows m t ⟨ht.1, ht.2.le⟩ hwindow
  have hdis := (abs_le.mp (actualParallel_displacement_bound m δ hδ hsmall
    (Circle.exp (2 * Real.pi / period m * t)))).2
  simp only [rawParallel, Pi.add_apply, Pi.smul_apply, smul_eq_mul, circleCurve_scaled_exp m t ht]
  linarith


/-- The clock of the actual subpath, still retaining the next-period final endpoint. -/
def actualSpatialCutArcClock (m : ℕ) (j : Fin 4) (t : unitInterval) : ℝ :=
  cutClock m 0 + period m *
    (Icc.convexComb (spatialCutCycleParameter m j.castSucc)
      (spatialCutCycleParameter m j.succ) t : ℝ)

theorem actualSpatialCutArcClock_interpolation (m : ℕ) (j : Fin 4) (t : unitInterval) :
    actualSpatialCutArcClock m j t =
      (1 - (t : ℝ)) * spatialCutCycleClock m j.castSucc +
        (t : ℝ) * spatialCutCycleClock m j.succ := by
  dsimp only [actualSpatialCutArcClock, Icc.convexComb, spatialCutCycleParameter, spatialCutCycleTime]
  rw [show spatialCutCycleClock m 0 = cutClock m 0 from rfl]
  field_simp [ne_of_gt (period_pos m)]
  ring

theorem actualSpatialCutArcClock_mem (m : ℕ) (j : Fin 4) (t : unitInterval) :
    actualSpatialCutArcClock m j t ∈
      Icc (spatialCutCycleClock m j.castSucc) (spatialCutCycleClock m j.succ) := by
  have hc : spatialCutCycleClock m j.castSucc ≤ spatialCutCycleClock m j.succ :=
    (spatialCutCycleClock_strictMono m).monotone (by change j.val ≤ j.val + 1; omega)
  rw [actualSpatialCutArcClock_interpolation]
  constructor <;> nlinarith [mul_nonneg t.2.1 (sub_nonneg.mpr hc),
    mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr hc)]

theorem actualSpatialCutArc_clock_coordinates (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ parallelRadiusBound m) (j : Fin 4) (t : unitInterval) :
    (actualSpatialCutArc m δ hδ hmax j t : Space) =
      rawParallel m δ (Circle.exp (2 * Real.pi / period m * actualSpatialCutArcClock m j t)) := by
  change rawParallel m δ (actualSpatialSourceLoop m
    (Icc.convexComb (spatialCutCycleParameter m j.castSucc) (spatialCutCycleParameter m j.succ) t)) = _
  rw [actualSpatialSourceLoop_lifted_clock]
  rfl

theorem actualSpatialCutArcClock_first_three (m : ℕ) (j : Fin 3) (t : unitInterval) :
    actualSpatialCutArcClock m j.castSucc t ∈ Icc (cutClock m j.castSucc) (cutClock m j.succ) := by
  have h := actualSpatialCutArcClock_mem m j.castSucc t
  have hs : spatialCutCycleClock m j.castSucc.castSucc = cutClock m j.castSucc :=
    spatialCutCycleClock_castSucc m _
  have ht : spatialCutCycleClock m j.castSucc.succ = cutClock m j.succ := by
    fin_cases j <;> rfl
  rwa [hs, ht] at h

/-- The first three whole physical arcs lie in their actual alternating factors. -/
theorem actualSpatialCutArc_first_three_factor (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ parallelRadiusBound m) (hsmall : δ ≤ actualFactorRadius m)
    (j : Fin 3) (t : unitInterval) :
    if j = 1 then (actualSpatialCutArc m δ hδ hmax j.castSucc t : Space) 0 < cutAxis m + 1
    else cutAxis m - 1 < (actualSpatialCutArc m δ hδ hmax j.castSucc t : Space) 0 := by
  have hc := actualSpatialCutArcClock_first_three m j t
  have hi : actualSpatialCutArcClock m j.castSucc t ∈ Ico 0 (period m) :=
    ⟨(cutClock_mem_Ico m j.castSucc).1.trans hc.1,
      hc.2.trans_lt (cutClock_mem_Ico m j.succ).2⟩
  rw [actualSpatialCutArc_clock_coordinates]
  fin_cases j
  · change cutAxis m - 1 < _
    exact actualParallel_right_clock_windows m δ hδ hsmall _ hi (Or.inl hc)
  · change _ < cutAxis m + 1
    exact actualParallel_left_clock_windows m δ hδ hsmall _ hi (Or.inr (Or.inl hc))
  · change cutAxis m - 1 < _
    exact actualParallel_right_clock_windows m δ hδ hsmall _ hi (Or.inr hc)

/-- The fourth whole physical arc is in the left factor, including its actual periodic seam. -/
theorem actualSpatialCutArc_fourth_factor (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ parallelRadiusBound m) (hsmall : δ ≤ actualFactorRadius m) (t : unitInterval) :
    (actualSpatialCutArc m δ hδ hmax 3 t : Space) 0 < cutAxis m + 1 := by
  let θ := actualSpatialCutArcClock m 3 t
  have hc : θ ∈ Icc (cutClock m 3) (period m + cutClock m 0) :=
    actualSpatialCutArcClock_mem m 3 t
  rw [actualSpatialCutArc_clock_coordinates]
  change rawParallel m δ (Circle.exp (2 * Real.pi / period m * θ)) 0 < _
  by_cases hθ : θ < period m
  · have hi : θ ∈ Ico 0 (period m) := ⟨(cutClock_mem_Ico m 3).1.trans hc.1, hθ⟩
    exact actualParallel_left_clock_windows m δ hδ hsmall θ hi (Or.inr (Or.inr ⟨hc.1, hθ.le⟩))
  · have hzero : 0 ≤ θ - period m := sub_nonneg.mpr (le_of_not_gt hθ)
    have hlast : θ - period m ≤ cutClock m 0 := by linarith [hc.2]
    have hi : θ - period m ∈ Ico 0 (period m) :=
      ⟨hzero, hlast.trans_lt (cutClock_mem_Ico m 0).2⟩
    have hshift : Circle.exp (2 * Real.pi / period m * θ) =
        Circle.exp (2 * Real.pi / period m * (θ - period m)) :=
      ((@AddCircle.scaled_exp_map_periodic (period m)).sub_eq θ).symm
    rw [hshift]
    exact actualParallel_left_clock_windows m δ hδ hsmall _ hi (Or.inl ⟨hzero, hlast⟩)

/-- No actual factor membership is a desired-output premise: every point of every arc is checked. -/
theorem actualSpatialCutArc_all_four_factors (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ parallelRadiusBound m) (hsmall : δ ≤ actualFactorRadius m) (j : Fin 4) (t : unitInterval) :
    if j = 0 ∨ j = 2 then cutAxis m - 1 < (actualSpatialCutArc m δ hδ hmax j t : Space) 0
    else (actualSpatialCutArc m δ hδ hmax j t : Space) 0 < cutAxis m + 1 := by
  fin_cases j
  · simpa using actualSpatialCutArc_first_three_factor m δ hδ hmax hsmall (0 : Fin 3) t
  · simpa using actualSpatialCutArc_first_three_factor m δ hδ hmax hsmall (1 : Fin 3) t
  · simpa using actualSpatialCutArc_first_three_factor m δ hδ hmax hsmall (2 : Fin 3) t
  · simpa using actualSpatialCutArc_fourth_factor m δ hδ hmax hsmall t


/-- All five written cyclic nodes, including the seam node, have exactly the same actual x-cut. -/
theorem actualSpatialCutNode_axial (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ parallelRadiusBound m) (j : Fin 5) :
    (actualSpatialParallelLoop m δ hδ hmax (spatialCutCycleParameter m j) : Space) 0 = cutAxis m := by
  fin_cases j
  · simpa using congrFun (actualSpatialParallel_cut_coordinates m δ hδ hmax 0) 0
  · simpa using congrFun (actualSpatialParallel_cut_coordinates m δ hδ hmax 1) 0
  · simpa using congrFun (actualSpatialParallel_cut_coordinates m δ hδ hmax 2) 0
  · simpa using congrFun (actualSpatialParallel_cut_coordinates m δ hδ hmax 3) 0
  · simpa using congrFun (actualSpatialParallel_closed_seam_coordinates m δ hδ hmax) 0

def actualRightCutNode (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m)
    (j : Fin 5) : RightFactor m :=
  ⟨actualSpatialParallelLoop m δ hδ hmax (spatialCutCycleParameter m j), by
    change cutAxis m - 1 < (actualSpatialParallelLoop m δ hδ hmax (spatialCutCycleParameter m j) : Space) 0
    rw [actualSpatialCutNode_axial]
    linarith⟩

def actualLeftCutNode (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m)
    (j : Fin 5) : LeftFactor m :=
  ⟨actualSpatialParallelLoop m δ hδ hmax (spatialCutCycleParameter m j), by
    change (actualSpatialParallelLoop m δ hδ hmax (spatialCutCycleParameter m j) : Space) 0 < cutAxis m + 1
    rw [actualSpatialCutNode_axial]
    linarith⟩

def actualRightArcIndex : Fin 2 → Fin 4 := ![0, 2]
def actualLeftArcIndex : Fin 2 → Fin 4 := ![1, 3]

/-- Actual typed path in the original right factor: membership was proved on every path point. -/
def actualRightCutArc (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m)
    (hsmall : δ ≤ actualFactorRadius m) (k : Fin 2) :
    Path (actualRightCutNode m δ hδ hmax (actualRightArcIndex k).castSucc)
      (actualRightCutNode m δ hδ hmax (actualRightArcIndex k).succ) where
  toFun t := ⟨actualSpatialCutArc m δ hδ hmax (actualRightArcIndex k) t, by
    change cutAxis m - 1 < (actualSpatialCutArc m δ hδ hmax (actualRightArcIndex k) t : Space) 0
    have h := actualSpatialCutArc_all_four_factors m δ hδ hmax hsmall (actualRightArcIndex k) t
    fin_cases k <;> simpa [actualRightArcIndex] using h⟩
  continuous_toFun := (actualSpatialCutArc m δ hδ hmax (actualRightArcIndex k)).continuous.subtype_mk _
  source' := Subtype.ext (Path.source _)
  target' := Subtype.ext (Path.target _)

/-- Actual typed path in the original left factor, with the fourth path's actual seam retained. -/
def actualLeftCutArc (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m)
    (hsmall : δ ≤ actualFactorRadius m) (k : Fin 2) :
    Path (actualLeftCutNode m δ hδ hmax (actualLeftArcIndex k).castSucc)
      (actualLeftCutNode m δ hδ hmax (actualLeftArcIndex k).succ) where
  toFun t := ⟨actualSpatialCutArc m δ hδ hmax (actualLeftArcIndex k) t, by
    change (actualSpatialCutArc m δ hδ hmax (actualLeftArcIndex k) t : Space) 0 < cutAxis m + 1
    have h := actualSpatialCutArc_all_four_factors m δ hδ hmax hsmall (actualLeftArcIndex k) t
    fin_cases k <;> simpa [actualLeftArcIndex] using h⟩
  continuous_toFun := (actualSpatialCutArc m δ hδ hmax (actualLeftArcIndex k)).continuous.subtype_mk _
  source' := Subtype.ext (Path.source _)
  target' := Subtype.ext (Path.target _)

/-- Subtype forgetting retains exactly the original physical right arc. -/
theorem actualRightCutArc_ambient (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m)
    (hsmall : δ ≤ actualFactorRadius m) (k : Fin 2) :
    (actualRightCutArc m δ hδ hmax hsmall k).map continuous_subtype_val =
      actualSpatialCutArc m δ hδ hmax (actualRightArcIndex k) := by
  apply Path.ext
  rfl

/-- Subtype forgetting retains exactly the original physical left arc. -/
theorem actualLeftCutArc_ambient (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m)
    (hsmall : δ ≤ actualFactorRadius m) (k : Fin 2) :
    (actualLeftCutArc m δ hδ hmax hsmall k).map continuous_subtype_val =
      actualSpatialCutArc m δ hδ hmax (actualLeftArcIndex k) := by
  apply Path.ext
  rfl

/-- Genuine existing whole-factor L untwist applied to the actual right paths. -/
def actualRightUntwistedCutArc (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m)
    (hsmall : δ ≤ actualFactorRadius m) (k : Fin 2) :
    Path (rightUntwistHomeomorph m (actualRightCutNode m δ hδ hmax (actualRightArcIndex k).castSucc))
      (rightUntwistHomeomorph m (actualRightCutNode m δ hδ hmax (actualRightArcIndex k).succ)) :=
  (actualRightCutArc m δ hδ hmax hsmall k).map (rightUntwistHomeomorph m).continuous

/-- Genuine existing whole-factor K untwist applied to the actual left paths. -/
def actualLeftUntwistedCutArc (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m)
    (hsmall : δ ≤ actualFactorRadius m) (k : Fin 2) :
    Path (leftUntwistHomeomorph m (actualLeftCutNode m δ hδ hmax (actualLeftArcIndex k).castSucc))
      (leftUntwistHomeomorph m (actualLeftCutNode m δ hδ hmax (actualLeftArcIndex k).succ)) :=
  (actualLeftCutArc m δ hδ hmax hsmall k).map (leftUntwistHomeomorph m).continuous

/-- The right planar-factor path is the actual L forward coordinate formula, on the physical parallel. -/
theorem actualRightUntwistedCutArc_coordinates (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ parallelRadiusBound m) (hsmall : δ ≤ actualFactorRadius m) (k : Fin 2) (t : unitInterval) :
    (actualRightUntwistedCutArc m δ hδ hmax hsmall k t).val.val =
      DoubleTwistOriginalUntwist.lForward m (rawParallel m δ (Circle.exp
        (2 * Real.pi / period m * actualSpatialCutArcClock m (actualRightArcIndex k) t))) := by
  change DoubleTwistOriginalUntwist.lForward m
    (actualSpatialCutArc m δ hδ hmax (actualRightArcIndex k) t : Space) = _
  rw [actualSpatialCutArc_clock_coordinates]

/-- The left planar-factor path is the actual K forward coordinate formula, on the physical parallel. -/
theorem actualLeftUntwistedCutArc_coordinates (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ parallelRadiusBound m) (hsmall : δ ≤ actualFactorRadius m) (k : Fin 2) (t : unitInterval) :
    (actualLeftUntwistedCutArc m δ hδ hmax hsmall k t).val.val =
      DoubleTwistOriginalUntwist.kForward m (rawParallel m δ (Circle.exp
        (2 * Real.pi / period m * actualSpatialCutArcClock m (actualLeftArcIndex k) t))) := by
  change DoubleTwistOriginalUntwist.kForward m
    (actualSpatialCutArc m δ hδ hmax (actualLeftArcIndex k) t : Space) = _
  rw [actualSpatialCutArc_clock_coordinates]


/-- Exact unit-circle estimates for the actual variable small cut radius. -/
theorem actualSmallCutCircle_estimates (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (z : Circle) :
    (r * (z : ℂ).re)^2 + (r * (z : ℂ).im)^2 = r^2 ∧
      -(1 / 4 : ℝ) ≤ r * (z : ℂ).re ∧ r * (z : ℂ).re ≤ 1 / 4 ∧ r^2 ≤ 1 / 16 := by
  have hu := Circle.normSq_coe z
  simp only [Complex.normSq_apply] at hu
  have hre : -1 ≤ (z : ℂ).re ∧ (z : ℂ).re ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (z : ℂ).im,
      sq_nonneg ((z : ℂ).re - 1), sq_nonneg ((z : ℂ).re + 1)]
  change r ≤ 1 / 4 at hmax
  have hlo := mul_le_mul_of_nonneg_left hre.1 hr.le
  have hhi := mul_le_mul_of_nonneg_left hre.2 hr.le
  have hsquare : r^2 ≤ 1 / 16 := by
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hmax)]
  have hsq : (r * (z : ℂ).re)^2 + (r * (z : ℂ).im)^2 = r^2 := by
    calc
      _ = r^2 * ((z : ℂ).re^2 + (z : ℂ).im^2) := by ring
      _ = r^2 := by nlinarith [hu]
  exact ⟨hsq, by nlinarith, by nlinarith, hsquare⟩

/-- Every sufficiently small original cut circle is fixed by the actual K rotation, at every phase. -/
theorem actualSmallCutCircle_K_fixed (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (z : Circle) :
    DoubleTwistCutBoundaryAction.kPlaneUntwist m (circleAtRadius j r hr hmax z) =
      circleAtRadius j r hr hmax z := by
  obtain ⟨hsq, hlo, hhi, hr2⟩ := actualSmallCutCircle_estimates r hr hmax z
  apply Subtype.ext
  rw [DoubleTwistCutBoundaryAction.kPlaneUntwist_val]
  fin_cases j
  · apply DoubleTwistCutBoundaryAction.kBoundary_inner_fixed
    norm_num [circleAtRadius, cutY]
    nlinarith
  · apply DoubleTwistCutBoundaryAction.kBoundary_inner_fixed
    norm_num [circleAtRadius, cutY]
    nlinarith
  · apply DoubleTwistCutBoundaryAction.kBoundary_outer_fixed
    norm_num [circleAtRadius, cutY]
    nlinarith [sq_nonneg r]
  · apply DoubleTwistCutBoundaryAction.kBoundary_outer_fixed
    norm_num [circleAtRadius, cutY]
    nlinarith [sq_nonneg r]

/-- Every sufficiently small original cut circle is fixed by the actual L rotation, at every phase. -/
theorem actualSmallCutCircle_L_fixed (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (z : Circle) :
    DoubleTwistCutBoundaryAction.lPlaneUntwist m (circleAtRadius j r hr hmax z) =
      circleAtRadius j r hr hmax z := by
  obtain ⟨hsq, hlo, hhi, hr2⟩ := actualSmallCutCircle_estimates r hr hmax z
  apply Subtype.ext
  rw [DoubleTwistCutBoundaryAction.lPlaneUntwist_val]
  fin_cases j
  · apply DoubleTwistCutBoundaryAction.lBoundary_outer_fixed
    norm_num [circleAtRadius, cutY]
    nlinarith [sq_nonneg r]
  · apply DoubleTwistCutBoundaryAction.lBoundary_inner_fixed
    norm_num [circleAtRadius, cutY]
    nlinarith
  · apply DoubleTwistCutBoundaryAction.lBoundary_inner_fixed
    norm_num [circleAtRadius, cutY]
    nlinarith
  · apply DoubleTwistCutBoundaryAction.lBoundary_outer_fixed
    norm_num [circleAtRadius, cutY]
    nlinarith [sq_nonneg r]

/-- The actual inverse K cut map fixes precisely the same variable-radius points. -/
theorem actualSmallCutCircle_K_inverse_fixed (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (z : Circle) :
    (DoubleTwistCutBoundaryAction.kPlaneUntwist m).symm (circleAtRadius j r hr hmax z) =
      circleAtRadius j r hr hmax z := by
  have h := (DoubleTwistCutBoundaryAction.kPlaneUntwist m).symm_apply_apply (circleAtRadius j r hr hmax z)
  rwa [actualSmallCutCircle_K_fixed] at h

/-- The actual inverse L cut map fixes precisely the same variable-radius points. -/
theorem actualSmallCutCircle_L_inverse_fixed (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (z : Circle) :
    (DoubleTwistCutBoundaryAction.lPlaneUntwist m).symm (circleAtRadius j r hr hmax z) =
      circleAtRadius j r hr hmax z := by
  have h := (DoubleTwistCutBoundaryAction.lPlaneUntwist m).symm_apply_apply (circleAtRadius j r hr hmax z)
  rwa [actualSmallCutCircle_L_fixed] at h

/-- Concrete K inverse endpoint equality in literal original spatial coordinates. -/
theorem actualSmallCutCircle_K_spatial_inverse (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (z : Circle) :
    DoubleTwistOriginalUntwist.kInverse m
      (DoubleTwistOriginalUntwist.cutSpace m (circleAtRadius j r hr hmax z).val) =
      DoubleTwistOriginalUntwist.cutSpace m (circleAtRadius j r hr hmax z).val := by
  rw [DoubleTwistCutBoundaryAction.kInverse_cut_formula]
  exact congrArg (DoubleTwistOriginalUntwist.cutSpace m)
    ((DoubleTwistCutBoundaryAction.kPlaneUntwist_symm_val m _).symm.trans
      (congrArg Subtype.val (actualSmallCutCircle_K_inverse_fixed m j r hr hmax z)))

/-- Concrete L inverse endpoint equality in literal original spatial coordinates. -/
theorem actualSmallCutCircle_L_spatial_inverse (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (z : Circle) :
    DoubleTwistOriginalUntwist.lInverse m
      (DoubleTwistOriginalUntwist.cutSpace m (circleAtRadius j r hr hmax z).val) =
      DoubleTwistOriginalUntwist.cutSpace m (circleAtRadius j r hr hmax z).val := by
  rw [DoubleTwistCutBoundaryAction.lInverse_cut_formula]
  exact congrArg (DoubleTwistOriginalUntwist.cutSpace m)
    ((DoubleTwistCutBoundaryAction.lPlaneUntwist_symm_val m _).symm.trans
      (congrArg Subtype.val (actualSmallCutCircle_L_inverse_fixed m j r hr hmax z)))


/-- Actual one-period clocks for every point of all four physical source arcs, including the seam. -/
theorem actualCutArc_clock_representative (m : ℕ) (j : Fin 4) (t : unitInterval) :
    ∃ θ : ℝ, θ ∈ Ico 0 (period m) ∧
      Circle.exp (2 * Real.pi / period m * θ) =
        Circle.exp (2 * Real.pi / period m * actualSpatialCutArcClock m j t) ∧
      if j = 0 ∨ j = 2 then
        (θ ∈ Icc (cutClock m 0) (cutClock m 1) ∨ θ ∈ Icc (cutClock m 2) (cutClock m 3))
      else (θ ∈ Icc 0 (cutClock m 0) ∨ θ ∈ Icc (cutClock m 1) (cutClock m 2) ∨
        θ ∈ Icc (cutClock m 3) (period m)) := by
  fin_cases j
  · have hc := actualSpatialCutArcClock_first_three m (0 : Fin 3) t
    refine ⟨actualSpatialCutArcClock m 0 t,
      ⟨(cutClock_mem_Ico m 0).1.trans hc.1, hc.2.trans_lt (cutClock_mem_Ico m 1).2⟩, rfl, ?_⟩
    change _ ∈ Icc (cutClock m 0) (cutClock m 1) ∨ _ ∈ Icc (cutClock m 2) (cutClock m 3)
    exact Or.inl hc
  · have hc := actualSpatialCutArcClock_first_three m (1 : Fin 3) t
    refine ⟨actualSpatialCutArcClock m 1 t,
      ⟨(cutClock_mem_Ico m 1).1.trans hc.1, hc.2.trans_lt (cutClock_mem_Ico m 2).2⟩, rfl, ?_⟩
    change _ ∈ Icc 0 (cutClock m 0) ∨ _ ∈ Icc (cutClock m 1) (cutClock m 2) ∨ _ ∈ Icc (cutClock m 3) (period m)
    exact Or.inr (Or.inl hc)
  · have hc := actualSpatialCutArcClock_first_three m (2 : Fin 3) t
    refine ⟨actualSpatialCutArcClock m 2 t,
      ⟨(cutClock_mem_Ico m 2).1.trans hc.1, hc.2.trans_lt (cutClock_mem_Ico m 3).2⟩, rfl, ?_⟩
    change _ ∈ Icc (cutClock m 0) (cutClock m 1) ∨ _ ∈ Icc (cutClock m 2) (cutClock m 3)
    exact Or.inr hc
  · let θ := actualSpatialCutArcClock m 3 t
    have hc : θ ∈ Icc (cutClock m 3) (period m + cutClock m 0) :=
      actualSpatialCutArcClock_mem m 3 t
    by_cases hθ : θ < period m
    · refine ⟨θ, ⟨(cutClock_mem_Ico m 3).1.trans hc.1, hθ⟩, rfl, ?_⟩
      change θ ∈ Icc 0 (cutClock m 0) ∨ θ ∈ Icc (cutClock m 1) (cutClock m 2) ∨ θ ∈ Icc (cutClock m 3) (period m)
      exact Or.inr (Or.inr ⟨hc.1, hθ.le⟩)
    · have hzero : 0 ≤ θ - period m := sub_nonneg.mpr (le_of_not_gt hθ)
      have hlast : θ - period m ≤ cutClock m 0 := by linarith [hc.2]
      refine ⟨θ - period m, ⟨hzero, hlast.trans_lt (cutClock_mem_Ico m 0).2⟩,
        (@AddCircle.scaled_exp_map_periodic (period m)).sub_eq θ, ?_⟩
      change θ - period m ∈ Icc 0 (cutClock m 0) ∨ _ ∈ Icc (cutClock m 1) (cutClock m 2) ∨ _ ∈ Icc (cutClock m 3) (period m)
      exact Or.inl ⟨hzero, hlast⟩

/-- Center curve of each actual source subpath, with no offset or formal word chosen. -/
def actualRawCenterArc (m : ℕ) (j : Fin 4) (t : unitInterval) : Space :=
  circleCurve m (actualSpatialSourceLoop m (Icc.convexComb
    (spatialCutCycleParameter m j.castSucc) (spatialCutCycleParameter m j.succ) t))

theorem actualRawCenterArc_continuous (m : ℕ) (j : Fin 4) : Continuous (actualRawCenterArc m j) :=
  (circleCurve_smooth m).continuous.comp ((actualSpatialSourceLoop m).continuous.comp
    (Icc.continuous_convexComb _ _))

theorem actualRawCenterArc_clock_coordinates (m : ℕ) (j : Fin 4) (t : unitInterval) :
    actualRawCenterArc m j t = circleCurve m
      (Circle.exp (2 * Real.pi / period m * actualSpatialCutArcClock m j t)) := by
  unfold actualRawCenterArc
  rw [actualSpatialSourceLoop_lifted_clock]
  rfl

theorem actualRawCenterArc_side (m : ℕ) (j : Fin 4) (t : unitInterval) :
    if j = 0 ∨ j = 2 then cutAxis m ≤ actualRawCenterArc m j t 0
    else actualRawCenterArc m j t 0 ≤ cutAxis m := by
  obtain ⟨θ, ht, he, hw⟩ := actualCutArc_clock_representative m j t
  rw [actualRawCenterArc_clock_coordinates, ← he, circleCurve_scaled_exp m θ ht]
  by_cases hs : j = 0 ∨ j = 2
  · rw [ite_eq_left hs] at hw ⊢
    exact actualRawCurve_right_clock_windows m θ ⟨ht.1, ht.2.le⟩ hw
  · rw [ite_eq_right hs] at hw ⊢
    exact actualRawCurve_left_clock_windows m θ ⟨ht.1, ht.2.le⟩ hw

/-- Literal existing whole-space untwist appropriate to the actual cap, with its actual inverse. -/
def actualCapHomeomorph (m : ℕ) (j : Fin 4) : Space ≃ₜ Space :=
  if j = 0 ∨ j = 2 then DoubleTwistOriginalUntwist.lUntwist m else DoubleTwistOriginalUntwist.kUntwist m

theorem actualCapHomeomorph_axial (m : ℕ) (j : Fin 4) (p : Space) :
    actualCapHomeomorph m j p 0 = p 0 := by
  by_cases hs : j = 0 ∨ j = 2 <;>
    simp [actualCapHomeomorph, hs, DoubleTwistOriginalUntwist.lUntwist_apply,
      DoubleTwistOriginalUntwist.kUntwist_apply, DoubleTwistOriginalUntwist.lForward_axial,
      DoubleTwistOriginalUntwist.kForward_axial]

theorem actualCapHomeomorph_inverse_axial (m : ℕ) (j : Fin 4) (p : Space) :
    (actualCapHomeomorph m j).symm p 0 = p 0 := by
  by_cases hs : j = 0 ∨ j = 2 <;>
    simp [actualCapHomeomorph, hs, DoubleTwistOriginalUntwist.lUntwist_symm_apply,
      DoubleTwistOriginalUntwist.kUntwist_symm_apply, DoubleTwistOriginalUntwist.lInverse_axial,
      DoubleTwistOriginalUntwist.kInverse_axial]

/-- The untwisted center is actually planar, discharged from the original curve and clocks. -/
theorem actualCapHomeomorph_center_planar (m : ℕ) (j : Fin 4) (t : unitInterval) :
    actualCapHomeomorph m j (actualRawCenterArc m j t) 2 = 0 := by
  obtain ⟨θ, ht, he, hw⟩ := actualCutArc_clock_representative m j t
  have hc : actualRawCenterArc m j t = rawCurve m θ := by
    rw [actualRawCenterArc_clock_coordinates, ← he, circleCurve_scaled_exp m θ ht]
  by_cases hs : j = 0 ∨ j = 2
  · rw [ite_eq_left hs] at hw
    have hx : cutAxis m - 1 < rawCurve m θ 0 := by
      have h := actualRawCurve_right_clock_windows m θ ⟨ht.1, ht.2.le⟩ hw
      linarith
    rw [actualCapHomeomorph, ite_eq_left hs, DoubleTwistOriginalUntwist.lUntwist_apply, hc,
      DoubleTwistUntwistedFactorGeometry.lForward_rawCurve_right m θ ⟨ht.1, ht.2.le⟩ hx]
    exact DoubleTwistUntwistedFactorGeometry.baseline_planar m θ
  · rw [ite_eq_right hs] at hw
    have hx : rawCurve m θ 0 < cutAxis m + 1 := by
      have h := actualRawCurve_left_clock_windows m θ ⟨ht.1, ht.2.le⟩ hw
      linarith
    rw [actualCapHomeomorph, ite_eq_right hs, DoubleTwistOriginalUntwist.kUntwist_apply, hc,
      DoubleTwistUntwistedFactorGeometry.kForward_rawCurve_left m θ ⟨ht.1, ht.2.le⟩ hx]
    exact DoubleTwistUntwistedFactorGeometry.baseline_planar m θ

/-- Actual reference cap family: shift the actual untwisted center in positive z, then use its genuine inverse. -/
def actualReferenceArcRaw (m : ℕ) (r : ℝ) (j : Fin 4) (t : unitInterval) : Space :=
  (actualCapHomeomorph m j).symm
    (actualCapHomeomorph m j (actualRawCenterArc m j t) + r • (Pi.single 2 1 : Space))

theorem actualReferenceArcRaw_joint_continuous (m : ℕ) (j : Fin 4) :
    Continuous (fun q : ℝ × unitInterval => actualReferenceArcRaw m q.1 j q.2) :=
  (actualCapHomeomorph m j).symm.continuous.comp
    (((actualCapHomeomorph m j).continuous.comp ((actualRawCenterArc_continuous m j).comp continuous_snd)).add
      (continuous_fst.smul continuous_const))

@[simp] theorem actualReferenceArcRaw_zero (m : ℕ) (j : Fin 4) (t : unitInterval) :
    actualReferenceArcRaw m 0 j t = actualRawCenterArc m j t := by
  simp [actualReferenceArcRaw]

theorem actualReferenceArcRaw_axial (m : ℕ) (r : ℝ) (j : Fin 4) (t : unitInterval) :
    actualReferenceArcRaw m r j t 0 = actualRawCenterArc m j t 0 := by
  rw [actualReferenceArcRaw, actualCapHomeomorph_inverse_axial]
  simp [actualCapHomeomorph_axial]

theorem actualReferenceArcRaw_untwisted_height (m : ℕ) (r : ℝ) (j : Fin 4) (t : unitInterval) :
    (actualCapHomeomorph m j (actualRawCenterArc m j t) + r • (Pi.single 2 1 : Space)) 2 = r := by
  simp [actualCapHomeomorph_center_planar]

/-- This is actual complement avoidance, derived from the positive reference height and whole original inverse. -/
theorem actualReferenceArcRaw_not_mem_curve (m : ℕ) (r : ℝ) (hr : 0 < r) (j : Fin 4) (t : unitInterval) :
    actualReferenceArcRaw m r j t ∉ range (circleCurve m) := by
  intro hcurve
  have hc := actualRawCenterArc_side m j t
  by_cases hs : j = 0 ∨ j = 2
  · rw [ite_eq_left hs] at hc
    have hx : cutAxis m - 1 < actualReferenceArcRaw m r j t 0 := by
      rw [actualReferenceArcRaw_axial]
      linarith
    have hm := (DoubleTwistUntwistedFactorGeometry.lForward_mem_baselineImage_iff m
      (actualReferenceArcRaw m r j t) hx).mpr hcurve
    have he : DoubleTwistOriginalUntwist.lForward m (actualReferenceArcRaw m r j t) =
        actualCapHomeomorph m j (actualRawCenterArc m j t) + r • (Pi.single 2 1 : Space) := by
      simp [actualReferenceArcRaw, actualCapHomeomorph, hs,
        DoubleTwistOriginalUntwist.lUntwist_apply, DoubleTwistOriginalUntwist.lUntwist_symm_apply]
    rw [he] at hm
    have hz := DoubleTwistUntwistedFactorGeometry.baselineImage_planar m _ hm
    rw [actualReferenceArcRaw_untwisted_height] at hz
    linarith
  · rw [ite_eq_right hs] at hc
    have hx : actualReferenceArcRaw m r j t 0 < cutAxis m + 1 := by
      rw [actualReferenceArcRaw_axial]
      linarith
    have hm := (DoubleTwistUntwistedFactorGeometry.kForward_mem_baselineImage_iff m
      (actualReferenceArcRaw m r j t) hx).mpr hcurve
    have he : DoubleTwistOriginalUntwist.kForward m (actualReferenceArcRaw m r j t) =
        actualCapHomeomorph m j (actualRawCenterArc m j t) + r • (Pi.single 2 1 : Space) := by
      simp [actualReferenceArcRaw, actualCapHomeomorph, hs,
        DoubleTwistOriginalUntwist.kUntwist_apply, DoubleTwistOriginalUntwist.kUntwist_symm_apply]
    rw [he] at hm
    have hz := DoubleTwistUntwistedFactorGeometry.baselineImage_planar m _ hm
    rw [actualReferenceArcRaw_untwisted_height] at hz
    linarith


/-- Both genuine whole untwists fix every literal original cut center. -/
theorem actualCapHomeomorph_cutPoint (m : ℕ) (j k : Fin 4) :
    actualCapHomeomorph m j (cutPoint m k) = cutPoint m k := by
  have hxl : rawCurve m (cutClock m k) 0 < cutAxis m + 1 := by
    rw [rawCurve_cutClock]
    simp only [cutPoint, Matrix.cons_val_zero]
    linarith
  have hxr : cutAxis m - 1 < rawCurve m (cutClock m k) 0 := by
    rw [rawCurve_cutClock]
    simp only [cutPoint, Matrix.cons_val_zero]
    linarith
  have hk := DoubleTwistUntwistedFactorGeometry.kForward_rawCurve_left m (cutClock m k)
    ⟨(cutClock_mem_Ico m k).1, (cutClock_mem_Ico m k).2.le⟩ hxl
  have hl := DoubleTwistUntwistedFactorGeometry.lForward_rawCurve_right m (cutClock m k)
    ⟨(cutClock_mem_Ico m k).1, (cutClock_mem_Ico m k).2.le⟩ hxr
  rw [rawCurve_cutClock, DoubleTwistUntwistedFactorGeometry.baseline_cutClock] at hk hl
  by_cases hs : j = 0 ∨ j = 2
  · simpa [actualCapHomeomorph, hs, DoubleTwistOriginalUntwist.lUntwist_apply] using hl
  · simpa [actualCapHomeomorph, hs, DoubleTwistOriginalUntwist.kUntwist_apply] using hk

def actualReferencePhase : Circle := Circle.exp (Real.pi / 2)

/-- The physical positive-z endpoint is precisely the original cut circle at phase pi/2. -/
theorem actualReferenceCutCircle_coordinates (m : ℕ) (k : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    DoubleTwistOriginalUntwist.cutSpace m (circleAtRadius k r hr hmax actualReferencePhase).val =
      cutPoint m k + r • (Pi.single 2 1 : Space) := by
  ext i
  fin_cases i <;> norm_num [DoubleTwistOriginalUntwist.cutSpace, circleAtRadius, cutPoint,
    actualReferencePhase, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem actualCapHomeomorph_inverse_cutheight (m : ℕ) (j k : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    (actualCapHomeomorph m j).symm (cutPoint m k + r • (Pi.single 2 1 : Space)) =
      cutPoint m k + r • (Pi.single 2 1 : Space) := by
  rw [← actualReferenceCutCircle_coordinates m k r hr hmax]
  by_cases hs : j = 0 ∨ j = 2
  · rw [actualCapHomeomorph, ite_eq_left hs, DoubleTwistOriginalUntwist.lUntwist_symm_apply]
    exact actualSmallCutCircle_L_spatial_inverse m k r hr hmax actualReferencePhase
  · rw [actualCapHomeomorph, ite_eq_right hs, DoubleTwistOriginalUntwist.kUntwist_symm_apply]
    exact actualSmallCutCircle_K_spatial_inverse m k r hr hmax actualReferencePhase

def actualCutNext (j : Fin 4) : Fin 4 := j + 1

theorem actualRawCenterArc_source (m : ℕ) (j : Fin 4) : actualRawCenterArc m j 0 = cutPoint m j := by
  rw [actualRawCenterArc, Icc.convexComb_zero, actualSpatialSourceLoop_cut_event]
  exact (circleCurve_scaled_exp m _ (cutClock_mem_Ico m j)).trans (rawCurve_cutClock m j)

theorem actualRawCenterArc_target (m : ℕ) (j : Fin 4) :
    actualRawCenterArc m j 1 = cutPoint m (actualCutNext j) := by
  rw [actualRawCenterArc, Icc.convexComb_one]
  fin_cases j
  · change circleCurve m (actualSpatialSourceLoop m (spatialCutCycleParameter m (1 : Fin 4).castSucc)) = cutPoint m 1
    rw [actualSpatialSourceLoop_cut_event m (1 : Fin 4)]
    exact (circleCurve_scaled_exp m _ (cutClock_mem_Ico m 1)).trans (rawCurve_cutClock m 1)
  · change circleCurve m (actualSpatialSourceLoop m (spatialCutCycleParameter m (2 : Fin 4).castSucc)) = cutPoint m 2
    rw [actualSpatialSourceLoop_cut_event m (2 : Fin 4)]
    exact (circleCurve_scaled_exp m _ (cutClock_mem_Ico m 2)).trans (rawCurve_cutClock m 2)
  · change circleCurve m (actualSpatialSourceLoop m (spatialCutCycleParameter m (3 : Fin 4).castSucc)) = cutPoint m 3
    rw [actualSpatialSourceLoop_cut_event m (3 : Fin 4)]
    exact (circleCurve_scaled_exp m _ (cutClock_mem_Ico m 3)).trans (rawCurve_cutClock m 3)
  · change circleCurve m (actualSpatialSourceLoop m (spatialCutCycleParameter m (4 : Fin 5))) = cutPoint m 0
    rw [actualSpatialSourceLoop_closed_seam]
    exact (circleCurve_scaled_exp m _ (cutClock_mem_Ico m 0)).trans (rawCurve_cutClock m 0)

/-- Actual reference cap endpoints glue in literal original coordinates, with no supplied endpoint equation. -/
theorem actualReferenceArcRaw_source (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (j : Fin 4) :
    actualReferenceArcRaw m r j 0 = cutPoint m j + r • (Pi.single 2 1 : Space) := by
  rw [actualReferenceArcRaw, actualRawCenterArc_source, actualCapHomeomorph_cutPoint,
    actualCapHomeomorph_inverse_cutheight m j j r hr hmax]

/-- Includes the fourth-to-first reference seam at the original positive-z endpoint. -/
theorem actualReferenceArcRaw_target (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (j : Fin 4) :
    actualReferenceArcRaw m r j 1 = cutPoint m (actualCutNext j) + r • (Pi.single 2 1 : Space) := by
  rw [actualReferenceArcRaw, actualRawCenterArc_target, actualCapHomeomorph_cutPoint,
    actualCapHomeomorph_inverse_cutheight m j (actualCutNext j) r hr hmax]

def actualReferenceCutPoint (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (j : Fin 4) : SpatialComplement m :=
  planeSpatialMap m (circleAtRadius j r hr hmax actualReferencePhase)

theorem actualReferenceCutPoint_coordinates (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (j : Fin 4) :
    (actualReferenceCutPoint m r hr hmax j : Space) = cutPoint m j + r • (Pi.single 2 1 : Space) :=
  actualReferenceCutCircle_coordinates m j r hr hmax

/-- Reference caps are genuine paths in the same original complement, not formal presentation words. -/
def actualReferenceCutArc (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (j : Fin 4) :
    Path (actualReferenceCutPoint m r hr hmax j) (actualReferenceCutPoint m r hr hmax (actualCutNext j)) where
  toFun t := ⟨actualReferenceArcRaw m r j t, actualReferenceArcRaw_not_mem_curve m r hr j t⟩
  continuous_toFun := ((actualReferenceArcRaw_joint_continuous m j).comp
    (continuous_const.prodMk continuous_id)).subtype_mk _
  source' := Subtype.ext ((actualReferenceArcRaw_source m r hr hmax j).trans
    (actualReferenceCutPoint_coordinates m r hr hmax j).symm)
  target' := Subtype.ext ((actualReferenceArcRaw_target m r hr hmax j).trans
    (actualReferenceCutPoint_coordinates m r hr hmax (actualCutNext j)).symm)

def actualReferenceCutNode (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (j : Fin 5) : SpatialComplement m :=
  if hj : j.val < 4 then actualReferenceCutPoint m r hr hmax ⟨j.val, hj⟩
  else actualReferenceCutPoint m r hr hmax 0

theorem actualReferenceCutNode_castSucc (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (j : Fin 4) :
    actualReferenceCutNode m r hr hmax j.castSucc = actualReferenceCutPoint m r hr hmax j := by
  fin_cases j <;> rfl

theorem actualReferenceCutNode_succ (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (j : Fin 4) :
    actualReferenceCutNode m r hr hmax j.succ = actualReferenceCutPoint m r hr hmax (actualCutNext j) := by
  fin_cases j <;> rfl

/-- Genuine closed reference loop from all four actual inverse-untwisted caps and their proved seam. -/
def actualReferenceFourArcLoop (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    Path (actualReferenceCutPoint m r hr hmax 0) (actualReferenceCutPoint m r hr hmax 0) :=
  (Path.concat (actualReferenceCutNode m r hr hmax)
    (fun j => (actualReferenceCutArc m r hr hmax j).cast
      (actualReferenceCutNode_castSucc m r hr hmax j) (actualReferenceCutNode_succ m r hr hmax j))).cast rfl rfl


/-- Every point of every genuine reference cap stays in its specified original factor. -/
theorem actualReferenceCutArc_all_four_factors (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (j : Fin 4) (t : unitInterval) :
    if j = 0 ∨ j = 2 then cutAxis m - 1 < (actualReferenceCutArc m r hr hmax j t : Space) 0
    else (actualReferenceCutArc m r hr hmax j t : Space) 0 < cutAxis m + 1 := by
  change if j = 0 ∨ j = 2 then cutAxis m - 1 < actualReferenceArcRaw m r j t 0
    else actualReferenceArcRaw m r j t 0 < cutAxis m + 1
  rw [actualReferenceArcRaw_axial]
  have hc := actualRawCenterArc_side m j t
  by_cases hs : j = 0 ∨ j = 2
  · rw [ite_eq_left hs] at hc ⊢
    linarith
  · rw [ite_eq_right hs] at hc ⊢
    linarith

/-- The written untwisted reference is precisely the genuine whole-homeomorphism image of the physical cap. -/
theorem actualReferenceCutArc_forward_coordinates (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (j : Fin 4) (t : unitInterval) :
    actualCapHomeomorph m j (actualReferenceCutArc m r hr hmax j t : Space) =
      actualCapHomeomorph m j (actualRawCenterArc m j t) + r • (Pi.single 2 1 : Space) := by
  change actualCapHomeomorph m j (actualReferenceArcRaw m r j t) = _
  exact (actualCapHomeomorph m j).apply_symm_apply _

/-- Positive height is an actual output of that physical path, not a homotopy premise. -/
theorem actualReferenceCutArc_forward_height (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (j : Fin 4) (t : unitInterval) :
    actualCapHomeomorph m j (actualReferenceCutArc m r hr hmax j t : Space) 2 = r := by
  rw [actualReferenceCutArc_forward_coordinates]
  exact actualReferenceArcRaw_untwisted_height m r j t


/-- Literal positive quarter turn from the old cut-circle phase1 to the physical positive-z phase. -/
def actualReferencePhasePath : Path (1 : Circle) actualReferencePhase where
  toFun t := Circle.exp (Real.pi / 2 * (t : ℝ))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [actualReferencePhase]

def actualReferenceQuarterArc (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    Path (circleAtRadius j r hr hmax 1) (circleAtRadius j r hr hmax actualReferencePhase) :=
  actualReferencePhasePath.map (circleAtRadius_continuous j r hr hmax)

/-- Exact original upper/down access, original shrinking radial tail, and actual positive quarter phase. -/
def actualReferencePlanarAccess (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    Path DoubleTwistOverlapRetraction.planeBasePoint (circleAtRadius j r hr hmax actualReferencePhase) :=
  (KnotHolonomy.Topology.FourPuncturedPlane.baseWhisker j).trans
    ((radialAccess j r hr hmax).trans (actualReferenceQuarterArc j r hr hmax))

private theorem actualPath_nonneg_trans {X : Type*} [TopologicalSpace X] {a b c : X}
    (f : X → ℝ) (p : Path a b) (q : Path b c) (hp : ∀ t, 0 ≤ f (p t))
    (hq : ∀ t, 0 ≤ f (q t)) : ∀ t, 0 ≤ f (p.trans q t) := by
  intro t
  have ht : p.trans q t ∈ range (p.trans q) := ⟨t, rfl⟩
  rw [Path.trans_range] at ht
  rcases ht with ⟨u, hu⟩ | ⟨u, hu⟩
  · rw [← hu]
    exact hp u
  · rw [← hu]
    exact hq u

/-- Nonnegative original cut-plane height is derived on the whole actual access. -/
theorem actualReferencePlanarAccess_upper (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (t : unitInterval) :
    0 ≤ (actualReferencePlanarAccess j r hr hmax t).val 1 := by
  apply actualPath_nonneg_trans (fun p : DoubleTwistOverlapRetraction.PuncturedPlane => p.val 1)
  · apply actualPath_nonneg_trans (fun p : DoubleTwistOverlapRetraction.PuncturedPlane => p.val 1)
    · intro u
      norm_num [KnotHolonomy.Topology.FourPuncturedPlane.upperWhisker]
    · intro u
      change 0 ≤ 1 - (u : ℝ)
      linarith [u.2.2]
  · apply actualPath_nonneg_trans (fun p : DoubleTwistOverlapRetraction.PuncturedPlane => p.val 1)
    · intro u
      rw [radialAccess_val]
      norm_num
    · intro u
      change 0 ≤ r * (((Circle.exp (Real.pi / 2 * (u : ℝ))) : ℂ).im)
      have hp : 0 < Real.pi / 2 := div_pos Real.pi_pos (by norm_num)
      have hlo : 0 ≤ Real.pi / 2 * (u : ℝ) := mul_nonneg hp.le u.2.1
      have hhi : Real.pi / 2 * (u : ℝ) ≤ Real.pi := by
        have hu := mul_le_mul_of_nonneg_left u.2.2 hp.le
        nlinarith [Real.pi_pos]
      have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hlo hhi
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      exact mul_nonneg hr.le hsin

/-- Access at the unchanged spatial basepoint and actual reference endpoint, using the actual original cut map. -/
def actualReferenceSpatialAccess (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    Path (coverBasePoint m) (actualReferenceCutPoint m r hr hmax 0) :=
  ((actualReferencePlanarAccess 0 r hr hmax).map (planeSpatialMap m).continuous).cast
    (planeSpatialMap_base m).symm rfl

/-- Genuine based spatial reference loop; no presentation word appears in this definition. -/
def actualBasedReferenceLoop (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    Path (coverBasePoint m) (coverBasePoint m) :=
  (actualReferenceSpatialAccess m r hr hmax).trans
    ((actualReferenceFourArcLoop m r hr hmax).trans (actualReferenceSpatialAccess m r hr hmax).symm)

def actualReferenceSpatialClass (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) : SpatialGroup m :=
  FundamentalGroup.fromPath ⟦actualBasedReferenceLoop m r hr hmax⟧

/-- Actual basepoint source and closed target are fixed by the native path, rather than assumed by a word witness. -/
theorem actualBasedReferenceLoop_endpoints (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    actualBasedReferenceLoop m r hr hmax 0 = coverBasePoint m ∧
      actualBasedReferenceLoop m r hr hmax 1 = coverBasePoint m :=
  ⟨Path.source _, Path.target _⟩


/-- Original unrotated cut inclusion into the actual rounded planar baseline complement. -/
def actualUnrotatedPlanarCutMap (m : ℕ) : C(DoubleTwistOverlapRetraction.PuncturedPlane,
    DoubleTwistUntwistedFactorGeometry.PlanarComplement m) where
  toFun p := ⟨DoubleTwistOriginalUntwist.cutSpace m p.val, by
    intro h
    have hc : DoubleTwistOriginalUntwist.cutSpace m p.val ∈ cutPlane m := rfl
    have hp : DoubleTwistOriginalUntwist.cutSpace m p.val ∈ range (cutPoint m) := by
      rw [← DoubleTwistUntwistedFactorGeometry.baseline_image_cut]
      exact ⟨h, hc⟩
    obtain ⟨k, hk⟩ := hp
    have he : DoubleTwistOverlapRetraction.puncture k = p.val := by
      ext i
      fin_cases i
      · simpa [DoubleTwistOverlapRetraction.puncture, cutPoint, DoubleTwistOriginalUntwist.cutSpace]
          using congrFun hk (1 : Fin 3)
      · simpa [DoubleTwistOverlapRetraction.puncture, cutPoint, DoubleTwistOriginalUntwist.cutSpace]
          using congrFun hk (2 : Fin 3)
    exact p.property ⟨k, he⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact (continuous_apply 0).comp continuous_subtype_val
    · exact (continuous_apply 1).comp continuous_subtype_val

def actualUnrotatedPlanarAccess (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    Path (actualUnrotatedPlanarCutMap m DoubleTwistOverlapRetraction.planeBasePoint)
      (actualUnrotatedPlanarCutMap m (circleAtRadius j r hr hmax actualReferencePhase)) :=
  (actualReferencePlanarAccess j r hr hmax).map (actualUnrotatedPlanarCutMap m).continuous

theorem actualUnrotatedPlanarAccess_upper (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (t : unitInterval) :
    0 ≤ (actualUnrotatedPlanarAccess m j r hr hmax t).val 2 :=
  actualReferencePlanarAccess_upper j r hr hmax t

/-- Unrotated access connector for the same actual consecutive punctures. -/
def actualUnrotatedCapConnector (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    Path (actualUnrotatedPlanarCutMap m (circleAtRadius j r hr hmax actualReferencePhase))
      (actualUnrotatedPlanarCutMap m (circleAtRadius (actualCutNext j) r hr hmax actualReferencePhase)) :=
  (actualUnrotatedPlanarAccess m j r hr hmax).symm.trans
    (actualUnrotatedPlanarAccess m (actualCutNext j) r hr hmax)

theorem actualUnrotatedCapConnector_upper (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (t : unitInterval) :
    0 ≤ (actualUnrotatedCapConnector m j r hr hmax t).val 2 := by
  apply actualPath_nonneg_trans (fun p : DoubleTwistUntwistedFactorGeometry.PlanarComplement m => p.val 2)
  · intro u
    change 0 ≤ (actualUnrotatedPlanarAccess m j r hr hmax (unitInterval.symm u)).val 2
    exact actualUnrotatedPlanarAccess_upper m j r hr hmax _
  · exact actualUnrotatedPlanarAccess_upper m (actualCutNext j) r hr hmax

/-- Actual positive-z reference in the same actual planar complement; avoidance is proved from its height. -/
def actualPlanarReferenceCap (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    Path (actualUnrotatedPlanarCutMap m (circleAtRadius j r hr hmax actualReferencePhase))
      (actualUnrotatedPlanarCutMap m (circleAtRadius (actualCutNext j) r hr hmax actualReferencePhase)) where
  toFun t := ⟨actualCapHomeomorph m j (actualRawCenterArc m j t) + r • (Pi.single 2 1 : Space), by
    intro h
    have hz := DoubleTwistUntwistedFactorGeometry.baselineImage_planar m _ h
    rw [actualReferenceArcRaw_untwisted_height] at hz
    linarith⟩
  continuous_toFun := (((actualCapHomeomorph m j).continuous.comp
    (actualRawCenterArc_continuous m j)).add continuous_const).subtype_mk _
  source' := by
    apply Subtype.ext
    change actualCapHomeomorph m j (actualRawCenterArc m j 0) + r • (Pi.single 2 1 : Space) =
      DoubleTwistOriginalUntwist.cutSpace m (circleAtRadius j r hr hmax actualReferencePhase).val
    rw [actualRawCenterArc_source, actualCapHomeomorph_cutPoint]
    exact (actualReferenceCutCircle_coordinates m j r hr hmax).symm
  target' := by
    apply Subtype.ext
    change actualCapHomeomorph m j (actualRawCenterArc m j 1) + r • (Pi.single 2 1 : Space) =
      DoubleTwistOriginalUntwist.cutSpace m (circleAtRadius (actualCutNext j) r hr hmax actualReferencePhase).val
    rw [actualRawCenterArc_target, actualCapHomeomorph_cutPoint]
    exact (actualReferenceCutCircle_coordinates m (actualCutNext j) r hr hmax).symm

theorem actualPlanarReferenceCap_positive_height (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (t : unitInterval) :
    (actualPlanarReferenceCap m j r hr hmax t).val 2 = r :=
  actualReferenceArcRaw_untwisted_height m r j t

/-- Written native planar path is exactly the actual original physical cap's forward image. -/
theorem actualPlanarReferenceCap_physical (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (t : unitInterval) :
    (actualPlanarReferenceCap m j r hr hmax t).val =
      actualCapHomeomorph m j (actualReferenceCutArc m r hr hmax j t : Space) :=
  (actualReferenceCutArc_forward_coordinates m r hr hmax j t).symm


/-- Literal straight interpolation between the positive-z physical cap and the original upper access connector. -/
def actualPlanarReferenceInterpolation (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (u t : unitInterval) :
    DoubleTwistUntwistedFactorGeometry.PlanarComplement m :=
  ⟨(1 - (u : ℝ)) • (actualPlanarReferenceCap m j r hr hmax t).val +
    (u : ℝ) • (actualUnrotatedCapConnector m j r hr hmax t).val, by
    intro hmem
    by_cases hu : (u : ℝ) = 1
    · have he : (1 - (u : ℝ)) • (actualPlanarReferenceCap m j r hr hmax t).val +
          (u : ℝ) • (actualUnrotatedCapConnector m j r hr hmax t).val =
          (actualUnrotatedCapConnector m j r hr hmax t).val := by rw [hu]; simp
      exact (actualUnrotatedCapConnector m j r hr hmax t).property (he ▸ hmem)
    · have hu1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 hu
      have hp : 0 < (1 - (u : ℝ)) * r := mul_pos (sub_pos.mpr hu1) hr
      have ha : 0 ≤ (u : ℝ) * (actualUnrotatedCapConnector m j r hr hmax t).val 2 :=
        mul_nonneg u.2.1 (actualUnrotatedCapConnector_upper m j r hr hmax t)
      have hz := DoubleTwistUntwistedFactorGeometry.baselineImage_planar m _ hmem
      change (1 - (u : ℝ)) * (actualPlanarReferenceCap m j r hr hmax t).val 2 +
        (u : ℝ) * (actualUnrotatedCapConnector m j r hr hmax t).val 2 = 0 at hz
      rw [actualPlanarReferenceCap_positive_height] at hz
      linarith⟩

@[simp] theorem actualPlanarReferenceInterpolation_zero (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (t : unitInterval) :
    actualPlanarReferenceInterpolation m j r hr hmax 0 t = actualPlanarReferenceCap m j r hr hmax t := by
  apply Subtype.ext
  change (1 - (0 : ℝ)) • _ + (0 : ℝ) • _ = _
  simp

@[simp] theorem actualPlanarReferenceInterpolation_one (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (t : unitInterval) :
    actualPlanarReferenceInterpolation m j r hr hmax 1 t = actualUnrotatedCapConnector m j r hr hmax t := by
  apply Subtype.ext
  change (1 - (1 : ℝ)) • _ + (1 : ℝ) • _ = _
  simp

theorem actualPlanarReferenceInterpolation_continuous (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    Continuous (fun q : unitInterval × unitInterval => actualPlanarReferenceInterpolation m j r hr hmax q.1 q.2) := by
  have hu : Continuous (fun q : unitInterval × unitInterval => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hc : Continuous (fun q : unitInterval × unitInterval =>
      (actualPlanarReferenceCap m j r hr hmax q.2).val) :=
    continuous_subtype_val.comp ((actualPlanarReferenceCap m j r hr hmax).continuous.comp continuous_snd)
  have ha : Continuous (fun q : unitInterval × unitInterval =>
      (actualUnrotatedCapConnector m j r hr hmax q.2).val) :=
    continuous_subtype_val.comp ((actualUnrotatedCapConnector m j r hr hmax).continuous.comp continuous_snd)
  exact (((continuous_const.sub hu).smul hc).add (hu.smul ha)).subtype_mk _

theorem actualPlanarReferenceInterpolation_endpoint (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (u t : unitInterval)
    (ht : t = 0 ∨ t = 1) :
    actualPlanarReferenceInterpolation m j r hr hmax u t = actualPlanarReferenceCap m j r hr hmax t := by
  have he : actualUnrotatedCapConnector m j r hr hmax t = actualPlanarReferenceCap m j r hr hmax t := by
    rcases ht with rfl | rfl <;> simp
  apply Subtype.ext
  change (1 - (u : ℝ)) • (actualPlanarReferenceCap m j r hr hmax t).val +
    (u : ℝ) • (actualUnrotatedCapConnector m j r hr hmax t).val =
    (actualPlanarReferenceCap m j r hr hmax t).val
  rw [he]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Genuine relative-endpoint homotopy in the same actual rounded baseline complement. -/
def actualPlanarReferenceCapHomotopy (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    (actualPlanarReferenceCap m j r hr hmax).Homotopy (actualUnrotatedCapConnector m j r hr hmax) where
  toFun q := actualPlanarReferenceInterpolation m j r hr hmax q.1 q.2
  continuous_toFun := actualPlanarReferenceInterpolation_continuous m j r hr hmax
  map_zero_left := actualPlanarReferenceInterpolation_zero m j r hr hmax
  map_one_left := actualPlanarReferenceInterpolation_one m j r hr hmax
  prop' := by
    intro u t ht
    apply actualPlanarReferenceInterpolation_endpoint m j r hr hmax u t
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ht

theorem actualPlanarReferenceCap_homotopic (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    (actualPlanarReferenceCap m j r hr hmax).Homotopic (actualUnrotatedCapConnector m j r hr hmax) :=
  ⟨actualPlanarReferenceCapHomotopy m j r hr hmax⟩


private theorem actualPath_eq_trans {X : Type*} [TopologicalSpace X] {a b c : X}
    (f : X → ℝ) (v : ℝ) (p : Path a b) (q : Path b c)
    (hp : ∀ t, f (p t) = v) (hq : ∀ t, f (q t) = v) : ∀ t, f (p.trans q t) = v := by
  intro t
  have ht : p.trans q t ∈ range (p.trans q) := ⟨t, rfl⟩
  rw [Path.trans_range] at ht
  rcases ht with ⟨u, hu⟩ | ⟨u, hu⟩
  · rw [← hu]
    exact hp u
  · rw [← hu]
    exact hq u

theorem actualUnrotatedCapConnector_axial (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (t : unitInterval) :
    (actualUnrotatedCapConnector m j r hr hmax t).val 0 = cutAxis m := by
  apply actualPath_eq_trans (fun p : DoubleTwistUntwistedFactorGeometry.PlanarComplement m => p.val 0)
  · intro u
    rfl
  · intro u
    rfl

theorem actualPlanarReferenceCap_axial (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (t : unitInterval) :
    (actualPlanarReferenceCap m j r hr hmax t).val 0 = actualRawCenterArc m j t 0 := by
  change (actualCapHomeomorph m j (actualRawCenterArc m j t) + r • (Pi.single 2 1 : Space)) 0 = _
  simp [actualCapHomeomorph_axial]

/-- Every intermediate point stays in the same actual selected side, including both endpoints and the closed seam. -/
theorem actualPlanarReferenceInterpolation_region (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (u t : unitInterval) :
    if j = 0 ∨ j = 2 then cutAxis m - 1 < (actualPlanarReferenceInterpolation m j r hr hmax u t).val 0
    else (actualPlanarReferenceInterpolation m j r hr hmax u t).val 0 < cutAxis m + 1 := by
  change if j = 0 ∨ j = 2 then cutAxis m - 1 <
    (1 - (u : ℝ)) * (actualPlanarReferenceCap m j r hr hmax t).val 0 +
      (u : ℝ) * (actualUnrotatedCapConnector m j r hr hmax t).val 0
    else (1 - (u : ℝ)) * (actualPlanarReferenceCap m j r hr hmax t).val 0 +
      (u : ℝ) * (actualUnrotatedCapConnector m j r hr hmax t).val 0 < cutAxis m + 1
  rw [actualPlanarReferenceCap_axial, actualUnrotatedCapConnector_axial]
  have hc := actualRawCenterArc_side m j t
  have hu : 0 ≤ 1 - (u : ℝ) := sub_nonneg.mpr u.2.2
  by_cases hs : j = 0 ∨ j = 2
  · rw [ite_eq_left hs] at hc ⊢
    have hp := mul_nonneg hu (sub_nonneg.mpr hc)
    nlinarith
  · rw [ite_eq_right hs] at hc ⊢
    have hp := mul_nonneg hu (sub_nonneg.mpr hc)
    nlinarith

/-- This subtype is the actual right planar factor for caps0/2 and left factor for caps1/3. -/
def actualPlanarCapRegion (m : ℕ) (j : Fin 4) : Set (DoubleTwistUntwistedFactorGeometry.PlanarComplement m) :=
  {p | if j = 0 ∨ j = 2 then cutAxis m - 1 < p.val 0 else p.val 0 < cutAxis m + 1}

abbrev ActualPlanarCapFactor (m : ℕ) (j : Fin 4) := ↥(actualPlanarCapRegion m j)

/-- Same unrotated cut map with actual factor membership discharged in literal coordinates. -/
def actualUnrotatedFactorCutMap (m : ℕ) (j : Fin 4) :
    C(DoubleTwistOverlapRetraction.PuncturedPlane, ActualPlanarCapFactor m j) where
  toFun p := ⟨actualUnrotatedPlanarCutMap m p, by
    change if j = 0 ∨ j = 2 then cutAxis m - 1 < cutAxis m else cutAxis m < cutAxis m + 1
    split_ifs <;> linarith⟩
  continuous_toFun := (actualUnrotatedPlanarCutMap m).continuous.subtype_mk _

def actualFactorReferenceCap (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    Path (actualUnrotatedFactorCutMap m j (circleAtRadius j r hr hmax actualReferencePhase))
      (actualUnrotatedFactorCutMap m j (circleAtRadius (actualCutNext j) r hr hmax actualReferencePhase)) where
  toFun t := ⟨actualPlanarReferenceCap m j r hr hmax t, by
    have h := actualPlanarReferenceInterpolation_region m j r hr hmax 0 t
    simpa only [actualPlanarCapRegion, Set.mem_ofPred_eq, actualPlanarReferenceInterpolation_zero] using h⟩
  continuous_toFun := (actualPlanarReferenceCap m j r hr hmax).continuous.subtype_mk _
  source' := Subtype.ext (Path.source _)
  target' := Subtype.ext (Path.target _)

def actualFactorCapConnector (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    Path (actualUnrotatedFactorCutMap m j (circleAtRadius j r hr hmax actualReferencePhase))
      (actualUnrotatedFactorCutMap m j (circleAtRadius (actualCutNext j) r hr hmax actualReferencePhase)) where
  toFun t := ⟨actualUnrotatedCapConnector m j r hr hmax t, by
    have h := actualPlanarReferenceInterpolation_region m j r hr hmax 1 t
    simpa only [actualPlanarCapRegion, Set.mem_ofPred_eq, actualPlanarReferenceInterpolation_one] using h⟩
  continuous_toFun := (actualUnrotatedCapConnector m j r hr hmax).continuous.subtype_mk _
  source' := Subtype.ext (Path.source _)
  target' := Subtype.ext (Path.target _)

/-- Genuine native relative-endpoint homotopy in the actual selected Left/Right factor. -/
def actualFactorReferenceCapHomotopy (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    (actualFactorReferenceCap m j r hr hmax).Homotopy (actualFactorCapConnector m j r hr hmax) where
  toFun q := ⟨actualPlanarReferenceInterpolation m j r hr hmax q.1 q.2,
    actualPlanarReferenceInterpolation_region m j r hr hmax q.1 q.2⟩
  continuous_toFun := (actualPlanarReferenceInterpolation_continuous m j r hr hmax).subtype_mk _
  map_zero_left := fun t => Subtype.ext (actualPlanarReferenceInterpolation_zero m j r hr hmax t)
  map_one_left := fun t => Subtype.ext (actualPlanarReferenceInterpolation_one m j r hr hmax t)
  prop' := by
    intro u t ht
    apply Subtype.ext
    apply actualPlanarReferenceInterpolation_endpoint m j r hr hmax u t
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ht

theorem actualFactorReferenceCap_homotopic (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    (actualFactorReferenceCap m j r hr hmax).Homotopic (actualFactorCapConnector m j r hr hmax) :=
  ⟨actualFactorReferenceCapHomotopy m j r hr hmax⟩


/-- Actual radial shrink and positive quarter-circle tail, with the original quarter-circle source. -/
def actualReferenceAccessTail (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    Path (KnotHolonomy.Topology.FourPuncturedPlane.meridianPoint j)
      (circleAtRadius j r hr hmax actualReferencePhase) :=
  (radialAccess j r hr hmax).trans (actualReferenceQuarterArc j r hr hmax)

/-- These are exactly the frozen whole punctured-plane K/L maps. -/
def actualPlaneCutUntwist (m : ℕ) (isL : Bool) :
    DoubleTwistOverlapRetraction.PuncturedPlane ≃ₜ DoubleTwistOverlapRetraction.PuncturedPlane :=
  if isL then DoubleTwistCutBoundaryAction.lPlaneUntwist m else DoubleTwistCutBoundaryAction.kPlaneUntwist m

@[simp] theorem actualPlaneCutUntwist_base (m : ℕ) (isL : Bool) :
    actualPlaneCutUntwist m isL DoubleTwistOverlapRetraction.planeBasePoint =
      DoubleTwistOverlapRetraction.planeBasePoint := by
  cases isL <;> simp [actualPlaneCutUntwist]

theorem actualPlaneCutUntwist_smallcircle (m : ℕ) (isL : Bool) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (z : Circle) :
    actualPlaneCutUntwist m isL (circleAtRadius j r hr hmax z) = circleAtRadius j r hr hmax z := by
  cases isL
  · exact actualSmallCutCircle_K_fixed m j r hr hmax z
  · exact actualSmallCutCircle_L_fixed m j r hr hmax z

/-- Every point of the shrinking radial trace and the actual quarter-circle is fixed; not just their endpoints. -/
theorem actualReferenceAccessTail_fixed (m : ℕ) (isL : Bool) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (t : unitInterval) :
    actualPlaneCutUntwist m isL (actualReferenceAccessTail j r hr hmax t) =
      actualReferenceAccessTail j r hr hmax t := by
  apply KnotHolonomy.Topology.FourPuncturedPlaneBasedMaps.pathProperty_trans
    (fun p => actualPlaneCutUntwist m isL p = p)
  · intro u
    exact actualPlaneCutUntwist_smallcircle m isL j (shrinkRadius r u)
      (shrinkRadius_pos r hr u) (shrinkRadius_le r hmax u) 1
  · intro u
    exact actualPlaneCutUntwist_smallcircle m isL j r hr hmax (actualReferencePhasePath u)

/-- Actual full mapped access, using the same original basepoint and the proved actual fixed endpoint. -/
def actualMappedReferenceAccess (m : ℕ) (isL : Bool) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    Path DoubleTwistOverlapRetraction.planeBasePoint (circleAtRadius j r hr hmax actualReferencePhase) :=
  ((actualReferencePlanarAccess j r hr hmax).map (actualPlaneCutUntwist m isL).continuous).cast
    (actualPlaneCutUntwist_base m isL).symm
    (actualPlaneCutUntwist_smallcircle m isL j r hr hmax actualReferencePhase).symm

def actualMappedShortAccess (m : ℕ) (isL : Bool) (j : Fin 4) :
    Path DoubleTwistOverlapRetraction.planeBasePoint (KnotHolonomy.Topology.FourPuncturedPlane.meridianPoint j) :=
  if isL then DoubleTwistCutBoundaryWords.lMappedAccess m j else DoubleTwistCutBoundaryWords.kMappedAccess m j

/-- The variable-radius tail cancels literally as a mapped path, with all endpoint casts accounted for. -/
theorem actualMappedReferenceAccess_tail (m : ℕ) (isL : Bool) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    actualMappedReferenceAccess m isL j r hr hmax =
      (actualMappedShortAccess m isL j).trans (actualReferenceAccessTail j r hr hmax) := by
  have hp : actualPlaneCutUntwist m isL (KnotHolonomy.Topology.FourPuncturedPlane.meridianPoint j) =
      KnotHolonomy.Topology.FourPuncturedPlane.meridianPoint j := by
    cases isL
    · exact DoubleTwistCutBoundaryAction.kPlaneUntwist_circleAround m j 1
    · exact DoubleTwistCutBoundaryAction.lPlaneUntwist_circleAround m j 1
  have ht : ((actualReferenceAccessTail j r hr hmax).map (actualPlaneCutUntwist m isL).continuous).cast
      hp.symm (actualPlaneCutUntwist_smallcircle m isL j r hr hmax actualReferencePhase).symm =
      actualReferenceAccessTail j r hr hmax := by
    apply Path.ext
    funext t
    exact actualReferenceAccessTail_fixed m isL j r hr hmax t
  unfold actualMappedReferenceAccess actualReferencePlanarAccess
  rw [Path.map_trans]
  rw [Path.cast_trans _ _ (actualPlaneCutUntwist_base m isL).symm hp.symm
    (actualPlaneCutUntwist_smallcircle m isL j r hr hmax actualReferencePhase).symm]
  change (((KnotHolonomy.Topology.FourPuncturedPlane.baseWhisker j).map
    (actualPlaneCutUntwist m isL).continuous).cast (actualPlaneCutUntwist_base m isL).symm hp.symm).trans
      (((actualReferenceAccessTail j r hr hmax).map (actualPlaneCutUntwist m isL).continuous).cast
        hp.symm (actualPlaneCutUntwist_smallcircle m isL j r hr hmax actualReferencePhase).symm) = _
  rw [ht]
  cases isL <;> rfl

private theorem actualAccessDifference_tail_cancel {X : Type*} [TopologicalSpace X] {b p q : X}
    (a a' : Path b p) (tail : Path p q) :
    FundamentalGroup.fromPath ⟦(a.trans tail).trans (a'.trans tail).symm⟧ =
      FundamentalGroup.fromPath ⟦a.trans a'.symm⟧ := by
  apply congrArg FundamentalGroup.fromPath
  change Path.Homotopic.Quotient.mk ((a.trans tail).trans (a'.trans tail).symm) =
    Path.Homotopic.Quotient.mk (a.trans a'.symm)
  simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  rw [Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk tail)
      (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk tail))
      (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk a')),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

/-- Real full-access difference at the actual positive-z variable-radius endpoint. -/
def actualReferenceAccessDifferenceClass (m : ℕ) (isL : Bool) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) : DoubleTwistCutBoundaryAction.PlaneGroup :=
  FundamentalGroup.fromPath ⟦(actualMappedReferenceAccess m isL j r hr hmax).trans
    (actualReferencePlanarAccess j r hr hmax).symm⟧

/-- The radius and quarter-phase add no new annular winding: equality is derived by native path cancellation. -/
theorem actualReferenceAccessDifferenceClass_eq_frozen (m : ℕ) (isL : Bool) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    actualReferenceAccessDifferenceClass m isL j r hr hmax =
      if isL then DoubleTwistCutBoundaryWords.lAccessDifferenceClass m j
      else DoubleTwistCutBoundaryWords.kAccessDifferenceClass m j := by
  unfold actualReferenceAccessDifferenceClass
  rw [actualMappedReferenceAccess_tail]
  change FundamentalGroup.fromPath ⟦((actualMappedShortAccess m isL j).trans
    (actualReferenceAccessTail j r hr hmax)).trans
      ((KnotHolonomy.Topology.FourPuncturedPlane.baseWhisker j).trans
        (actualReferenceAccessTail j r hr hmax)).symm⟧ = _
  rw [actualAccessDifference_tail_cancel]
  cases isL <;> rfl

/-- Actual K outer access has the original negative integer gate winding. -/
theorem actualReferenceAccessDifferenceClass_K_outer (m : ℕ) (j : Fin 4) (hj : j = 2 ∨ j = 3)
    (r : ℝ) (hr : 0 < r) (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    actualReferenceAccessDifferenceClass m false j r hr hmax =
      (KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 0 *
        KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1) ^ (-(m : ℤ)) := by
  rw [actualReferenceAccessDifferenceClass_eq_frozen]
  exact (DoubleTwistCutBoundaryWords.kAccessDifferenceClass_eq_actual_gatePower m j hj).trans
    (congrArg (fun g => g ^ (-(m : ℤ))) (DoubleTwistCutBoundaryWords.kOriginalGatePositiveClass_word j hj))

/-- Actual L inner access has the original negative integer two-lobe gate winding. -/
theorem actualReferenceAccessDifferenceClass_L_inner (m : ℕ) (q : Bool) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    actualReferenceAccessDifferenceClass m true (DoubleTwistCutBoundaryWords.lAccessIndex q) r hr hmax =
      (KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1 *
        KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 2) ^ (-(m : ℤ)) := by
  rw [actualReferenceAccessDifferenceClass_eq_frozen]
  exact (DoubleTwistCutBoundaryWords.lAccessDifferenceClass_eq_actual_gatePower m q).trans
    (congrArg (fun g => g ^ (-(m : ℤ))) (DoubleTwistCutBoundaryWords.lOriginalGatePositiveClass_word q))


/-- Fixed K inner and L outer accesses are derived from the actual original meridian path, not postulated. -/
theorem actualPlaneCutUntwist_baseWhisker_fixed (m : ℕ) (isL : Bool) (j : Fin 4)
    (hj : if isL then j = 0 ∨ j = 3 else j = 0 ∨ j = 1) (t : unitInterval) :
    actualPlaneCutUntwist m isL (KnotHolonomy.Topology.FourPuncturedPlane.baseWhisker j t) =
      KnotHolonomy.Topology.FourPuncturedPlane.baseWhisker j t := by
  have ht : KnotHolonomy.Topology.FourPuncturedPlane.baseWhisker j t ∈
      range (KnotHolonomy.Topology.FourPuncturedPlane.meridianLoop j) := by
    rw [KnotHolonomy.Topology.FourPuncturedPlane.meridianLoop, Path.trans_range]
    exact Or.inl ⟨t, rfl⟩
  obtain ⟨u, hu⟩ := ht
  rw [← hu]
  cases isL
  · exact DoubleTwistCutBoundaryAction.kPlaneUntwist_meridianLoop m j hj u
  · exact DoubleTwistCutBoundaryAction.lPlaneUntwist_meridianLoop m j hj u

theorem actualMappedShortAccess_eq_original (m : ℕ) (isL : Bool) (j : Fin 4)
    (hj : if isL then j = 0 ∨ j = 3 else j = 0 ∨ j = 1) :
    actualMappedShortAccess m isL j = KnotHolonomy.Topology.FourPuncturedPlane.baseWhisker j := by
  apply Path.ext
  funext t
  cases isL
  · exact actualPlaneCutUntwist_baseWhisker_fixed m false j hj t
  · exact actualPlaneCutUntwist_baseWhisker_fixed m true j hj t

/-- The fixed accesses give the identity difference for every actual small radius and quarter-phase. -/
theorem actualReferenceAccessDifferenceClass_fixed (m : ℕ) (isL : Bool) (j : Fin 4)
    (hj : if isL then j = 0 ∨ j = 3 else j = 0 ∨ j = 1)
    (r : ℝ) (hr : 0 < r) (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    actualReferenceAccessDifferenceClass m isL j r hr hmax = 1 := by
  unfold actualReferenceAccessDifferenceClass
  rw [actualMappedReferenceAccess_tail]
  change FundamentalGroup.fromPath ⟦((actualMappedShortAccess m isL j).trans
    (actualReferenceAccessTail j r hr hmax)).trans
      ((KnotHolonomy.Topology.FourPuncturedPlane.baseWhisker j).trans
        (actualReferenceAccessTail j r hr hmax)).symm⟧ = 1
  rw [actualAccessDifference_tail_cancel, actualMappedShortAccess_eq_original m isL j hj]
  change Path.Homotopic.Quotient.mk ((KnotHolonomy.Topology.FourPuncturedPlane.baseWhisker j).trans
    (KnotHolonomy.Topology.FourPuncturedPlane.baseWhisker j).symm) = Path.Homotopic.Quotient.refl _
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_symm]

/-- Complete literal K access dictionary, including every variable radius and all four original punctures. -/
theorem actualReferenceAccessDifferenceClass_K_all (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    actualReferenceAccessDifferenceClass m false j r hr hmax =
      if j = 2 ∨ j = 3 then (KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 0 *
        KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1) ^ (-(m : ℤ)) else 1 := by
  by_cases hj : j = 2 ∨ j = 3
  · rw [ite_eq_left hj]
    exact actualReferenceAccessDifferenceClass_K_outer m j hj r hr hmax
  · rw [ite_eq_right hj]
    apply actualReferenceAccessDifferenceClass_fixed m false j _ r hr hmax
    fin_cases j <;> simp_all

/-- Complete literal L access dictionary in the unchanged original meridian normalization. -/
theorem actualReferenceAccessDifferenceClass_L_all (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    actualReferenceAccessDifferenceClass m true j r hr hmax =
      if j = 1 ∨ j = 2 then (KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1 *
        KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 2) ^ (-(m : ℤ)) else 1 := by
  by_cases hj : j = 1 ∨ j = 2
  · rw [ite_eq_left hj]
    rcases hj with rfl | rfl
    · exact actualReferenceAccessDifferenceClass_L_inner m false r hr hmax
    · exact actualReferenceAccessDifferenceClass_L_inner m true r hr hmax
  · rw [ite_eq_right hj]
    apply actualReferenceAccessDifferenceClass_fixed m true j _ r hr hmax
    fin_cases j <;> simp_all


def actualSpatialCapRegion (m : ℕ) (j : Fin 4) : Set (SpatialComplement m) :=
  {p | if j = 0 ∨ j = 2 then cutAxis m - 1 < p.val 0 else p.val 0 < cutAxis m + 1}

abbrev ActualSpatialCapFactor (m : ℕ) (j : Fin 4) := ↥(actualSpatialCapRegion m j)

/-- Actual whole-space complement dictionary restricted to the selected literal factor. -/
theorem actualCapHomeomorph_mem_baseline_iff (m : ℕ) (j : Fin 4) (p : Space)
    (hp : if j = 0 ∨ j = 2 then cutAxis m - 1 < p 0 else p 0 < cutAxis m + 1) :
    actualCapHomeomorph m j p ∈ DoubleTwistUntwistedFactorGeometry.baselineImage m ↔ p ∈ range (circleCurve m) := by
  by_cases hs : j = 0 ∨ j = 2
  · rw [ite_eq_left hs] at hp
    rw [actualCapHomeomorph, ite_eq_left hs, DoubleTwistOriginalUntwist.lUntwist_apply]
    exact DoubleTwistUntwistedFactorGeometry.lForward_mem_baselineImage_iff m p hp
  · rw [ite_eq_right hs] at hp
    rw [actualCapHomeomorph, ite_eq_right hs, DoubleTwistOriginalUntwist.kUntwist_apply]
    exact DoubleTwistUntwistedFactorGeometry.kForward_mem_baselineImage_iff m p hp

def actualCapFactorForward (m : ℕ) (j : Fin 4) (p : ActualSpatialCapFactor m j) : ActualPlanarCapFactor m j :=
  ⟨⟨actualCapHomeomorph m j p.val.val, by
      intro h
      exact p.val.property ((actualCapHomeomorph_mem_baseline_iff m j p.val.val p.property).mp h)⟩, by
    change if j = 0 ∨ j = 2 then cutAxis m - 1 < actualCapHomeomorph m j p.val.val 0
      else actualCapHomeomorph m j p.val.val 0 < cutAxis m + 1
    rw [actualCapHomeomorph_axial]
    exact p.property⟩

def actualCapFactorInverse (m : ℕ) (j : Fin 4) (p : ActualPlanarCapFactor m j) : ActualSpatialCapFactor m j :=
  ⟨⟨(actualCapHomeomorph m j).symm p.val.val, by
      intro h
      have hx : if j = 0 ∨ j = 2 then cutAxis m - 1 < (actualCapHomeomorph m j).symm p.val.val 0
          else (actualCapHomeomorph m j).symm p.val.val 0 < cutAxis m + 1 := by
        rw [actualCapHomeomorph_inverse_axial]
        exact p.property
      have hb := (actualCapHomeomorph_mem_baseline_iff m j _ hx).mpr h
      rw [Homeomorph.apply_symm_apply] at hb
      exact p.val.property hb⟩, by
    change if j = 0 ∨ j = 2 then cutAxis m - 1 < (actualCapHomeomorph m j).symm p.val.val 0
      else (actualCapHomeomorph m j).symm p.val.val 0 < cutAxis m + 1
    rw [actualCapHomeomorph_inverse_axial]
    exact p.property⟩

/-- This is the restriction of the actual K/L homeomorphism, with genuine inverse and native subtype topology. -/
def actualCapFactorHomeomorph (m : ℕ) (j : Fin 4) : ActualSpatialCapFactor m j ≃ₜ ActualPlanarCapFactor m j where
  toFun := actualCapFactorForward m j
  invFun := actualCapFactorInverse m j
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    exact (actualCapHomeomorph m j).symm_apply_apply p.val.val
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    exact (actualCapHomeomorph m j).apply_symm_apply p.val.val
  continuous_toFun := (((actualCapHomeomorph m j).continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _
  continuous_invFun := (((actualCapHomeomorph m j).symm.continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _

def actualSpatialFactorCutMap (m : ℕ) (j : Fin 4) :
    C(DoubleTwistOverlapRetraction.PuncturedPlane, ActualSpatialCapFactor m j) where
  toFun p := ⟨planeSpatialMap m p, by
    change if j = 0 ∨ j = 2 then cutAxis m - 1 < cutAxis m else cutAxis m < cutAxis m + 1
    split_ifs <;> linarith⟩
  continuous_toFun := (planeSpatialMap m).continuous.subtype_mk _

def actualCapIsL (j : Fin 4) : Bool := if j = 0 ∨ j = 2 then true else false

/-- Whole written cut map agrees with the actual punctured-plane K/L map, including all nonlocal annular access points. -/
theorem actualCapFactorHomeomorph_cut (m : ℕ) (j : Fin 4) (p : DoubleTwistOverlapRetraction.PuncturedPlane) :
    actualCapFactorHomeomorph m j (actualSpatialFactorCutMap m j p) =
      actualUnrotatedFactorCutMap m j (actualPlaneCutUntwist m (actualCapIsL j) p) := by
  apply Subtype.ext
  apply Subtype.ext
  change actualCapHomeomorph m j (DoubleTwistOriginalUntwist.cutSpace m p.val) =
    DoubleTwistOriginalUntwist.cutSpace m (actualPlaneCutUntwist m (actualCapIsL j) p).val
  by_cases hs : j = 0 ∨ j = 2
  · simpa [actualCapHomeomorph, actualPlaneCutUntwist, actualCapIsL, hs,
      DoubleTwistOriginalUntwist.lUntwist_apply] using DoubleTwistOriginalUntwist.lForward_cut_formula m p.val
  · simpa [actualCapHomeomorph, actualPlaneCutUntwist, actualCapIsL, hs,
      DoubleTwistOriginalUntwist.kUntwist_apply] using DoubleTwistOriginalUntwist.kForward_cut_formula m p.val

@[simp] theorem actualCapFactorHomeomorph_cut_smallcircle (m : ℕ) (j k : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (z : Circle) :
    actualCapFactorHomeomorph m j (actualSpatialFactorCutMap m j (circleAtRadius k r hr hmax z)) =
      actualUnrotatedFactorCutMap m j (circleAtRadius k r hr hmax z) := by
  rw [actualCapFactorHomeomorph_cut, actualPlaneCutUntwist_smallcircle]

def actualPhysicalFactorReferenceCap (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    Path (actualSpatialFactorCutMap m j (circleAtRadius j r hr hmax actualReferencePhase))
      (actualSpatialFactorCutMap m j (circleAtRadius (actualCutNext j) r hr hmax actualReferencePhase)) where
  toFun t := ⟨actualReferenceCutArc m r hr hmax j t, actualReferenceCutArc_all_four_factors m r hr hmax j t⟩
  continuous_toFun := (actualReferenceCutArc m r hr hmax j).continuous.subtype_mk _
  source' := Subtype.ext (Path.source _)
  target' := Subtype.ext (Path.target _)

/-- Native forward path with its genuine proved endpoint casts. -/
def actualPhysicalFactorReferenceForward (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    Path (actualUnrotatedFactorCutMap m j (circleAtRadius j r hr hmax actualReferencePhase))
      (actualUnrotatedFactorCutMap m j (circleAtRadius (actualCutNext j) r hr hmax actualReferencePhase)) :=
  ((actualPhysicalFactorReferenceCap m j r hr hmax).map (actualCapFactorHomeomorph m j).continuous).cast
    (actualCapFactorHomeomorph_cut_smallcircle m j j r hr hmax actualReferencePhase).symm
    (actualCapFactorHomeomorph_cut_smallcircle m j (actualCutNext j) r hr hmax actualReferencePhase).symm

/-- Exact actual path equality between the original physical cap and the positive-z native planar cap. -/
theorem actualPhysicalFactorReferenceForward_eq (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    actualPhysicalFactorReferenceForward m j r hr hmax = actualFactorReferenceCap m j r hr hmax := by
  apply Path.ext
  funext t
  apply Subtype.ext
  apply Subtype.ext
  exact (actualPlanarReferenceCap_physical m j r hr hmax t).symm

theorem actualPhysicalFactorReferenceForward_homotopic (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    (actualPhysicalFactorReferenceForward m j r hr hmax).Homotopic (actualFactorCapConnector m j r hr hmax) := by
  rw [actualPhysicalFactorReferenceForward_eq]
  exact actualFactorReferenceCap_homotopic m j r hr hmax


private theorem actualBasedConnector_difference {X : Type*} [TopologicalSpace X] {b p q : X}
    (a a₀ : Path b p) (a' a₀' : Path b q) :
    FundamentalGroup.fromPath ⟦a.trans ((a₀.symm.trans a₀').trans a'.symm)⟧ =
      (FundamentalGroup.fromPath ⟦a'.trans a₀'.symm⟧)⁻¹ *
        FundamentalGroup.fromPath ⟦a.trans a₀.symm⟧ := by
  change Path.Homotopic.Quotient.mk (a.trans ((a₀.symm.trans a₀').trans a'.symm)) =
    (Path.Homotopic.Quotient.mk (a.trans a₀.symm)).trans
      (Path.Homotopic.Quotient.mk ((a'.trans a₀'.symm).symm))
  simp only [Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]

def actualPlaneReferenceCapBasedLoop (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    Path DoubleTwistOverlapRetraction.planeBasePoint DoubleTwistOverlapRetraction.planeBasePoint :=
  (actualMappedReferenceAccess m (actualCapIsL j) j r hr hmax).trans
    (((actualReferencePlanarAccess j r hr hmax).symm.trans
      (actualReferencePlanarAccess (actualCutNext j) r hr hmax)).trans
        (actualMappedReferenceAccess m (actualCapIsL j) (actualCutNext j) r hr hmax).symm)

/-- The exponent signs and order are native pi1 multiplication, which reverses physical traversal order. -/
theorem actualPlaneReferenceCapBasedLoop_class (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    FundamentalGroup.fromPath ⟦actualPlaneReferenceCapBasedLoop m j r hr hmax⟧ =
      (actualReferenceAccessDifferenceClass m (actualCapIsL j) (actualCutNext j) r hr hmax)⁻¹ *
        actualReferenceAccessDifferenceClass m (actualCapIsL j) j r hr hmax :=
  actualBasedConnector_difference _ _ _ _

def actualFactorMappedReferenceAccess (m : ℕ) (j k : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    Path (actualUnrotatedFactorCutMap m j DoubleTwistOverlapRetraction.planeBasePoint)
      (actualUnrotatedFactorCutMap m j (circleAtRadius k r hr hmax actualReferencePhase)) :=
  (actualMappedReferenceAccess m (actualCapIsL j) k r hr hmax).map
    (actualUnrotatedFactorCutMap m j).continuous

/-- Actual forward physical cap is based with the forward images of the unchanged original accesses. -/
def actualFactorBasedReferenceForwardLoop (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    Path (actualUnrotatedFactorCutMap m j DoubleTwistOverlapRetraction.planeBasePoint)
      (actualUnrotatedFactorCutMap m j DoubleTwistOverlapRetraction.planeBasePoint) :=
  (actualFactorMappedReferenceAccess m j j r hr hmax).trans
    ((actualPhysicalFactorReferenceForward m j r hr hmax).trans
      (actualFactorMappedReferenceAccess m j (actualCutNext j) r hr hmax).symm)

def actualFactorBasedReferenceConnectorLoop (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    Path (actualUnrotatedFactorCutMap m j DoubleTwistOverlapRetraction.planeBasePoint)
      (actualUnrotatedFactorCutMap m j DoubleTwistOverlapRetraction.planeBasePoint) :=
  (actualFactorMappedReferenceAccess m j j r hr hmax).trans
    ((actualFactorCapConnector m j r hr hmax).trans
      (actualFactorMappedReferenceAccess m j (actualCutNext j) r hr hmax).symm)

theorem actualFactorCapConnector_eq_cutmap (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    actualFactorCapConnector m j r hr hmax =
      (((actualReferencePlanarAccess j r hr hmax).symm.trans
        (actualReferencePlanarAccess (actualCutNext j) r hr hmax)).map
          (actualUnrotatedFactorCutMap m j).continuous) := by
  apply Path.ext
  funext t
  apply Subtype.ext
  change actualUnrotatedCapConnector m j r hr hmax t = _
  unfold actualUnrotatedCapConnector actualUnrotatedPlanarAccess
  rw [Path.map_symm, ← Path.map_trans]
  rfl

theorem actualFactorBasedReferenceConnectorLoop_eq_cutmap (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    actualFactorBasedReferenceConnectorLoop m j r hr hmax =
      (actualPlaneReferenceCapBasedLoop m j r hr hmax).map (actualUnrotatedFactorCutMap m j).continuous := by
  unfold actualFactorBasedReferenceConnectorLoop actualPlaneReferenceCapBasedLoop actualFactorMappedReferenceAccess
  rw [actualFactorCapConnector_eq_cutmap]
  simp only [Path.map_trans, Path.map_symm]

/-- Actual factor-based physical cap word, derived from the native factor homotopy and actual accesses. -/
theorem actualFactorBasedReferenceForwardLoop_class (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    FundamentalGroup.fromPath ⟦actualFactorBasedReferenceForwardLoop m j r hr hmax⟧ =
      FundamentalGroup.mapOfEq (actualUnrotatedFactorCutMap m j) rfl
        ((actualReferenceAccessDifferenceClass m (actualCapIsL j) (actualCutNext j) r hr hmax)⁻¹ *
          actualReferenceAccessDifferenceClass m (actualCapIsL j) j r hr hmax) := by
  have hh : (actualFactorBasedReferenceForwardLoop m j r hr hmax).Homotopic
      (actualFactorBasedReferenceConnectorLoop m j r hr hmax) :=
    (Path.Homotopic.refl _).hcomp ((actualPhysicalFactorReferenceForward_homotopic m j r hr hmax).hcomp
      (Path.Homotopic.refl _))
  have hm : FundamentalGroup.mapOfEq (actualUnrotatedFactorCutMap m j) rfl
      (FundamentalGroup.fromPath ⟦actualPlaneReferenceCapBasedLoop m j r hr hmax⟧) =
      FundamentalGroup.fromPath ⟦actualFactorBasedReferenceConnectorLoop m j r hr hmax⟧ := by
    rw [FundamentalGroup.mapOfEq_apply]
    change Path.Homotopic.Quotient.mk
      ((actualPlaneReferenceCapBasedLoop m j r hr hmax).map (actualUnrotatedFactorCutMap m j).continuous) =
        Path.Homotopic.Quotient.mk (actualFactorBasedReferenceConnectorLoop m j r hr hmax)
    exact congrArg Path.Homotopic.Quotient.mk (actualFactorBasedReferenceConnectorLoop_eq_cutmap m j r hr hmax).symm
  have hq : FundamentalGroup.fromPath ⟦actualFactorBasedReferenceForwardLoop m j r hr hmax⟧ =
      FundamentalGroup.fromPath ⟦actualFactorBasedReferenceConnectorLoop m j r hr hmax⟧ := Quotient.sound hh
  rw [hq, ← hm, actualPlaneReferenceCapBasedLoop_class]

/-- Literal native plane word for the four ordered physical caps, before original factor inverse and ambient SVK maps. -/
def actualPlaneReferenceCapWord (m : ℕ) : Fin 4 → DoubleTwistCutBoundaryAction.PlaneGroup :=
  ![(KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1 *
      KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 2) ^ (m : ℤ),
    (KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 0 *
      KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1) ^ (m : ℤ),
    (KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1 *
      KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 2) ^ (-(m : ℤ)),
    (KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 0 *
      KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1) ^ (-(m : ℤ))]

/-- All four actual based native cap words follow from the complete actual annular access dictionary. -/
theorem actualFactorBasedReferenceForwardLoop_all_words (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    FundamentalGroup.fromPath ⟦actualFactorBasedReferenceForwardLoop m j r hr hmax⟧ =
      FundamentalGroup.mapOfEq (actualUnrotatedFactorCutMap m j) rfl (actualPlaneReferenceCapWord m j) := by
  rw [actualFactorBasedReferenceForwardLoop_class]
  apply congrArg (FundamentalGroup.mapOfEq (actualUnrotatedFactorCutMap m j) rfl)
  fin_cases j
  · change (actualReferenceAccessDifferenceClass m true 1 r hr hmax)⁻¹ *
      actualReferenceAccessDifferenceClass m true 0 r hr hmax =
      (KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1 *
        KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 2) ^ (m : ℤ)
    have hL : actualReferenceAccessDifferenceClass m true 1 r hr hmax =
        (KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1 *
          KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 2) ^ (-(m : ℤ)) :=
      actualReferenceAccessDifferenceClass_L_inner m false r hr hmax
    rw [hL, actualReferenceAccessDifferenceClass_fixed m true 0 (Or.inl rfl)]
    simp only [zpow_neg, inv_inv, mul_one]
  · change (actualReferenceAccessDifferenceClass m false 2 r hr hmax)⁻¹ *
      actualReferenceAccessDifferenceClass m false 1 r hr hmax =
      (KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 0 *
        KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1) ^ (m : ℤ)
    rw [actualReferenceAccessDifferenceClass_K_outer m 2 (Or.inl rfl),
      actualReferenceAccessDifferenceClass_fixed m false 1 (Or.inr rfl)]
    simp only [zpow_neg, inv_inv, mul_one]
  · change (actualReferenceAccessDifferenceClass m true 3 r hr hmax)⁻¹ *
      actualReferenceAccessDifferenceClass m true 2 r hr hmax =
      (KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1 *
        KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 2) ^ (-(m : ℤ))
    have hL : actualReferenceAccessDifferenceClass m true 2 r hr hmax =
        (KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1 *
          KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 2) ^ (-(m : ℤ)) :=
      actualReferenceAccessDifferenceClass_L_inner m true r hr hmax
    rw [actualReferenceAccessDifferenceClass_fixed m true 3 (Or.inr rfl), hL]
    simp only [inv_one, one_mul]
  · change (actualReferenceAccessDifferenceClass m false 0 r hr hmax)⁻¹ *
      actualReferenceAccessDifferenceClass m false 3 r hr hmax =
      (KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 0 *
        KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1) ^ (-(m : ℤ))
    rw [actualReferenceAccessDifferenceClass_fixed m false 0 (Or.inl rfl),
      actualReferenceAccessDifferenceClass_K_outer m 3 (Or.inr rfl)]
    simp only [inv_one, one_mul]


@[simp] theorem actualCapFactorHomeomorph_base (m : ℕ) (j : Fin 4) :
    actualCapFactorHomeomorph m j (actualSpatialFactorCutMap m j DoubleTwistOverlapRetraction.planeBasePoint) =
      actualUnrotatedFactorCutMap m j DoubleTwistOverlapRetraction.planeBasePoint := by
  rw [actualCapFactorHomeomorph_cut, actualPlaneCutUntwist_base]

abbrev ActualSpatialCapGroup (m : ℕ) (j : Fin 4) :=
  FundamentalGroup (ActualSpatialCapFactor m j) (actualSpatialFactorCutMap m j DoubleTwistOverlapRetraction.planeBasePoint)
abbrev ActualPlanarCapGroup (m : ℕ) (j : Fin 4) :=
  FundamentalGroup (ActualPlanarCapFactor m j) (actualUnrotatedFactorCutMap m j DoubleTwistOverlapRetraction.planeBasePoint)

/-- Actual based pi1 isomorphism induced by the genuine factor homeomorphism and its genuine inverse. -/
def actualCapGroupEquiv (m : ℕ) (j : Fin 4) : ActualSpatialCapGroup m j ≃* ActualPlanarCapGroup m j := by
  let e := actualCapFactorHomeomorph m j
  let b := actualSpatialFactorCutMap m j DoubleTwistOverlapRetraction.planeBasePoint
  let c := actualUnrotatedFactorCutMap m j DoubleTwistOverlapRetraction.planeBasePoint
  let f : C(ActualSpatialCapFactor m j, ActualPlanarCapFactor m j) := e
  let k : C(ActualPlanarCapFactor m j, ActualSpatialCapFactor m j) := e.symm
  have hb : f b = c := actualCapFactorHomeomorph_base m j
  have hk : k c = b := by
    change e.symm c = b
    rw [← hb]
    exact e.symm_apply_apply b
  exact KnotHolonomy.Topology.FourPuncturedPlaneBasedMaps.basedGroupEquiv b c f hb k hk
    { toFun := fun q => q.2, continuous_toFun := continuous_snd,
      map_zero_left := fun p => (e.symm_apply_apply p).symm, map_one_left := fun _ => rfl }
    { toFun := fun q => q.2, continuous_toFun := continuous_snd,
      map_zero_left := fun p => (e.apply_symm_apply p).symm, map_one_left := fun _ => rfl }
    (fun _ => rfl) (fun _ => rfl)

theorem actualCapGroupEquiv_apply (m : ℕ) (j : Fin 4) (g : ActualSpatialCapGroup m j) :
    actualCapGroupEquiv m j g = FundamentalGroup.mapOfEq
      (actualCapFactorHomeomorph m j : C(ActualSpatialCapFactor m j, ActualPlanarCapFactor m j))
        (actualCapFactorHomeomorph_base m j) g := rfl

def actualCapPlaneGroupEquiv (m : ℕ) (j : Fin 4) :
    DoubleTwistCutBoundaryAction.PlaneGroup ≃* DoubleTwistCutBoundaryAction.PlaneGroup :=
  if j = 0 ∨ j = 2 then DoubleTwistCutBoundaryAction.lPlaneGroupEquiv m
    else DoubleTwistCutBoundaryAction.kPlaneGroupEquiv m

theorem actualCapPlaneGroupEquiv_apply (m : ℕ) (j : Fin 4) (g : DoubleTwistCutBoundaryAction.PlaneGroup) :
    actualCapPlaneGroupEquiv m j g = FundamentalGroup.mapOfEq
      (actualPlaneCutUntwist m (actualCapIsL j) : C(_, _)) (actualPlaneCutUntwist_base m (actualCapIsL j)) g := by
  by_cases hs : j = 0 ∨ j = 2
  · simp [actualCapPlaneGroupEquiv, actualPlaneCutUntwist, actualCapIsL, hs,
      DoubleTwistCutBoundaryAction.lPlaneGroupEquiv_apply]
  · simp [actualCapPlaneGroupEquiv, actualPlaneCutUntwist, actualCapIsL, hs,
      DoubleTwistCutBoundaryAction.kPlaneGroupEquiv_apply]

private theorem actualBasedMap_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {b : X} {c : Y} (f g : C(X, Y)) (hf : f b = c) (hg : g b = c) (hfg : f = g) :
    FundamentalGroup.mapOfEq f hf = FundamentalGroup.mapOfEq g hg := by
  subst g
  rfl

/-- Exact based cut-map triangle for the actual whole K/L factor maps. -/
theorem actualCapGroupEquiv_cut (m : ℕ) (j : Fin 4) (g : DoubleTwistCutBoundaryAction.PlaneGroup) :
    actualCapGroupEquiv m j (FundamentalGroup.mapOfEq (actualSpatialFactorCutMap m j) rfl g) =
      FundamentalGroup.mapOfEq (actualUnrotatedFactorCutMap m j) rfl (actualCapPlaneGroupEquiv m j g) := by
  rw [actualCapGroupEquiv_apply, actualCapPlaneGroupEquiv_apply]
  let physicalCut := actualSpatialFactorCutMap m j
  let planarCut := actualUnrotatedFactorCutMap m j
  let factorF : C(ActualSpatialCapFactor m j, ActualPlanarCapFactor m j) := actualCapFactorHomeomorph m j
  let planeF : C(DoubleTwistOverlapRetraction.PuncturedPlane, DoubleTwistOverlapRetraction.PuncturedPlane) :=
    actualPlaneCutUntwist m (actualCapIsL j)
  have hh : factorF.comp physicalCut = planarCut.comp planeF :=
    ContinuousMap.ext (fun p => actualCapFactorHomeomorph_cut m j p)
  have hl := KnotHolonomy.Topology.FourPuncturedPlaneBasedMaps.mapOfEq_comp
    (b := DoubleTwistOverlapRetraction.planeBasePoint) (c := physicalCut DoubleTwistOverlapRetraction.planeBasePoint)
    (f := physicalCut) (hf := rfl) (d := planarCut DoubleTwistOverlapRetraction.planeBasePoint)
    (k := factorF) (hk := actualCapFactorHomeomorph_base m j)
  have hr := KnotHolonomy.Topology.FourPuncturedPlaneBasedMaps.mapOfEq_comp
    (b := DoubleTwistOverlapRetraction.planeBasePoint) (c := DoubleTwistOverlapRetraction.planeBasePoint)
    (f := planeF) (hf := actualPlaneCutUntwist_base m (actualCapIsL j))
    (d := planarCut DoubleTwistOverlapRetraction.planeBasePoint) (k := planarCut) (hk := rfl)
  have he : (FundamentalGroup.mapOfEq factorF (actualCapFactorHomeomorph_base m j)).comp
      (FundamentalGroup.mapOfEq physicalCut rfl) =
      (FundamentalGroup.mapOfEq planarCut rfl).comp
        (FundamentalGroup.mapOfEq planeF (actualPlaneCutUntwist_base m (actualCapIsL j))) := by
    rw [← hl, ← hr]
    exact actualBasedMap_congr _ _ _ _ hh
  exact DFunLike.congr_fun he g

private theorem actualConjugate_product {G : Type*} [Group G] (g a b : G) :
    (g * a * g⁻¹) * (g * b * g⁻¹) = g * (a * b) * g⁻¹ := by group

/-- Frozen K inner meridians imply the actual left gate is fixed by the whole actual K map. -/
theorem actualKPlaneGate_fixed (m : ℕ) :
    DoubleTwistCutBoundaryAction.kPlaneGroupEquiv m
      (KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 0 *
        KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1) =
      KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 0 *
        KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1 := by
  rw [map_mul, DoubleTwistCutBoundaryAction.kPlaneGroupEquiv_meridianClass m 0 (Or.inl rfl),
    DoubleTwistCutBoundaryAction.kPlaneGroupEquiv_meridianClass m 1 (Or.inr rfl)]

/-- Actual L gate invariance follows from the proved two actual conjugated inner meridians. -/
theorem actualLPlaneGate_fixed (m : ℕ) :
    DoubleTwistCutBoundaryAction.lPlaneGroupEquiv m
      (KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1 *
        KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 2) =
      KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1 *
        KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 2 := by
  have h₁ : DoubleTwistCutBoundaryAction.lPlaneGroupEquiv m
      (KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1) =
      (KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1 *
        KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 2) ^ (m : ℤ) *
      KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1 *
      (KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1 *
        KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 2) ^ (-(m : ℤ)) :=
    DoubleTwistCutBoundaryWords.lPlaneGroupEquiv_meridian_word m false
  have h₂ : DoubleTwistCutBoundaryAction.lPlaneGroupEquiv m
      (KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 2) =
      (KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1 *
        KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 2) ^ (m : ℤ) *
      KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 2 *
      (KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1 *
        KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 2) ^ (-(m : ℤ)) :=
    DoubleTwistCutBoundaryWords.lPlaneGroupEquiv_meridian_word m true
  rw [map_mul, h₁, h₂]
  let g : DoubleTwistCutBoundaryAction.PlaneGroup :=
    KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1 * KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 2
  change (g ^ (m : ℤ) * KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1 * g ^ (-(m : ℤ))) *
    (g ^ (m : ℤ) * KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 2 * g ^ (-(m : ℤ))) = g
  have hc : Commute (g ^ (m : ℤ)) g := (Commute.refl g).zpow_left (m : ℤ)
  simp only [zpow_neg]
  calc
    _ = g ^ (m : ℤ) * g * (g ^ (m : ℤ))⁻¹ :=
      actualConjugate_product (g ^ (m : ℤ))
        (KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1)
        (KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 2)
    _ = g * (g ^ (m : ℤ) * (g ^ (m : ℤ))⁻¹) := by rw [hc.eq, mul_assoc]
    _ = g := by simp

/-- Every actual native cap word is fixed by its selected whole plane map, including negative exponents. -/
theorem actualCapPlaneGroupEquiv_word_fixed (m : ℕ) (j : Fin 4) :
    actualCapPlaneGroupEquiv m j (actualPlaneReferenceCapWord m j) = actualPlaneReferenceCapWord m j := by
  fin_cases j
  · change DoubleTwistCutBoundaryAction.lPlaneGroupEquiv m
      ((KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1 *
        KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 2) ^ (m : ℤ)) = _
    rw [map_zpow, actualLPlaneGate_fixed]
    rfl
  · change DoubleTwistCutBoundaryAction.kPlaneGroupEquiv m
      ((KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 0 *
        KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1) ^ (m : ℤ)) = _
    rw [map_zpow, actualKPlaneGate_fixed]
    rfl
  · change DoubleTwistCutBoundaryAction.lPlaneGroupEquiv m
      ((KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1 *
        KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 2) ^ (-(m : ℤ))) = _
    rw [map_zpow, actualLPlaneGate_fixed]
    rfl
  · change DoubleTwistCutBoundaryAction.kPlaneGroupEquiv m
      ((KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 0 *
        KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1) ^ (-(m : ℤ))) = _
    rw [map_zpow, actualKPlaneGate_fixed]
    rfl

def actualPhysicalFactorReferenceAccess (m : ℕ) (j k : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    Path (actualSpatialFactorCutMap m j DoubleTwistOverlapRetraction.planeBasePoint)
      (actualSpatialFactorCutMap m j (circleAtRadius k r hr hmax actualReferencePhase)) :=
  (actualReferencePlanarAccess k r hr hmax).map (actualSpatialFactorCutMap m j).continuous

def actualPhysicalFactorBasedReferenceLoop (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    Path (actualSpatialFactorCutMap m j DoubleTwistOverlapRetraction.planeBasePoint)
      (actualSpatialFactorCutMap m j DoubleTwistOverlapRetraction.planeBasePoint) :=
  (actualPhysicalFactorReferenceAccess m j j r hr hmax).trans
    ((actualPhysicalFactorReferenceCap m j r hr hmax).trans
      (actualPhysicalFactorReferenceAccess m j (actualCutNext j) r hr hmax).symm)

theorem actualPhysicalFactorReferenceAccess_forward (m : ℕ) (j k : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    ((actualPhysicalFactorReferenceAccess m j k r hr hmax).map (actualCapFactorHomeomorph m j).continuous).cast
      (actualCapFactorHomeomorph_base m j).symm
      (actualCapFactorHomeomorph_cut_smallcircle m j k r hr hmax actualReferencePhase).symm =
      actualFactorMappedReferenceAccess m j k r hr hmax := by
  apply Path.ext
  funext t
  exact actualCapFactorHomeomorph_cut m j (actualReferencePlanarAccess k r hr hmax t)

theorem actualPhysicalFactorBasedReferenceLoop_forward (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    ((actualPhysicalFactorBasedReferenceLoop m j r hr hmax).map (actualCapFactorHomeomorph m j).continuous).cast
      (actualCapFactorHomeomorph_base m j).symm (actualCapFactorHomeomorph_base m j).symm =
        actualFactorBasedReferenceForwardLoop m j r hr hmax := by
  unfold actualPhysicalFactorBasedReferenceLoop
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
  rw [Path.cast_trans _ _ (actualCapFactorHomeomorph_base m j).symm
    (actualCapFactorHomeomorph_cut_smallcircle m j j r hr hmax actualReferencePhase).symm
    (actualCapFactorHomeomorph_base m j).symm]
  rw [Path.cast_trans _ _ (actualCapFactorHomeomorph_cut_smallcircle m j j r hr hmax actualReferencePhase).symm
    (actualCapFactorHomeomorph_cut_smallcircle m j (actualCutNext j) r hr hmax actualReferencePhase).symm
    (actualCapFactorHomeomorph_base m j).symm, Path.cast_symm]
  rw [actualPhysicalFactorReferenceAccess_forward, actualPhysicalFactorReferenceAccess_forward]
  rfl

theorem actualCapGroupEquiv_physical_reference (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    actualCapGroupEquiv m j (FundamentalGroup.fromPath ⟦actualPhysicalFactorBasedReferenceLoop m j r hr hmax⟧) =
      FundamentalGroup.fromPath ⟦actualFactorBasedReferenceForwardLoop m j r hr hmax⟧ := by
  rw [actualCapGroupEquiv_apply, FundamentalGroup.mapOfEq_apply]
  change Path.Homotopic.Quotient.mk
    (((actualPhysicalFactorBasedReferenceLoop m j r hr hmax).map (actualCapFactorHomeomorph m j).continuous).cast
      (actualCapFactorHomeomorph_base m j).symm (actualCapFactorHomeomorph_base m j).symm) =
      Path.Homotopic.Quotient.mk (actualFactorBasedReferenceForwardLoop m j r hr hmax)
  exact congrArg Path.Homotopic.Quotient.mk (actualPhysicalFactorBasedReferenceLoop_forward m j r hr hmax)

/-- Actual original factor-based cap word: the whole-map inverse is discharged by gate invariance and native pi1 injectivity. -/
theorem actualPhysicalFactorBasedReferenceLoop_all_words (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    FundamentalGroup.fromPath ⟦actualPhysicalFactorBasedReferenceLoop m j r hr hmax⟧ =
      FundamentalGroup.mapOfEq (actualSpatialFactorCutMap m j) rfl (actualPlaneReferenceCapWord m j) := by
  apply (actualCapGroupEquiv m j).injective
  rw [actualCapGroupEquiv_physical_reference, actualFactorBasedReferenceForwardLoop_all_words,
    actualCapGroupEquiv_cut, actualCapPlaneGroupEquiv_word_fixed]


def actualSpatialFactorInclusion (m : ℕ) (j : Fin 4) : C(ActualSpatialCapFactor m j, SpatialComplement m) where
  toFun := Subtype.val
  continuous_toFun := continuous_subtype_val

theorem actualSpatialFactorInclusion_base (m : ℕ) (j : Fin 4) :
    actualSpatialFactorInclusion m j (actualSpatialFactorCutMap m j DoubleTwistOverlapRetraction.planeBasePoint) =
      coverBasePoint m := planeSpatialMap_base m

def actualReferenceSpatialAccessAt (m : ℕ) (k : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    Path (coverBasePoint m) (actualReferenceCutPoint m r hr hmax k) :=
  ((actualReferencePlanarAccess k r hr hmax).map (planeSpatialMap m).continuous).cast
    (planeSpatialMap_base m).symm rfl

def actualSpatialReferenceCapBasedLoop (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    Path (coverBasePoint m) (coverBasePoint m) :=
  (actualReferenceSpatialAccessAt m j r hr hmax).trans
    ((actualReferenceCutArc m r hr hmax j).trans
      (actualReferenceSpatialAccessAt m (actualCutNext j) r hr hmax).symm)

theorem actualPhysicalFactorBasedReferenceLoop_spatial (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    ((actualPhysicalFactorBasedReferenceLoop m j r hr hmax).map (actualSpatialFactorInclusion m j).continuous).cast
      (actualSpatialFactorInclusion_base m j).symm (actualSpatialFactorInclusion_base m j).symm =
        actualSpatialReferenceCapBasedLoop m j r hr hmax := by
  unfold actualPhysicalFactorBasedReferenceLoop
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
  rw [Path.cast_trans _ _ (actualSpatialFactorInclusion_base m j).symm rfl
    (actualSpatialFactorInclusion_base m j).symm]
  rw [Path.cast_trans _ _ rfl rfl (actualSpatialFactorInclusion_base m j).symm, Path.cast_symm]
  rfl

/-- The actual ambient cap class is the original cut-plane map of the directly proved cap word. -/
theorem actualSpatialReferenceCapBasedLoop_class (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    FundamentalGroup.fromPath ⟦actualSpatialReferenceCapBasedLoop m j r hr hmax⟧ =
      FundamentalGroup.mapOfEq (planeSpatialMap m) (planeSpatialMap_base m) (actualPlaneReferenceCapWord m j) := by
  have hm : FundamentalGroup.mapOfEq (actualSpatialFactorInclusion m j) (actualSpatialFactorInclusion_base m j)
      (FundamentalGroup.fromPath ⟦actualPhysicalFactorBasedReferenceLoop m j r hr hmax⟧) =
      FundamentalGroup.fromPath ⟦actualSpatialReferenceCapBasedLoop m j r hr hmax⟧ := by
    rw [FundamentalGroup.mapOfEq_apply]
    change Path.Homotopic.Quotient.mk
      (((actualPhysicalFactorBasedReferenceLoop m j r hr hmax).map (actualSpatialFactorInclusion m j).continuous).cast
        (actualSpatialFactorInclusion_base m j).symm (actualSpatialFactorInclusion_base m j).symm) =
      Path.Homotopic.Quotient.mk (actualSpatialReferenceCapBasedLoop m j r hr hmax)
    exact congrArg Path.Homotopic.Quotient.mk (actualPhysicalFactorBasedReferenceLoop_spatial m j r hr hmax)
  have hc := KnotHolonomy.Topology.FourPuncturedPlaneBasedMaps.mapOfEq_comp
    (b := DoubleTwistOverlapRetraction.planeBasePoint)
    (c := actualSpatialFactorCutMap m j DoubleTwistOverlapRetraction.planeBasePoint)
    (f := actualSpatialFactorCutMap m j) (hf := rfl) (d := coverBasePoint m)
    (k := actualSpatialFactorInclusion m j) (hk := actualSpatialFactorInclusion_base m j)
  have hfun : (actualSpatialFactorInclusion m j).comp (actualSpatialFactorCutMap m j) = planeSpatialMap m :=
    ContinuousMap.ext (fun _ => rfl)
  have he := actualBasedMap_congr
    ((actualSpatialFactorInclusion m j).comp (actualSpatialFactorCutMap m j)) (planeSpatialMap m)
    (actualSpatialFactorInclusion_base m j) (planeSpatialMap_base m) hfun
  have hcomp := hc.symm.trans he
  rw [← hm, actualPhysicalFactorBasedReferenceLoop_all_words]
  exact DFunLike.congr_fun hcomp (actualPlaneReferenceCapWord m j)

private theorem actualQuotient_symm_trans_rest {X : Type*} [TopologicalSpace X] {a b c : X}
    (q : Path.Homotopic.Quotient a b) (r : Path.Homotopic.Quotient b c) :
    q.symm.trans (q.trans r) = r := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

private theorem actualBasedFourCap_decomposition {X : Type*} [TopologicalSpace X] {b p₀ p₁ p₂ p₃ : X}
    (a₀ : Path b p₀) (a₁ : Path b p₁) (a₂ : Path b p₂) (a₃ : Path b p₃)
    (f₀ : Path p₀ p₁) (f₁ : Path p₁ p₂) (f₂ : Path p₂ p₃) (f₃ : Path p₃ p₀) :
    FundamentalGroup.fromPath ⟦a₀.trans ((((f₀.trans f₁).trans f₂).trans f₃).trans a₀.symm)⟧ =
      FundamentalGroup.fromPath ⟦a₃.trans (f₃.trans a₀.symm)⟧ *
      FundamentalGroup.fromPath ⟦a₂.trans (f₂.trans a₃.symm)⟧ *
      FundamentalGroup.fromPath ⟦a₁.trans (f₁.trans a₂.symm)⟧ *
      FundamentalGroup.fromPath ⟦a₀.trans (f₀.trans a₁.symm)⟧ := by
  change Path.Homotopic.Quotient.mk (a₀.trans ((((f₀.trans f₁).trans f₂).trans f₃).trans a₀.symm)) =
    (Path.Homotopic.Quotient.mk (a₀.trans (f₀.trans a₁.symm))).trans
      ((Path.Homotopic.Quotient.mk (a₁.trans (f₁.trans a₂.symm))).trans
        ((Path.Homotopic.Quotient.mk (a₂.trans (f₂.trans a₃.symm))).trans
          (Path.Homotopic.Quotient.mk (a₃.trans (f₃.trans a₀.symm)))))
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, actualQuotient_symm_trans_rest]

def actualReferenceExplicitFourArcLoop (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    Path (actualReferenceCutPoint m r hr hmax 0) (actualReferenceCutPoint m r hr hmax 0) :=
  (((actualReferenceCutArc m r hr hmax 0).trans (actualReferenceCutArc m r hr hmax 1)).trans
    (actualReferenceCutArc m r hr hmax 2)).trans (actualReferenceCutArc m r hr hmax 3)

/-- Original concat padding is removed by native relative-endpoint homotopy; all four actual seam casts are retained. -/
theorem actualReferenceFourArcLoop_homotopic_explicit (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    (actualReferenceFourArcLoop m r hr hmax).Homotopic (actualReferenceExplicitFourArcLoop m r hr hmax) := by
  unfold actualReferenceFourArcLoop actualReferenceExplicitFourArcLoop
  simp only [Path.concat_succ, Path.concat_zero]
  change (((((Path.refl (actualReferenceCutPoint m r hr hmax 0)).trans
    (actualReferenceCutArc m r hr hmax 0)).trans (actualReferenceCutArc m r hr hmax 1)).trans
      (actualReferenceCutArc m r hr hmax 2)).trans (actualReferenceCutArc m r hr hmax 3)).Homotopic _
  exact (((Path.Homotopic.refl_trans (actualReferenceCutArc m r hr hmax 0)).hcomp
    (Path.Homotopic.refl (actualReferenceCutArc m r hr hmax 1))).hcomp
      (Path.Homotopic.refl (actualReferenceCutArc m r hr hmax 2))).hcomp
        (Path.Homotopic.refl (actualReferenceCutArc m r hr hmax 3))

/-- Exact actual based closed reference loop is the reversed native group product of its four physical based caps. -/
theorem actualReferenceSpatialClass_four_cap_product (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    actualReferenceSpatialClass m r hr hmax =
      FundamentalGroup.fromPath ⟦actualSpatialReferenceCapBasedLoop m 3 r hr hmax⟧ *
      FundamentalGroup.fromPath ⟦actualSpatialReferenceCapBasedLoop m 2 r hr hmax⟧ *
      FundamentalGroup.fromPath ⟦actualSpatialReferenceCapBasedLoop m 1 r hr hmax⟧ *
      FundamentalGroup.fromPath ⟦actualSpatialReferenceCapBasedLoop m 0 r hr hmax⟧ := by
  have hh : (actualBasedReferenceLoop m r hr hmax).Homotopic
      ((actualReferenceSpatialAccessAt m 0 r hr hmax).trans
        ((actualReferenceExplicitFourArcLoop m r hr hmax).trans (actualReferenceSpatialAccessAt m 0 r hr hmax).symm)) :=
    (Path.Homotopic.refl _).hcomp ((actualReferenceFourArcLoop_homotopic_explicit m r hr hmax).hcomp
      (Path.Homotopic.refl _))
  have hq : actualReferenceSpatialClass m r hr hmax =
      FundamentalGroup.fromPath ⟦(actualReferenceSpatialAccessAt m 0 r hr hmax).trans
        ((actualReferenceExplicitFourArcLoop m r hr hmax).trans (actualReferenceSpatialAccessAt m 0 r hr hmax).symm)⟧ :=
    Quotient.sound hh
  rw [hq]
  exact actualBasedFourCap_decomposition
    (actualReferenceSpatialAccessAt m 0 r hr hmax) (actualReferenceSpatialAccessAt m 1 r hr hmax)
    (actualReferenceSpatialAccessAt m 2 r hr hmax) (actualReferenceSpatialAccessAt m 3 r hr hmax)
    (actualReferenceCutArc m r hr hmax 0) (actualReferenceCutArc m r hr hmax 1)
    (actualReferenceCutArc m r hr hmax 2) (actualReferenceCutArc m r hr hmax 3)


theorem actualLeftWord_eq_originalCutWord (m : ℕ) (j : Fin 4) :
    actualLeftWord m j = DoubleTwistCutBoundaryWords.originalLeftCutWord m j := by
  exact DoubleTwistCutBoundaryWords.originalLeftPi1EquivFree_cut_word m j

/-- Original based plane map followed by the actual spatial van Kampen equivalence. -/
def actualSpatialCutPresentedHom (m : ℕ) : DoubleTwistCutBoundaryAction.PlaneGroup →* CutPresented m :=
  (spatialPi1EquivCutPresented m).toMonoidHom.comp (FundamentalGroup.mapOfEq (planeSpatialMap m) (planeSpatialMap_base m))

/-- All actual original cut meridian images in the unchanged actual presentation. -/
theorem actualSpatialCutPresentedHom_meridian (m : ℕ) (j : Fin 4) :
    actualSpatialCutPresentedHom m (KnotHolonomy.Topology.FourPuncturedPlane.meridianClass j) =
      ![cutA m, cutB m,
        (cutP m)^m * (cutB m)⁻¹ * ((cutP m)^m)⁻¹,
        (cutP m)^m * (cutA m)⁻¹ * ((cutP m)^m)⁻¹] j := by
  change spatialPi1EquivCutPresented m (FundamentalGroup.mapOfEq (planeSpatialMap m) (planeSpatialMap_base m)
    (KnotHolonomy.Topology.FourPuncturedPlane.meridianClass j)) = _
  rw [← spatialCutMeridian_eq_planar, spatialPi1EquivCutPresented_cut, actualLeftWord_eq_originalCutWord]
  fin_cases j <;> simp [DoubleTwistCutBoundaryWords.originalLeftCutWord, cutA, cutB, cutP, PresentedGroup.of]

theorem actualSpatialCutPresentedHom_leftGate (m : ℕ) :
    actualSpatialCutPresentedHom m (KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 0 *
      KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1) = cutP m := by
  rw [map_mul, actualSpatialCutPresentedHom_meridian m 0, actualSpatialCutPresentedHom_meridian m 1]
  rfl

/-- The genuine two inner punctures give the unchanged right gate, using the actual original cut relations. -/
theorem actualSpatialCutPresentedHom_rightGate (m : ℕ) :
    actualSpatialCutPresentedHom m (KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1 *
      KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 2) = cutQ m := by
  rw [map_mul, actualSpatialCutPresentedHom_meridian m 1, actualSpatialCutPresentedHom_meridian m 2]
  change cutB m * ((cutP m)^m * (cutB m)⁻¹ * ((cutP m)^m)⁻¹) = cutQ m
  have hc : Commute ((cutQ m)^m) (cutQ m) := (Commute.refl (cutQ m)).pow_left m
  calc
    _ = ((cutQ m)^m * (cutC m)⁻¹ * ((cutQ m)^m)⁻¹) *
        ((cutQ m)^m * (cutD m)⁻¹ * ((cutQ m)^m)⁻¹) :=
      congrArg₂ (fun a b : CutPresented m => a * b) (cut_relation1 m) (cut_relation2 m)
    _ = (cutQ m)^m * ((cutC m)⁻¹ * (cutD m)⁻¹) * ((cutQ m)^m)⁻¹ :=
      actualConjugate_product ((cutQ m)^m) (cutC m)⁻¹ (cutD m)⁻¹
    _ = (cutQ m)^m * cutQ m * ((cutQ m)^m)⁻¹ := rfl
    _ = cutQ m * ((cutQ m)^m * ((cutQ m)^m)⁻¹) := by rw [hc.eq, mul_assoc]
    _ = cutQ m := by simp

/-- Each actual original physical cap has its proved presented gate word with the actual orientation. -/
theorem actualSpatialCutPresentedHom_cap_word (m : ℕ) (j : Fin 4) :
    actualSpatialCutPresentedHom m (actualPlaneReferenceCapWord m j) =
      ![(cutQ m)^m, (cutP m)^m, ((cutQ m)^m)⁻¹, ((cutP m)^m)⁻¹] j := by
  fin_cases j
  · change actualSpatialCutPresentedHom m
      ((KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1 *
        KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 2) ^ (m : ℤ)) = (cutQ m)^m
    rw [map_zpow, actualSpatialCutPresentedHom_rightGate, zpow_natCast]
  · change actualSpatialCutPresentedHom m
      ((KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 0 *
        KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1) ^ (m : ℤ)) = (cutP m)^m
    rw [map_zpow, actualSpatialCutPresentedHom_leftGate, zpow_natCast]
  · change actualSpatialCutPresentedHom m
      ((KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1 *
        KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 2) ^ (-(m : ℤ))) = ((cutQ m)^m)⁻¹
    rw [map_zpow, actualSpatialCutPresentedHom_rightGate, zpow_neg, zpow_natCast]
  · change actualSpatialCutPresentedHom m
      ((KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 0 *
        KnotHolonomy.Topology.FourPuncturedPlane.meridianClass 1) ^ (-(m : ℤ))) = ((cutP m)^m)⁻¹
    rw [map_zpow, actualSpatialCutPresentedHom_leftGate, zpow_neg, zpow_natCast]

/-- Actual same-basepoint closed reference loop, constructed in the original spatial complement, has the literal model longitude word. -/
theorem actualReferenceSpatialClass_word (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) :
    spatialPi1EquivCutPresented m (actualReferenceSpatialClass m r hr hmax) = modelCutWord m := by
  rw [actualReferenceSpatialClass_four_cap_product]
  simp only [map_mul, actualSpatialReferenceCapBasedLoop_class]
  change actualSpatialCutPresentedHom m (actualPlaneReferenceCapWord m 3) *
    actualSpatialCutPresentedHom m (actualPlaneReferenceCapWord m 2) *
    actualSpatialCutPresentedHom m (actualPlaneReferenceCapWord m 1) *
    actualSpatialCutPresentedHom m (actualPlaneReferenceCapWord m 0) = modelCutWord m
  rw [actualSpatialCutPresentedHom_cap_word m 3, actualSpatialCutPresentedHom_cap_word m 2,
    actualSpatialCutPresentedHom_cap_word m 1, actualSpatialCutPresentedHom_cap_word m 0]
  exact reversed_gate_product m


open KnotNormalFrame KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood KnotHolonomy.Geometry
open KnotHolonomy.Unknotting

/-- The original positive source on each actual cut interval. -/
def actualReferenceCoreSource (m : ℕ) (j : Fin 4) (t : unitInterval) : Circle :=
  actualSpatialSourceLoop m (Icc.convexComb
    (spatialCutCycleParameter m j.castSucc) (spatialCutCycleParameter m j.succ) t)

/-- The genuine positive sphere image of the reference family, including radius zero. -/
def actualReferenceSphere (m : ℕ) (r : ℝ) (j : Fin 4) (t : unitInterval) : SphereChart.S3 :=
  OrientedSphereChart.embedding (actualReferenceArcRaw m r j t)

theorem actualReferenceSphere_joint_continuous (m : ℕ) (j : Fin 4) :
    Continuous (fun q : unitInterval × ℝ => actualReferenceSphere m q.2 j q.1) := by
  change Continuous (fun q : unitInterval × ℝ =>
    OrientedSphereChart.chartMap (actualReferenceArcRaw m q.2 j q.1))
  have hswap : Continuous (fun q : unitInterval × ℝ => (q.2, q.1)) :=
    continuous_snd.prodMk continuous_fst
  have hraw := (actualReferenceArcRaw_joint_continuous m j).comp hswap
  have hsphere := OrientedSphereChart.chartMap_isEmbedding.continuous.comp hraw
  simpa only [Function.comp_def] using hsphere

@[simp] theorem actualReferenceSphere_zero (m : ℕ) (j : Fin 4) (t : unitInterval) :
    actualReferenceSphere m 0 j t = positiveRepresentative m (actualReferenceCoreSource m j t) := by
  rw [actualReferenceSphere, actualReferenceArcRaw_zero]
  rfl

/-- Actual membership domain for the SAME original tubular homeomorphism. -/
def actualReferenceTubeParameterDomain (m : ℕ) (j : Fin 4) : Set (unitInterval × ℝ) :=
  {q | actualReferenceSphere m q.2 j q.1 ∈ (tubularHomeomorph (positiveRepresentative m)).target}

theorem actualReferenceTubeParameterDomain_isOpen (m : ℕ) (j : Fin 4) :
    IsOpen (actualReferenceTubeParameterDomain m j) :=
  (tubularHomeomorph (positiveRepresentative m)).open_target.preimage
    (actualReferenceSphere_joint_continuous m j)

theorem actualReferenceTubeParameterDomain_zero (m : ℕ) (j : Fin 4) (t : unitInterval) :
    (t, (0 : ℝ)) ∈ actualReferenceTubeParameterDomain m j := by
  change actualReferenceSphere m 0 j t ∈ (tubularHomeomorph (positiveRepresentative m)).target
  rw [actualReferenceSphere_zero]
  have hz := normalParameterDomain_zero m (actualReferenceCoreSource m j t)
  change positiveParallel m 0 (actualReferenceCoreSource m j t) ∈
    (tubularHomeomorph (positiveRepresentative m)).target at hz
  simpa only [positiveParallel_zero] using hz

/-- A compact parameter family has a proved uniform open strip; no tube bound is assumed. -/
theorem actualCompact_parameter_strip {A : Type*} [MetricSpace A] [CompactSpace A]
    (U : Set (A × ℝ)) (hU : IsOpen U) (h0 : ∀ a : A, (a, (0 : ℝ)) ∈ U) :
    ∃ ε > 0, ∀ (a : A) (r : ℝ), |r| ≤ ε → (a, r) ∈ U := by
  have hc : IsCompact ((univ : Set A).prod ({0} : Set ℝ)) :=
    isCompact_univ.prod isCompact_singleton
  have hs : (univ : Set A).prod ({0} : Set ℝ) ⊆ U := by
    rintro ⟨a, r⟩ ⟨_, hr⟩
    have hr0 : r = 0 := mem_singleton_iff.mp hr
    subst r
    exact h0 a
  obtain ⟨ε, hε, hsub⟩ := hc.exists_thickening_subset_open hU hs
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro a r hr
  apply hsub
  apply Metric.mem_thickening_iff.mpr
  refine ⟨(a, (0 : ℝ)), ⟨mem_univ a, by simp⟩, ?_⟩
  simpa [Prod.dist_eq, Real.dist_eq] using lt_of_le_of_lt hr (half_lt_self hε)

/-- All four literal reference caps simultaneously lie in the SAME actual tube at every sufficiently small radius. -/
theorem exists_actualReferenceTubeRadius (m : ℕ) :
    ∃ ε > 0, ∀ (j : Fin 4) (t : unitInterval) (r : ℝ), |r| ≤ ε →
      actualReferenceSphere m r j t ∈ (tubularHomeomorph (positiveRepresentative m)).target := by
  have each (j : Fin 4) := actualCompact_parameter_strip (actualReferenceTubeParameterDomain m j)
    (actualReferenceTubeParameterDomain_isOpen m j) (actualReferenceTubeParameterDomain_zero m j)
  obtain ⟨a, ha, h0⟩ := each 0
  obtain ⟨b, hb, h1⟩ := each 1
  obtain ⟨c, hc, h2⟩ := each 2
  obtain ⟨d, hd, h3⟩ := each 3
  refine ⟨min (min a b) (min c d), lt_min (lt_min ha hb) (lt_min hc hd), ?_⟩
  intro j t r hr
  fin_cases j
  · exact h0 t r (hr.trans ((min_le_left _ _).trans (min_le_left _ _)))
  · exact h1 t r (hr.trans ((min_le_left _ _).trans (min_le_right _ _)))
  · exact h2 t r (hr.trans ((min_le_right _ _).trans (min_le_left _ _)))
  · exact h3 t r (hr.trans ((min_le_right _ _).trans (min_le_right _ _)))

def actualReferenceTubeRadius (m : ℕ) : ℝ := (exists_actualReferenceTubeRadius m).choose

theorem actualReferenceTubeRadius_pos (m : ℕ) : 0 < actualReferenceTubeRadius m :=
  (exists_actualReferenceTubeRadius m).choose_spec.1

theorem actualReferenceTubeRadius_spec (m : ℕ) (j : Fin 4) (t : unitInterval) (r : ℝ)
    (hr : |r| ≤ actualReferenceTubeRadius m) :
    actualReferenceSphere m r j t ∈ (tubularHomeomorph (positiveRepresentative m)).target :=
  (exists_actualReferenceTubeRadius m).choose_spec.2 j t r hr

/-- Actual inverse coordinates; radius zero is retained for the core homotopy. -/
def actualReferenceSourceCoordinates (m : ℕ) (j : Fin 4) (q : unitInterval × ℝ) : KnotTubeMap.Source :=
  (tubularHomeomorph (positiveRepresentative m)).symm (actualReferenceSphere m q.2 j q.1)

theorem actualReferenceSourceCoordinates_continuousOn (m : ℕ) (j : Fin 4) :
    ContinuousOn (actualReferenceSourceCoordinates m j) (actualReferenceTubeParameterDomain m j) :=
  (tubularHomeomorph (positiveRepresentative m)).continuousOn_symm.comp
    (actualReferenceSphere_joint_continuous m j).continuousOn (fun _ h => h)

@[simp] theorem actualReferenceSourceCoordinates_zero (m : ℕ) (j : Fin 4) (t : unitInterval) :
    actualReferenceSourceCoordinates m j (t, 0) = (actualReferenceCoreSource m j t, (0 : E2)) := by
  change (tubularHomeomorph (positiveRepresentative m)).symm (actualReferenceSphere m 0 j t) = _
  rw [actualReferenceSphere_zero, ← positiveParallel_zero m (actualReferenceCoreSource m j t)]
  exact sourceCoordinatesFamily_zero m (actualReferenceCoreSource m j t)

theorem actualReferenceSphere_not_mem_knot (m : ℕ) (r : ℝ) (hr : 0 < r)
    (j : Fin 4) (t : unitInterval) : actualReferenceSphere m r j t ∉ range (positiveRepresentative m) := by
  rintro ⟨s, hs⟩
  change OrientedSphereChart.chartMap (circleCurve m s) =
    OrientedSphereChart.chartMap (actualReferenceArcRaw m r j t) at hs
  exact actualReferenceArcRaw_not_mem_curve m r hr j t
    ⟨s, OrientedSphereChart.chartMap_injective hs⟩

/-- The actual normal coordinate is nonzero by knot avoidance and the SAME tube inverse, not by an assumed frame. -/
theorem actualReferenceSourceCoordinates_normal_ne_zero (m : ℕ) (r : ℝ) (hr : 0 < r)
    (j : Fin 4) (t : unitInterval) (ht : (t, r) ∈ actualReferenceTubeParameterDomain m j) :
    (actualReferenceSourceCoordinates m j (t, r)).2 ≠ (0 : E2) := by
  intro hz
  have hi := (tubularHomeomorph (positiveRepresentative m)).right_inv ht
  change tubeMap (positiveRepresentative m) (actualReferenceSourceCoordinates m j (t, r)) =
    actualReferenceSphere m r j t at hi
  have hcoord : actualReferenceSourceCoordinates m j (t, r) =
      ((actualReferenceSourceCoordinates m j (t, r)).1, (0 : E2)) := Prod.ext rfl hz
  rw [hcoord, tubeMap_zero] at hi
  exact actualReferenceSphere_not_mem_knot m r hr j t
    ⟨(actualReferenceSourceCoordinates m j (t, r)).1, hi⟩


/-- A concrete positive reference radius meets the original tube, parallel and puncture bounds simultaneously. -/
def actualReferenceComparisonRadius (m : ℕ) : ℝ :=
  min (min (actualReferenceTubeRadius m) (parallelRadiusBound m))
    KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius / 2

theorem actualReferenceComparisonRadius_pos (m : ℕ) : 0 < actualReferenceComparisonRadius m := by
  apply half_pos
  apply lt_min
  · exact lt_min (actualReferenceTubeRadius_pos m) (parallelRadiusBound_pos m)
  · norm_num [KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius]

theorem actualReferenceComparisonRadius_le_min (m : ℕ) :
    actualReferenceComparisonRadius m ≤ min (min (actualReferenceTubeRadius m) (parallelRadiusBound m))
      KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius := by
  have h := actualReferenceComparisonRadius_pos m
  unfold actualReferenceComparisonRadius at *
  linarith

theorem actualReferenceComparisonRadius_le_tube (m : ℕ) :
    actualReferenceComparisonRadius m ≤ actualReferenceTubeRadius m :=
  (actualReferenceComparisonRadius_le_min m).trans ((min_le_left _ _).trans (min_le_left _ _))

theorem actualReferenceComparisonRadius_le_parallel (m : ℕ) :
    actualReferenceComparisonRadius m ≤ parallelRadiusBound m :=
  (actualReferenceComparisonRadius_le_min m).trans ((min_le_left _ _).trans (min_le_right _ _))

theorem actualReferenceComparisonRadius_le_puncture (m : ℕ) :
    actualReferenceComparisonRadius m ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius :=
  (actualReferenceComparisonRadius_le_min m).trans (min_le_right _ _)

/-- The radius contraction stays inside every actual bound, including radius zero. -/
def actualReferenceCoreRadius (m : ℕ) (u : unitInterval) : ℝ :=
  (u : ℝ) * actualReferenceComparisonRadius m

theorem actualReferenceCoreRadius_nonneg (m : ℕ) (u : unitInterval) :
    0 ≤ actualReferenceCoreRadius m u :=
  mul_nonneg u.property.1 (actualReferenceComparisonRadius_pos m).le

theorem actualReferenceCoreRadius_le (m : ℕ) (u : unitInterval) :
    actualReferenceCoreRadius m u ≤ actualReferenceComparisonRadius m :=
  mul_le_of_le_one_left (actualReferenceComparisonRadius_pos m).le u.property.2

@[simp] theorem actualReferenceCoreRadius_zero (m : ℕ) : actualReferenceCoreRadius m 0 = 0 := by
  simp [actualReferenceCoreRadius]

@[simp] theorem actualReferenceCoreRadius_one (m : ℕ) :
    actualReferenceCoreRadius m 1 = actualReferenceComparisonRadius m := by simp [actualReferenceCoreRadius]

theorem actualReferenceArcRaw_source_nonneg (m : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (j : Fin 4) :
    actualReferenceArcRaw m r j 0 = cutPoint m j + r • (Pi.single 2 1 : Space) := by
  rcases eq_or_lt_of_le hr with he | he
  · subst r
    simp [actualRawCenterArc_source]
  · exact actualReferenceArcRaw_source m r he hmax j

theorem actualReferenceArcRaw_target_nonneg (m : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (j : Fin 4) :
    actualReferenceArcRaw m r j 1 = cutPoint m (actualCutNext j) + r • (Pi.single 2 1 : Space) := by
  rcases eq_or_lt_of_le hr with he | he
  · subst r
    simp [actualRawCenterArc_target]
  · exact actualReferenceArcRaw_target m r he hmax j

/-- Core projection of the SAME actual inverse at each literal cut point. -/
def actualReferenceCoreCutPoint (m : ℕ) (r : ℝ) (j : Fin 4) : Circle :=
  ((tubularHomeomorph (positiveRepresentative m)).symm
    (OrientedSphereChart.embedding (cutPoint m j + r • (Pi.single 2 1 : Space)))).1

theorem actualReferenceSourceCoordinates_source (m : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (j : Fin 4) :
    (actualReferenceSourceCoordinates m j (0, r)).1 = actualReferenceCoreCutPoint m r j := by
  unfold actualReferenceSourceCoordinates actualReferenceSphere actualReferenceCoreCutPoint
  rw [actualReferenceArcRaw_source_nonneg m r hr hmax j]

theorem actualReferenceSourceCoordinates_target (m : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (j : Fin 4) :
    (actualReferenceSourceCoordinates m j (1, r)).1 = actualReferenceCoreCutPoint m r (actualCutNext j) := by
  unfold actualReferenceSourceCoordinates actualReferenceSphere actualReferenceCoreCutPoint
  rw [actualReferenceArcRaw_target_nonneg m r hr hmax j]

@[simp] theorem actualReferenceCoreCutPoint_zero (m : ℕ) (j : Fin 4) :
    actualReferenceCoreCutPoint m 0 j = cutSource m j := by
  have hp : 0 ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius := by
    norm_num [KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius]
  rw [← actualReferenceSourceCoordinates_source m 0 (le_refl 0) hp j,
    actualReferenceSourceCoordinates_zero]
  simp [actualReferenceCoreSource, Icc.convexComb_zero, actualSpatialSourceLoop_cut_event]

/-- Actual joint inverse-coordinate contraction, not a prescribed degree-one field. -/
def actualReferenceCoreCoordinatesFamily (m : ℕ) (j : Fin 4) (q : unitInterval × unitInterval) : KnotTubeMap.Source :=
  actualReferenceSourceCoordinates m j (q.2, actualReferenceCoreRadius m q.1)

theorem actualReferenceCoreCoordinatesFamily_continuous (m : ℕ) (j : Fin 4) :
    Continuous (actualReferenceCoreCoordinatesFamily m j) := by
  change Continuous (fun q : unitInterval × unitInterval =>
    actualReferenceSourceCoordinates m j (q.2, actualReferenceCoreRadius m q.1))
  have hp : Continuous (fun q : unitInterval × unitInterval => (q.2, actualReferenceCoreRadius m q.1)) := by
    unfold actualReferenceCoreRadius
    exact continuous_snd.prodMk ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  have hmem (q : unitInterval × unitInterval) :
      (q.2, actualReferenceCoreRadius m q.1) ∈ actualReferenceTubeParameterDomain m j := by
    apply actualReferenceTubeRadius_spec m j q.2
    rw [abs_of_nonneg (actualReferenceCoreRadius_nonneg m q.1)]
    exact (actualReferenceCoreRadius_le m q.1).trans (actualReferenceComparisonRadius_le_tube m)
  have hc := (actualReferenceSourceCoordinates_continuousOn m j).comp_continuous hp hmem
  simpa only [Function.comp_def] using hc

/-- Each core arc is a genuine native Circle path with its actual endpoint projections. -/
def actualReferenceCoreArc (m : ℕ) (j : Fin 4) (u : unitInterval) :
    Path (actualReferenceCoreCutPoint m (actualReferenceCoreRadius m u) j)
      (actualReferenceCoreCutPoint m (actualReferenceCoreRadius m u) (actualCutNext j)) where
  toFun t := (actualReferenceCoreCoordinatesFamily m j (u, t)).1
  continuous_toFun := ((actualReferenceCoreCoordinatesFamily_continuous m j).fst.comp
    (continuous_const.prodMk continuous_id))
  source' := actualReferenceSourceCoordinates_source m _ (actualReferenceCoreRadius_nonneg m u)
    ((actualReferenceCoreRadius_le m u).trans (actualReferenceComparisonRadius_le_puncture m)) j
  target' := actualReferenceSourceCoordinates_target m _ (actualReferenceCoreRadius_nonneg m u)
    ((actualReferenceCoreRadius_le m u).trans (actualReferenceComparisonRadius_le_puncture m)) j

theorem actualReferenceCoreArc_joint_continuous (m : ℕ) (j : Fin 4) :
    Continuous (fun q : unitInterval × unitInterval => actualReferenceCoreArc m j q.1 q.2) :=
  (actualReferenceCoreCoordinatesFamily_continuous m j).fst

@[simp] theorem actualReferenceCoreArc_zero_apply (m : ℕ) (j : Fin 4) (t : unitInterval) :
    actualReferenceCoreArc m j 0 t = actualReferenceCoreSource m j t := by
  change (actualReferenceSourceCoordinates m j (t, actualReferenceCoreRadius m 0)).1 = _
  rw [actualReferenceCoreRadius_zero, actualReferenceSourceCoordinates_zero]

/-- All four actual core arcs, with the original fourth-to-first seam, throughout the radius contraction. -/
def actualReferenceCoreFourArcLoop (m : ℕ) (u : unitInterval) :
    Path (actualReferenceCoreCutPoint m (actualReferenceCoreRadius m u) 0)
      (actualReferenceCoreCutPoint m (actualReferenceCoreRadius m u) 0) :=
  (((actualReferenceCoreArc m 0 u).trans (actualReferenceCoreArc m 1 u)).trans
    (actualReferenceCoreArc m 2 u)).trans (actualReferenceCoreArc m 3 u)

theorem actualReferenceCoreFourArcLoop_joint_continuous (m : ℕ) :
    Continuous (fun q : unitInterval × unitInterval => actualReferenceCoreFourArcLoop m q.1 q.2) := by
  have h01 := Path.trans_continuous_family (actualReferenceCoreArc m 0)
    (actualReferenceCoreArc_joint_continuous m 0) (actualReferenceCoreArc m 1)
    (actualReferenceCoreArc_joint_continuous m 1)
  have h012 := Path.trans_continuous_family (fun u => (actualReferenceCoreArc m 0 u).trans
    (actualReferenceCoreArc m 1 u)) h01 (actualReferenceCoreArc m 2)
    (actualReferenceCoreArc_joint_continuous m 2)
  exact Path.trans_continuous_family (fun u => ((actualReferenceCoreArc m 0 u).trans
    (actualReferenceCoreArc m 1 u)).trans (actualReferenceCoreArc m 2 u)) h012
    (actualReferenceCoreArc m 3) (actualReferenceCoreArc_joint_continuous m 3)

/-- The core projection at radius zero is the literal original source subpath at every parameter. -/
theorem actualReferenceCoreArc_zero_coordinates (m : ℕ) (j : Fin 4) (t : unitInterval) :
    actualReferenceCoreArc m j 0 t = actualSpatialSourceLoop m
      (Icc.convexComb (spatialCutCycleParameter m j.castSucc) (spatialCutCycleParameter m j.succ) t) :=
  actualReferenceCoreArc_zero_apply m j t


open DoubleTwistCutMeridianLocalWinding

/-- The actual moving core endpoint, supplied by the SAME inverse contraction. -/
def actualReferenceCoreCutTrajectory (m : ℕ) :
    Path (cutSource m 0) (actualReferenceCoreCutPoint m (actualReferenceComparisonRadius m) 0) where
  toFun u := actualReferenceCoreArc m 0 u 0
  continuous_toFun := by
    have hp : Continuous (fun u : unitInterval => (u, (0 : unitInterval))) :=
      continuous_id.prodMk continuous_const
    have hc := (actualReferenceCoreArc_joint_continuous m 0).comp hp
    simpa only [Function.comp_def] using hc
  source' := by
    rw [Path.source, actualReferenceCoreRadius_zero, actualReferenceCoreCutPoint_zero]
  target' := by
    rw [Path.source, actualReferenceCoreRadius_one]

/-- A real source access from canonical 1, following the actual moving endpoint. -/
def actualReferenceCoreBasePath (m : ℕ) (u : unitInterval) :
    Path (1 : Circle) (actualReferenceCoreCutPoint m (actualReferenceCoreRadius m u) 0) :=
  (sourceLongitudePath m 0).symm.trans
    (((actualReferenceCoreCutTrajectory m).subpath 0 u).cast
      (actualReferenceCoreCutTrajectory m).source.symm
      (by exact (actualReferenceCoreArc m 0 u).source.symm))

theorem actualReferenceCoreBasePath_joint_continuous (m : ℕ) :
    Continuous (fun q : unitInterval × unitInterval => actualReferenceCoreBasePath m q.1 q.2) := by
  have hconst : Continuous (fun q : unitInterval × unitInterval => (sourceLongitudePath m 0).symm q.2) :=
    (sourceLongitudePath m 0).symm.continuous.comp continuous_snd
  have hparam : Continuous (fun q : unitInterval × unitInterval => ((0 : unitInterval), q.1, q.2)) :=
    continuous_const.prodMk (continuous_fst.prodMk continuous_snd)
  have htail := (actualReferenceCoreCutTrajectory m).subpath_continuous_family.comp hparam
  exact Path.trans_continuous_family (fun _ : unitInterval => (sourceLongitudePath m 0).symm) hconst
    (fun u => ((actualReferenceCoreCutTrajectory m).subpath 0 u).cast
      (actualReferenceCoreCutTrajectory m).source.symm
      (by exact (actualReferenceCoreArc m 0 u).source.symm)) htail

/-- Genuine canonical-source based core loops for the full contraction, with the actual access on both sides. -/
def actualReferenceBasedCoreLoop (m : ℕ) (u : unitInterval) : Path (1 : Circle) 1 :=
  (actualReferenceCoreBasePath m u).trans
    ((actualReferenceCoreFourArcLoop m u).trans (actualReferenceCoreBasePath m u).symm)

theorem actualReferenceBasedCoreLoop_joint_continuous (m : ℕ) :
    Continuous (fun q : unitInterval × unitInterval => actualReferenceBasedCoreLoop m q.1 q.2) := by
  have hrev := Path.symm_continuous_family (actualReferenceCoreBasePath m)
    (actualReferenceCoreBasePath_joint_continuous m)
  have hrest := Path.trans_continuous_family (actualReferenceCoreFourArcLoop m)
    (actualReferenceCoreFourArcLoop_joint_continuous m)
    (fun u => (actualReferenceCoreBasePath m u).symm) hrev
  exact Path.trans_continuous_family (actualReferenceCoreBasePath m)
    (actualReferenceCoreBasePath_joint_continuous m)
    (fun u => (actualReferenceCoreFourArcLoop m u).trans (actualReferenceCoreBasePath m u).symm) hrest

/-- Native endpoint-relative homotopy of the real based core loops; degree is derived from its zero-time source. -/
def actualReferenceBasedCoreLoopHomotopy (m : ℕ) :
    (actualReferenceBasedCoreLoop m 0).Homotopy (actualReferenceBasedCoreLoop m 1) where
  toFun q := actualReferenceBasedCoreLoop m q.1 q.2
  continuous_toFun := actualReferenceBasedCoreLoop_joint_continuous m
  map_zero_left _ := rfl
  map_one_left _ := rfl
  prop' u t ht := by
    rcases ht with ht | ht
    · simp [ht]
    · rw [mem_singleton_iff] at ht
      simp [ht]


/-- Actual successor cut source, including the original closed seam. -/
theorem actualSpatialSourceLoop_next_cut_event (m : ℕ) (j : Fin 4) :
    actualSpatialSourceLoop m (spatialCutCycleParameter m j.succ) = cutSource m (actualCutNext j) := by
  fin_cases j
  · exact actualSpatialSourceLoop_cut_event m 1
  · exact actualSpatialSourceLoop_cut_event m 2
  · exact actualSpatialSourceLoop_cut_event m 3
  · exact actualSpatialSourceLoop_closed_seam m

def actualOriginalCoreArc (m : ℕ) (j : Fin 4) : Path (cutSource m j) (cutSource m (actualCutNext j)) :=
  ((actualSpatialSourceLoop m).subpath (spatialCutCycleParameter m j.castSucc)
    (spatialCutCycleParameter m j.succ)).cast (actualSpatialSourceLoop_cut_event m j).symm
      (actualSpatialSourceLoop_next_cut_event m j).symm

def actualOriginalCoreFourArcLoop (m : ℕ) : Path (cutSource m 0) (cutSource m 0) :=
  (((actualOriginalCoreArc m 0).trans (actualOriginalCoreArc m 1)).trans
    (actualOriginalCoreArc m 2)).trans (actualOriginalCoreArc m 3)

/-- Native concatenated source subpaths represent the actual full original turn. -/
theorem actualOriginalCoreFourArcLoop_homotopic (m : ℕ) :
    (actualOriginalCoreFourArcLoop m).Homotopic (actualSpatialSourceLoop m) := by
  let γ := actualSpatialSourceLoop m
  let τ := spatialCutCycleParameter m
  have h01 : ((actualOriginalCoreArc m 0).trans (actualOriginalCoreArc m 1)).Homotopic
      ((γ.subpath (τ 0) (τ 2)).cast (actualSpatialSourceLoop_cut_event m 0).symm
        (actualSpatialSourceLoop_cut_event m 2).symm) :=
    (Path.Homotopic.subpath_trans_subpath γ (τ 0) (τ 1) (τ 2)).pathCast
      (actualSpatialSourceLoop_cut_event m 0).symm (actualSpatialSourceLoop_cut_event m 2).symm
  have h02 : (((γ.subpath (τ 0) (τ 2)).cast (actualSpatialSourceLoop_cut_event m 0).symm
      (actualSpatialSourceLoop_cut_event m 2).symm).trans (actualOriginalCoreArc m 2)).Homotopic
      ((γ.subpath (τ 0) (τ 3)).cast (actualSpatialSourceLoop_cut_event m 0).symm
        (actualSpatialSourceLoop_cut_event m 3).symm) :=
    (Path.Homotopic.subpath_trans_subpath γ (τ 0) (τ 2) (τ 3)).pathCast
      (actualSpatialSourceLoop_cut_event m 0).symm (actualSpatialSourceLoop_cut_event m 3).symm
  have h03 : (((γ.subpath (τ 0) (τ 3)).cast (actualSpatialSourceLoop_cut_event m 0).symm
      (actualSpatialSourceLoop_cut_event m 3).symm).trans (actualOriginalCoreArc m 3)).Homotopic
      ((γ.subpath (τ 0) (τ 4)).cast (actualSpatialSourceLoop_cut_event m 0).symm
        (actualSpatialSourceLoop_closed_seam m).symm) :=
    (Path.Homotopic.subpath_trans_subpath γ (τ 0) (τ 3) (τ 4)).pathCast
      (actualSpatialSourceLoop_cut_event m 0).symm (actualSpatialSourceLoop_closed_seam m).symm
  have hf := ((h01.hcomp (Path.Homotopic.refl (actualOriginalCoreArc m 2))).trans h02).hcomp
    (Path.Homotopic.refl (actualOriginalCoreArc m 3))
  have hh := hf.trans h03
  have he : (γ.subpath (τ 0) (τ 4)).cast (actualSpatialSourceLoop_cut_event m 0).symm
      (actualSpatialSourceLoop_closed_seam m).symm = γ := by
    apply Path.ext
    funext t
    change γ (Icc.convexComb (τ 0) (τ 4) t) = γ t
    simp [τ]
  erw [he] at hh
  exact hh

theorem actualReferenceCore_zero_endpoint (m : ℕ) (j : Fin 4) :
    cutSource m j = actualReferenceCoreCutPoint m (actualReferenceCoreRadius m 0) j := by
  simp

/-- Actual zero-radius core arcs coincide with the original source arcs after only proved endpoint casts. -/
theorem actualReferenceCoreArc_zero_path (m : ℕ) (j : Fin 4) :
    (actualReferenceCoreArc m j 0).cast
      (actualReferenceCore_zero_endpoint m j) (actualReferenceCore_zero_endpoint m (actualCutNext j)) = actualOriginalCoreArc m j := by
  apply Path.ext
  funext t
  exact actualReferenceCoreArc_zero_coordinates m j t

set_option backward.isDefEq.respectTransparency false in
/-- Whole original positive source loop is obtained at zero, including the last seam. -/
theorem actualReferenceCoreFourArcLoop_zero_homotopic (m : ℕ) :
    ((actualReferenceCoreFourArcLoop m 0).cast
      (actualReferenceCore_zero_endpoint m 0) (actualReferenceCore_zero_endpoint m 0)).Homotopic
      (actualSpatialSourceLoop m) := by
  have he : (actualReferenceCoreFourArcLoop m 0).cast
      (actualReferenceCore_zero_endpoint m 0) (actualReferenceCore_zero_endpoint m 0) =
      actualOriginalCoreFourArcLoop m := by
    have h0 := actualReferenceCoreArc_zero_path m 0
    have h1 := actualReferenceCoreArc_zero_path m 1
    have h2 := actualReferenceCoreArc_zero_path m 2
    have h3 := actualReferenceCoreArc_zero_path m 3
    have h01 := congrArg₂ (fun (p : Path (cutSource m 0) (cutSource m 1))
      (q : Path (cutSource m 1) (cutSource m 2)) => p.trans q) h0 h1
    have h012 := congrArg₂ (fun (p : Path (cutSource m 0) (cutSource m 2))
      (q : Path (cutSource m 2) (cutSource m 3)) => p.trans q) h01 h2
    exact congrArg₂ (fun (p : Path (cutSource m 0) (cutSource m 3))
      (q : Path (cutSource m 3) (cutSource m 0)) => p.trans q) h012 h3
  rw [he]
  exact actualOriginalCoreFourArcLoop_homotopic m


/-- The zero access is the actual original longitude access with harmless constant padding. -/
theorem actualReferenceCoreBasePath_zero_path (m : ℕ) :
    (actualReferenceCoreBasePath m 0).cast rfl (actualReferenceCore_zero_endpoint m 0) =
      (sourceLongitudePath m 0).symm.trans (Path.refl (cutSource m 0)) := by
  apply Path.ext
  funext t
  change ((sourceLongitudePath m 0).symm.trans
    (((actualReferenceCoreCutTrajectory m).subpath 0 0).cast
      (actualReferenceCoreCutTrajectory m).source.symm
      (actualReferenceCoreCutTrajectory m).source.symm)) t = _
  simp only [Path.subpath_self, Path.trans_apply]
  split_ifs
  · rfl
  · exact (actualReferenceCoreCutTrajectory m).source

/-- Actual zero-time based core class is the positive generator, using the original source longitude transport. -/
theorem actualReferenceBasedCoreLoop_zero_class (m : ℕ) :
    FundamentalGroup.fromPath ⟦actualReferenceBasedCoreLoop m 0⟧ = positiveClass := by
  have he : actualReferenceBasedCoreLoop m 0 =
      ((actualReferenceCoreBasePath m 0).cast rfl (actualReferenceCore_zero_endpoint m 0)).trans
        (((actualReferenceCoreFourArcLoop m 0).cast (actualReferenceCore_zero_endpoint m 0)
          (actualReferenceCore_zero_endpoint m 0)).trans
            ((actualReferenceCoreBasePath m 0).cast rfl (actualReferenceCore_zero_endpoint m 0)).symm) := rfl
  rw [he, actualReferenceCoreBasePath_zero_path]
  have hcore : Path.Homotopic.Quotient.mk ((actualReferenceCoreFourArcLoop m 0).cast
      (actualReferenceCore_zero_endpoint m 0) (actualReferenceCore_zero_endpoint m 0)) =
        Path.Homotopic.Quotient.mk (actualSpatialSourceLoop m) :=
    Quotient.sound (actualReferenceCoreFourArcLoop_zero_homotopic m)
  have hd := diagramSourceClass_transports m
  rw [← actualSpatialSourceLoop_class m] at hd
  change Path.Homotopic.Quotient.mk ((sourceLongitudePath m 0).symm.trans
    ((actualSpatialSourceLoop m).trans (sourceLongitudePath m 0))) = positiveClass at hd
  have hdouble : (Path.Homotopic.Quotient.mk (sourceLongitudePath m 0)).symm.symm =
      Path.Homotopic.Quotient.mk (sourceLongitudePath m 0) := by
    change Path.Homotopic.Quotient.mk ((sourceLongitudePath m 0).symm.symm) = _
    exact congrArg Path.Homotopic.Quotient.mk (Path.symm_symm (sourceLongitudePath m 0))
  change Path.Homotopic.Quotient.mk _ = positiveClass
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
  rw [hcore]
  simpa only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    hdouble] using hd

/-- Real native contraction directly gives the actual final core's positive class. -/
theorem actualReferenceBasedCoreLoop_one_class (m : ℕ) :
    FundamentalGroup.fromPath ⟦actualReferenceBasedCoreLoop m 1⟧ = positiveClass := by
  have hh : Path.Homotopic.Quotient.mk (actualReferenceBasedCoreLoop m 0) =
      Path.Homotopic.Quotient.mk (actualReferenceBasedCoreLoop m 1) :=
    Quotient.sound ⟨actualReferenceBasedCoreLoopHomotopy m⟩
  exact hh.symm.trans (actualReferenceBasedCoreLoop_zero_class m)

/-- The actual native core degree is one, derived from the genuine zero-to-final contraction. -/
theorem actualReferenceBasedCoreLoop_degree_one (m : ℕ) :
    (circlePi1EquivInt (FundamentalGroup.fromPath ⟦actualReferenceBasedCoreLoop m 1⟧)).toAdd = 1 := by
  rw [actualReferenceBasedCoreLoop_one_class, positive_generator_normalization]
  rfl


/-- The actual based core contraction may stop at any radius parameter. -/
def actualReferenceBasedCoreLoopToHomotopy (m : ℕ) (u : unitInterval) :
    (actualReferenceBasedCoreLoop m 0).Homotopy (actualReferenceBasedCoreLoop m u) where
  toFun q := actualReferenceBasedCoreLoop m (Icc.convexComb 0 u q.1) q.2
  continuous_toFun := by
    have hp : Continuous (fun q : unitInterval × unitInterval => (Icc.convexComb 0 u q.1, q.2)) :=
      ((Icc.continuous_convexComb 0 u).comp continuous_fst).prodMk continuous_snd
    have hc := (actualReferenceBasedCoreLoop_joint_continuous m).comp hp
    simpa only [Function.comp_def] using hc
  map_zero_left _ := by
    rw [Icc.convexComb_zero]
    rfl
  map_one_left _ := by
    rw [Icc.convexComb_one]
    rfl
  prop' v t ht := by
    rcases ht with ht | ht
    · simp [ht]
    · rw [mem_singleton_iff] at ht
      simp [ht]

theorem actualReferenceBasedCoreLoop_class (m : ℕ) (u : unitInterval) :
    FundamentalGroup.fromPath ⟦actualReferenceBasedCoreLoop m u⟧ = positiveClass := by
  have hh : Path.Homotopic.Quotient.mk (actualReferenceBasedCoreLoop m 0) =
      Path.Homotopic.Quotient.mk (actualReferenceBasedCoreLoop m u) :=
    Quotient.sound ⟨actualReferenceBasedCoreLoopToHomotopy m u⟩
  exact hh.symm.trans (actualReferenceBasedCoreLoop_zero_class m)

/-- Genuine Circle access choices give the same core class, by the actual abelian Circle fundamental group. -/
theorem actualCircle_based_access_independent {x : Circle} (a b : Path (1 : Circle) x) (c : Path x x) :
    FundamentalGroup.fromPath ⟦a.trans (c.trans a.symm)⟧ =
      FundamentalGroup.fromPath ⟦b.trans (c.trans b.symm)⟧ := by
  let A := FundamentalGroup.fromPath ⟦a.trans (c.trans a.symm)⟧
  let B := FundamentalGroup.fromPath ⟦b.trans (c.trans b.symm)⟧
  let D := FundamentalGroup.fromPath ⟦a.trans b.symm⟧
  let E := FundamentalGroup.fromPath ⟦b.trans a.symm⟧
  have he : A = E * B * D := by
    change Path.Homotopic.Quotient.mk (a.trans (c.trans a.symm)) =
      (Path.Homotopic.Quotient.mk (a.trans b.symm)).trans
        ((Path.Homotopic.Quotient.mk (b.trans (c.trans b.symm))).trans
          (Path.Homotopic.Quotient.mk (b.trans a.symm)))
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, actualQuotient_symm_trans_rest]
  have hED : E * D = 1 := by
    change (Path.Homotopic.Quotient.mk (a.trans b.symm)).trans
      (Path.Homotopic.Quotient.mk (b.trans a.symm)) = Path.Homotopic.Quotient.refl (1 : Circle)
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, actualQuotient_symm_trans_rest,
      Path.Homotopic.Quotient.trans_symm]
  have hc : E * B = B * E := by
    apply circlePi1EquivInt.injective
    rw [map_mul, map_mul]
    exact mul_comm _ _
  change A = B
  rw [he, hc, mul_assoc, hED, mul_one]

/-- Actual native core degree is positive one for every actual access and every contraction radius. -/
theorem actualReferenceCore_class_of_access (m : ℕ) (u : unitInterval)
    (a : Path (1 : Circle) (actualReferenceCoreCutPoint m (actualReferenceCoreRadius m u) 0)) :
    FundamentalGroup.fromPath ⟦a.trans ((actualReferenceCoreFourArcLoop m u).trans a.symm)⟧ = positiveClass :=
  (actualCircle_based_access_independent a (actualReferenceCoreBasePath m u)
    (actualReferenceCoreFourArcLoop m u)).trans (actualReferenceBasedCoreLoop_class m u)

open KnotExteriorPolarCoordinates DoubleTwistCutMeridianComparison

theorem actualReferenceSourceCoordinates_normal_norm_lt (m : ℕ) (r : ℝ)
    (hr : |r| ≤ actualReferenceTubeRadius m) (j : Fin 4) (t : unitInterval) :
    ‖(actualReferenceSourceCoordinates m j (t, r)).2‖ < tubeRadius (positiveRepresentative m) :=
  (tubularHomeomorph (positiveRepresentative m)).map_target (actualReferenceTubeRadius_spec m j t r hr)

/-- The actual punctured closed-tube coordinates of the reference caps, from the proved inverse and knot avoidance. -/
def actualReferencePuncturedCoordinates (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hbound : r ≤ actualReferenceTubeRadius m) (j : Fin 4) (t : unitInterval) :
    PuncturedClosedTube (positiveRepresentative m) :=
  ⟨⟨actualReferenceSourceCoordinates m j (t, r),
    (actualReferenceSourceCoordinates_normal_norm_lt m r (by simpa [abs_of_pos hr] using hbound) j t).le⟩,
      actualReferenceSourceCoordinates_normal_ne_zero m r hr j t
        (actualReferenceTubeRadius_spec m j t r (by simpa [abs_of_pos hr] using hbound))⟩

theorem actualReferencePuncturedCoordinates_continuous (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hbound : r ≤ actualReferenceTubeRadius m) (j : Fin 4) :
    Continuous (actualReferencePuncturedCoordinates m r hr hbound j) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact (actualReferenceSourceCoordinates_continuousOn m j).comp_continuous
    (continuous_id.prodMk continuous_const)
      (fun t => actualReferenceTubeRadius_spec m j t r (by simpa [abs_of_pos hr] using hbound))

@[simp] theorem actualReferencePuncturedCoordinates_map (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hbound : r ≤ actualReferenceTubeRadius m) (j : Fin 4) (t : unitInterval) :
    (puncturedTubeMap (positiveRepresentative m) (actualReferencePuncturedCoordinates m r hr hbound j t) : SphereChart.S3) =
      actualReferenceSphere m r j t :=
  (tubularHomeomorph (positiveRepresentative m)).right_inv
    (actualReferenceTubeRadius_spec m j t r (by simpa [abs_of_pos hr] using hbound))


open KnotExterior KnotExteriorRetraction KnotExteriorPeripheralLoops KnotBoundaryTorus

/-- Actual small contraction parameter also meets the original cut-disk radius. -/
def actualReferenceBoundaryParameter (m : ℕ) : unitInterval :=
  ⟨min (1 / 2) (windingRadius m 0 / (2 * actualReferenceComparisonRadius m)), by
    constructor
    · exact le_min (by norm_num) (div_nonneg (windingRadius_pos m 0).le
        (mul_nonneg (by norm_num) (actualReferenceComparisonRadius_pos m).le))
    · exact (min_le_left _ _).trans (by norm_num)⟩

theorem actualReferenceBoundaryParameter_pos (m : ℕ) : 0 < (actualReferenceBoundaryParameter m : ℝ) :=
  lt_min (by norm_num) (div_pos (windingRadius_pos m 0)
    (mul_pos (by norm_num) (actualReferenceComparisonRadius_pos m)))

def actualReferenceBoundaryRadius (m : ℕ) : ℝ :=
  actualReferenceCoreRadius m (actualReferenceBoundaryParameter m)

theorem actualReferenceBoundaryRadius_pos (m : ℕ) : 0 < actualReferenceBoundaryRadius m :=
  mul_pos (actualReferenceBoundaryParameter_pos m) (actualReferenceComparisonRadius_pos m)

theorem actualReferenceBoundaryRadius_le_winding (m : ℕ) : actualReferenceBoundaryRadius m ≤ windingRadius m 0 := by
  have hd : 0 < 2 * actualReferenceComparisonRadius m :=
    mul_pos (by norm_num) (actualReferenceComparisonRadius_pos m)
  have hu : (actualReferenceBoundaryParameter m : ℝ) ≤
      windingRadius m 0 / (2 * actualReferenceComparisonRadius m) := min_le_right _ _
  have hh := (le_div_iff₀ hd).mp hu
  change (actualReferenceBoundaryParameter m : ℝ) * actualReferenceComparisonRadius m ≤ windingRadius m 0
  nlinarith [windingRadius_pos m 0]

theorem actualReferenceBoundaryRadius_le_tube (m : ℕ) : actualReferenceBoundaryRadius m ≤ actualReferenceTubeRadius m :=
  (actualReferenceCoreRadius_le m _).trans (actualReferenceComparisonRadius_le_tube m)

theorem actualReferenceBoundaryRadius_le_puncture (m : ℕ) :
    actualReferenceBoundaryRadius m ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius :=
  (actualReferenceCoreRadius_le m _).trans (actualReferenceComparisonRadius_le_puncture m)

/-- Literal positive sphere reference cap in the SAME actual complement. -/
def actualReferencePositiveCutArc (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (j : Fin 4) :
    Path (DoubleTwistComplementInfinity.positiveChartComplementMap m (actualReferenceCutPoint m r hr hmax j))
      (DoubleTwistComplementInfinity.positiveChartComplementMap m (actualReferenceCutPoint m r hr hmax (actualCutNext j))) :=
  (actualReferenceCutArc m r hr hmax j).map
    (DoubleTwistComplementInfinity.positiveChartComplementMap m).continuous

/-- Every point of every genuine reference cap is supported in the SAME closed tube. -/
theorem actualReferencePositiveCutArc_mem_tube (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius)
    (hbound : r ≤ actualReferenceTubeRadius m) (j : Fin 4) (t : unitInterval) :
    actualReferencePositiveCutArc m r hr hmax j t ∈ tubePart (positiveRepresentative m) := by
  change actualReferenceSphere m r j t ∈ closedTube (positiveRepresentative m)
  exact tubeImage_subset_closedTube (positiveRepresentative m)
    (actualReferenceTubeRadius_spec m j t r (by simpa [abs_of_pos hr] using hbound))

/-- Actual closed-tube inverse agrees with the actual open inverse on each supported reference cap. -/
theorem actualReferencePositiveCutArc_tubeCoordinates (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius)
    (hbound : r ≤ actualReferenceTubeRadius m) (j : Fin 4) (t : unitInterval) :
    (tubeCoordinates (positiveRepresentative m)
      ⟨actualReferencePositiveCutArc m r hr hmax j t,
        actualReferencePositiveCutArc_mem_tube m r hr hmax hbound j t⟩ : KnotTubeMap.Source) =
      actualReferenceSourceCoordinates m j (t, r) := by
  let p : ↥(tubePart (positiveRepresentative m)) :=
    ⟨actualReferencePositiveCutArc m r hr hmax j t,
      actualReferencePositiveCutArc_mem_tube m r hr hmax hbound j t⟩
  have he : tubeCoordinates (positiveRepresentative m) p =
      (actualReferencePuncturedCoordinates m r hr hbound j t).1 := by
    apply closedTubeMap_injective (positiveRepresentative m)
    calc
      closedTubeMap (positiveRepresentative m) (tubeCoordinates (positiveRepresentative m) p) =
          (actualReferencePositiveCutArc m r hr hmax j t : SphereChart.S3) := tubeCoordinates_map _ p
      _ = actualReferenceSphere m r j t := rfl
      _ = closedTubeMap (positiveRepresentative m) (actualReferencePuncturedCoordinates m r hr hbound j t).1 :=
        (actualReferencePuncturedCoordinates_map m r hr hbound j t).symm
  exact congrArg Subtype.val he

/-- Native closed-tube torus core coordinates of each actual physical cap are the constructed inverse core coordinates. -/
theorem actualReferencePositiveCutArc_coreProjection (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius)
    (hbound : r ≤ actualReferenceTubeRadius m) (j : Fin 4) (t : unitInterval) :
    (closedTubeTorusProjection (positiveRepresentative m)
      ⟨actualReferencePositiveCutArc m r hr hmax j t,
        actualReferencePositiveCutArc_mem_tube m r hr hmax hbound j t⟩).1 =
      (actualReferenceSourceCoordinates m j (t, r)).1 :=
  congrArg Prod.fst (actualReferencePositiveCutArc_tubeCoordinates m r hr hmax hbound j t)

/-- Entire positive cut circle, hence the genuine quarter access, stays in the original tube disk. -/
theorem actualReferenceCutCircle_mem_tube (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius)
    (hbound : r ≤ windingRadius m 0) (z : Circle) :
    positivePlaneMap m (circleAtRadius 0 r hr hmax z) ∈ tubePart (positiveRepresentative m) := by
  change (positivePlaneMap m (circleAtRadius 0 r hr hmax z) : SphereChart.S3) ∈ closedTube (positiveRepresentative m)
  apply tubeImage_subset_closedTube (positiveRepresentative m)
  rw [← cutDiskComplex_on_circle m 0 r hr hmax z]
  apply cutDiskComplex_mem_tube
  calc
    ‖r • (z : ℂ)‖ = r := by simp [Real.norm_eq_abs, abs_of_pos hr]
    _ ≤ windingRadius m 0 := hbound
    _ < tubeDiskRadius m 0 := windingRadius_lt_tube_disk m 0

/-- The actual positive quarter phase path is supported in the SAME tube, with a proved radius bound. -/
theorem actualReferenceQuarterArc_mem_tube (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius)
    (hbound : r ≤ windingRadius m 0) (t : unitInterval) :
    ((actualReferenceQuarterArc 0 r hr hmax).map (positivePlaneMap m).continuous) t ∈
      tubePart (positiveRepresentative m) :=
  actualReferenceCutCircle_mem_tube m r hr hmax hbound (actualReferencePhasePath t)

/-- Genuine torus classes with the same actual core coordinate differ by an actual integer meridian power. -/
theorem actualTorus_same_core_meridian_power (p q : TorusGroup)
    (hcore : (torusDeckEquiv p).toAdd.2 = (torusDeckEquiv q).toAdd.2) :
    ∃ e : ℤ, p = q * torusMeridianClass ^ e := by
  refine ⟨(torusDeckEquiv p).toAdd.1 - (torusDeckEquiv q).toAdd.1, ?_⟩
  apply torusDeckEquiv.injective
  rw [map_mul, map_zpow, torusDeckEquiv_meridian]
  change Multiplicative.ofAdd (torusDeckEquiv p).toAdd =
    Multiplicative.ofAdd ((torusDeckEquiv q).toAdd +
      ((torusDeckEquiv p).toAdd.1 - (torusDeckEquiv q).toAdd.1) • ((1 : ℤ), 0))
  apply congrArg Multiplicative.ofAdd
  apply Prod.ext
  · simp
  · simpa using hcore


/-- Actual radial coordinate from the frozen small circle to the chosen reference radius. -/
def actualReferenceSmallRadialRadius (m : ℕ) (t : unitInterval) : ℝ :=
  (1 - (t : ℝ)) * windingRadius m 0 + (t : ℝ) * actualReferenceBoundaryRadius m

theorem actualReferenceSmallRadialRadius_pos (m : ℕ) (t : unitInterval) :
    0 < actualReferenceSmallRadialRadius m t := by
  have hw := windingRadius_pos m 0
  have hr := actualReferenceBoundaryRadius_pos m
  by_cases h : (t : ℝ) = 0
  · simpa [actualReferenceSmallRadialRadius, h] using hw
  · have htp : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm h)
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.2.2) hw.le) (mul_pos htp hr)

theorem actualReferenceSmallRadialRadius_le_winding (m : ℕ) (t : unitInterval) :
    actualReferenceSmallRadialRadius m t ≤ windingRadius m 0 := by
  have hr := actualReferenceBoundaryRadius_le_winding m
  have ht := t.2.1
  dsimp [actualReferenceSmallRadialRadius]
  nlinarith

/-- Literal radial path with its original small-circle source and actual reference target. -/
def actualReferenceSmallRadialPath (m : ℕ) :
    Path (circleAtRadius 0 (windingRadius m 0) (windingRadius_pos m 0) (windingRadius_le_quarter m 0) 1)
      (circleAtRadius 0 (actualReferenceBoundaryRadius m) (actualReferenceBoundaryRadius_pos m)
        (actualReferenceBoundaryRadius_le_puncture m) 1) where
  toFun t := circleAtRadius 0 (actualReferenceSmallRadialRadius m t)
    (actualReferenceSmallRadialRadius_pos m t)
    ((actualReferenceSmallRadialRadius_le_winding m t).trans (windingRadius_le_quarter m 0)) 1
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i <;> simp [actualReferenceSmallRadialRadius] <;> fun_prop
  source' := by apply Subtype.ext; simp [actualReferenceSmallRadialRadius]
  target' := by apply Subtype.ext; simp [actualReferenceSmallRadialRadius]

/-- The actual radial path is mapped by the SAME positive complement chart. -/
def actualReferenceSmallSphereRadialPath (m : ℕ) :
    Path (actualSmallCircleMap m 0 1)
      (positivePlaneMap m (circleAtRadius 0 (actualReferenceBoundaryRadius m)
        (actualReferenceBoundaryRadius_pos m) (actualReferenceBoundaryRadius_le_puncture m) 1)) :=
  (actualReferenceSmallRadialPath m).map (positivePlaneMap m).continuous

theorem actualReferenceSmallSphereRadialPath_mem_tube (m : ℕ) (t : unitInterval) :
    actualReferenceSmallSphereRadialPath m t ∈ tubePart (positiveRepresentative m) :=
  actualReferenceCutCircle_mem_tube m (actualReferenceSmallRadialRadius m t)
    (actualReferenceSmallRadialRadius_pos m t)
    ((actualReferenceSmallRadialRadius_le_winding m t).trans (windingRadius_le_quarter m 0))
    (actualReferenceSmallRadialRadius_le_winding m t) 1

private theorem actualPath_mem_trans {X : Type*} [TopologicalSpace X] {a b c : X}
    (p : Path a b) (q : Path b c) (S : Set X)
    (hp : ∀ t, p t ∈ S) (hq : ∀ t, q t ∈ S) : ∀ t, p.trans q t ∈ S := by
  intro t
  rw [Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

/-- Genuine canonical boundary access to the positive reference endpoint, with every segment explicit. -/
def actualReferenceCanonicalAccess (m : ℕ) :
    Path (boundaryComplementMap (positiveRepresentative m) (1, 1))
      (DoubleTwistComplementInfinity.positiveChartComplementMap m
        (actualReferenceCutPoint m (actualReferenceBoundaryRadius m) (actualReferenceBoundaryRadius_pos m)
          (actualReferenceBoundaryRadius_le_puncture m) 0)) :=
  (smallCircleCanonicalAccess m 0).symm.trans
    ((actualReferenceSmallSphereRadialPath m).trans
      ((actualReferenceQuarterArc 0 (actualReferenceBoundaryRadius m) (actualReferenceBoundaryRadius_pos m)
        (actualReferenceBoundaryRadius_le_puncture m)).map (positivePlaneMap m).continuous))

theorem actualReferenceCanonicalAccess_mem_tube (m : ℕ) (t : unitInterval) :
    actualReferenceCanonicalAccess m t ∈ tubePart (positiveRepresentative m) := by
  apply actualPath_mem_trans _ _ _
    (fun u => smallCircleCanonicalAccess_mem_tube m 0 (unitInterval.symm u)) _ t
  exact actualPath_mem_trans _ _ _ (actualReferenceSmallSphereRadialPath_mem_tube m)
    (actualReferenceQuarterArc_mem_tube m _ (actualReferenceBoundaryRadius_pos m)
      (actualReferenceBoundaryRadius_le_puncture m) (actualReferenceBoundaryRadius_le_winding m))

/-- Four genuine positive sphere caps, retaining the actual fourth-to-first closed seam. -/
def actualReferenceBoundarySphereFourLoop (m : ℕ) :
    Path (DoubleTwistComplementInfinity.positiveChartComplementMap m
      (actualReferenceCutPoint m (actualReferenceBoundaryRadius m) (actualReferenceBoundaryRadius_pos m)
        (actualReferenceBoundaryRadius_le_puncture m) 0))
      (DoubleTwistComplementInfinity.positiveChartComplementMap m
        (actualReferenceCutPoint m (actualReferenceBoundaryRadius m) (actualReferenceBoundaryRadius_pos m)
          (actualReferenceBoundaryRadius_le_puncture m) 0)) :=
  (((actualReferencePositiveCutArc m _ (actualReferenceBoundaryRadius_pos m)
      (actualReferenceBoundaryRadius_le_puncture m) 0).trans
    (actualReferencePositiveCutArc m _ (actualReferenceBoundaryRadius_pos m)
      (actualReferenceBoundaryRadius_le_puncture m) 1)).trans
    (actualReferencePositiveCutArc m _ (actualReferenceBoundaryRadius_pos m)
      (actualReferenceBoundaryRadius_le_puncture m) 2)).trans
    (actualReferencePositiveCutArc m _ (actualReferenceBoundaryRadius_pos m)
      (actualReferenceBoundaryRadius_le_puncture m) 3)

theorem actualReferenceBoundarySphereFourLoop_mem_tube (m : ℕ) (t : unitInterval) :
    actualReferenceBoundarySphereFourLoop m t ∈ tubePart (positiveRepresentative m) := by
  let h := fun j => actualReferencePositiveCutArc_mem_tube m _ (actualReferenceBoundaryRadius_pos m)
    (actualReferenceBoundaryRadius_le_puncture m) (actualReferenceBoundaryRadius_le_tube m) j
  exact actualPath_mem_trans _ _ _
    (actualPath_mem_trans _ _ _ (actualPath_mem_trans _ _ _ (h 0) (h 1)) (h 2)) (h 3) t

/-- Actual based supported reference loop at the frozen canonical boundary basepoint. -/
def actualReferenceCanonicalBasedLoop (m : ℕ) :
    Path (boundaryComplementMap (positiveRepresentative m) (1, 1))
      (boundaryComplementMap (positiveRepresentative m) (1, 1)) :=
  (actualReferenceCanonicalAccess m).trans
    ((actualReferenceBoundarySphereFourLoop m).trans (actualReferenceCanonicalAccess m).symm)

theorem actualReferenceCanonicalBasedLoop_mem_tube (m : ℕ) (t : unitInterval) :
    actualReferenceCanonicalBasedLoop m t ∈ tubePart (positiveRepresentative m) :=
  actualPath_mem_trans _ _ _ (actualReferenceCanonicalAccess_mem_tube m)
    (actualPath_mem_trans _ _ _ (actualReferenceBoundarySphereFourLoop_mem_tube m)
      (fun u => actualReferenceCanonicalAccess_mem_tube m (unitInterval.symm u))) t

/-- Torus class of the actual canonical supported reference, defined by the actual inverse projection. -/
def actualReferenceTorusClass (m : ℕ) : TorusGroup :=
  FundamentalGroup.mapOfEq (closedTubeTorusProjection (positiveRepresentative m))
    (closedTubeTorusProjection_base (positiveRepresentative m))
    (FundamentalGroup.fromPath ⟦closedTubeSupportedLoop (positiveRepresentative m)
      (actualReferenceCanonicalBasedLoop m) (actualReferenceCanonicalBasedLoop_mem_tube m)⟧)

/-- The actual canonical reference is an actual image from the SAME boundary torus. -/
theorem actualReferenceCanonicalBasedLoop_boundary (m : ℕ) :
    FundamentalGroup.fromPath ⟦actualReferenceCanonicalBasedLoop m⟧ =
      boundaryComplementHom (positiveRepresentative m) (actualReferenceTorusClass m) :=
  closedTubeSupportedLoop_boundary (positiveRepresentative m) (actualReferenceCanonicalBasedLoop m)
    (actualReferenceCanonicalBasedLoop_mem_tube m)


/-- Total extension used only to write pointwise path identities; on the actual tube it is the genuine inverse core projection. -/
def actualClosedTubeCore (K : KnotType.Representative) (p : KnotComplement.Complement K) : Circle := by
  classical
  exact if hp : p ∈ tubePart K then (closedTubeTorusProjection K ⟨p, hp⟩).1 else 1

theorem actualClosedTubeCore_mem (K : KnotType.Representative) (p : KnotComplement.Complement K)
    (hp : p ∈ tubePart K) : actualClosedTubeCore K p = (closedTubeTorusProjection K ⟨p, hp⟩).1 := by
  classical
  simp only [actualClosedTubeCore, dite_eq_left hp]

private theorem actualPath_trans_value_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {a b c : X} {a' b' c' : Y} (f : X → Y) (p : Path a b) (q : Path b c)
    (p' : Path a' b') (q' : Path b' c')
    (hp : ∀ t, f (p t) = p' t) (hq : ∀ t, f (q t) = q' t) :
    ∀ t, f (p.trans q t) = p'.trans q' t := by
  intro t
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

/-- The actual first coordinate of every physical cap is its genuine contracted native core path. -/
theorem actualReferenceBoundaryCap_core_value (m : ℕ) (j : Fin 4) (t : unitInterval) :
    actualClosedTubeCore (positiveRepresentative m)
      (actualReferencePositiveCutArc m _ (actualReferenceBoundaryRadius_pos m)
        (actualReferenceBoundaryRadius_le_puncture m) j t) =
      actualReferenceCoreArc m j (actualReferenceBoundaryParameter m) t := by
  rw [actualClosedTubeCore_mem _ _ (actualReferencePositiveCutArc_mem_tube m _
    (actualReferenceBoundaryRadius_pos m) (actualReferenceBoundaryRadius_le_puncture m)
    (actualReferenceBoundaryRadius_le_tube m) j t)]
  exact actualReferencePositiveCutArc_coreProjection m _ (actualReferenceBoundaryRadius_pos m)
    (actualReferenceBoundaryRadius_le_puncture m) (actualReferenceBoundaryRadius_le_tube m) j t

/-- The actual four-cap inverse projection retains precisely the native core loop and its closed seam. -/
theorem actualReferenceBoundaryFour_core_value (m : ℕ) (t : unitInterval) :
    actualClosedTubeCore (positiveRepresentative m) (actualReferenceBoundarySphereFourLoop m t) =
      actualReferenceCoreFourArcLoop m (actualReferenceBoundaryParameter m) t :=
  actualPath_trans_value_congr _ _ _ _ _
    (actualPath_trans_value_congr _ _ _ _ _
      (actualPath_trans_value_congr _ _ _ _ _ (actualReferenceBoundaryCap_core_value m 0)
        (actualReferenceBoundaryCap_core_value m 1)) (actualReferenceBoundaryCap_core_value m 2))
      (actualReferenceBoundaryCap_core_value m 3) t

/-- Actual projection of the entire canonical boundary access is a genuine native Circle path. -/
def actualReferenceCanonicalCoreAccess (m : ℕ) :
    Path (1 : Circle) (actualReferenceCoreCutPoint m (actualReferenceBoundaryRadius m) 0) where
  toFun t := actualClosedTubeCore (positiveRepresentative m) (actualReferenceCanonicalAccess m t)
  continuous_toFun := by
    have hc := ((closedTubeTorusProjection (positiveRepresentative m)).continuous.comp
      ((actualReferenceCanonicalAccess m).continuous.subtype_mk
        (actualReferenceCanonicalAccess_mem_tube m))).fst
    exact hc.congr (fun t => (actualClosedTubeCore_mem _ _ (actualReferenceCanonicalAccess_mem_tube m t)).symm)
  source' := by
    rw [(actualReferenceCanonicalAccess m).source]
    exact (actualClosedTubeCore_mem _ _ (boundaryComplementMap_mem_tubePart _ (1, 1))).trans
      (congrArg Prod.fst (closedTubeTorusProjection_base (positiveRepresentative m)))
  target' := by
    have he : actualReferenceCanonicalAccess m 1 =
        actualReferencePositiveCutArc m _ (actualReferenceBoundaryRadius_pos m)
          (actualReferenceBoundaryRadius_le_puncture m) 0 0 :=
      (actualReferenceCanonicalAccess m).target.trans
        (actualReferencePositiveCutArc m _ (actualReferenceBoundaryRadius_pos m)
          (actualReferenceBoundaryRadius_le_puncture m) 0).source.symm
    rw [he, actualReferenceBoundaryCap_core_value]
    exact (actualReferenceCoreArc m 0 (actualReferenceBoundaryParameter m)).source

/-- Every point of the actual supported based loop projects to the actual based core with its actual projected access. -/
theorem actualReferenceCanonicalBasedLoop_core_value (m : ℕ) (t : unitInterval) :
    actualClosedTubeCore (positiveRepresentative m) (actualReferenceCanonicalBasedLoop m t) =
      (actualReferenceCanonicalCoreAccess m).trans
        ((actualReferenceCoreFourArcLoop m (actualReferenceBoundaryParameter m)).trans
          (actualReferenceCanonicalCoreAccess m).symm) t := by
  apply actualPath_trans_value_congr _ _ _ _ _ (fun _ => rfl) _ t
  exact actualPath_trans_value_congr _ _ _ _ _ (actualReferenceBoundaryFour_core_value m) (fun _ => rfl)

/-- The actual torus class has the same native first-coordinate class as the genuine reference core. -/
theorem actualReferenceTorusClass_core_class (m : ℕ) :
    (torusProductEquiv.symm (actualReferenceTorusClass m)).1 = positiveClass := by
  have he : (torusProductEquiv.symm (actualReferenceTorusClass m)).1 =
      FundamentalGroup.fromPath ⟦(actualReferenceCanonicalCoreAccess m).trans
        ((actualReferenceCoreFourArcLoop m (actualReferenceBoundaryParameter m)).trans
          (actualReferenceCanonicalCoreAccess m).symm)⟧ := by
    unfold actualReferenceTorusClass
    rw [FundamentalGroup.mapOfEq_apply]
    change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
    apply congrArg Path.Homotopic.Quotient.mk
    apply Path.ext
    funext t
    change (closedTubeTorusProjection (positiveRepresentative m)
      ⟨actualReferenceCanonicalBasedLoop m t, actualReferenceCanonicalBasedLoop_mem_tube m t⟩).1 = _
    rw [← actualClosedTubeCore_mem]
    exact actualReferenceCanonicalBasedLoop_core_value m t
  exact he.trans (actualReferenceCore_class_of_access m (actualReferenceBoundaryParameter m)
    (actualReferenceCanonicalCoreAccess m))

/-- The positive core degree one of the actual reference torus class is a proved output. -/
theorem actualReferenceTorusClass_core_degree (m : ℕ) :
    (torusDeckEquiv (actualReferenceTorusClass m)).toAdd.2 = 1 := by
  simp only [torusDeckEquiv, MulEquiv.trans_apply]
  change (circlePi1EquivInt (torusProductEquiv.symm (actualReferenceTorusClass m)).1).toAdd = 1
  rw [actualReferenceTorusClass_core_class, positive_generator_normalization]
  rfl

/-- The two actual torus classes have the same proved positive core degree and hence an actual integer meridian correction. -/
theorem exists_actual_torus_reference_meridian_correction (m : ℕ) :
    ∃ e : ℤ, diagramTorusClass m = actualReferenceTorusClass m * torusMeridianClass ^ e :=
  actualTorus_same_core_meridian_power _ _
    ((diagramTorusClass_core_degree m).trans (actualReferenceTorusClass_core_degree m).symm)


private def actualCutRadialSet (j : Fin 4) : Set DoubleTwistOverlapRetraction.PuncturedPlane :=
  {p | 0 < p.val 0 - cutY j ∧ p.val 0 - cutY j ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius ∧ p.val 1 = 0}

private theorem actualCutRadial_point (j : Fin 4) (p : DoubleTwistOverlapRetraction.PuncturedPlane)
    (hp : p ∈ actualCutRadialSet j) : circleAtRadius j (p.val 0 - cutY j) hp.1 hp.2.1 1 = p := by
  apply Subtype.ext
  ext i
  fin_cases i
  · change cutY j + (p.val 0 - cutY j) * 1 = p.val 0
    ring
  · simpa [circleAtRadius] using hp.2.2.symm

private def actualCutRadialBlend (j : Fin 4) (p q : unitInterval → DoubleTwistOverlapRetraction.PuncturedPlane)
    (v : unitInterval × unitInterval) : ℝ :=
  (1 - (v.1 : ℝ)) * ((p v.2).val 0 - cutY j) + (v.1 : ℝ) * ((q v.2).val 0 - cutY j)

private theorem actualCutRadialBlend_pos (j : Fin 4) (p q : unitInterval → DoubleTwistOverlapRetraction.PuncturedPlane)
    (hp : ∀ t, p t ∈ actualCutRadialSet j) (hq : ∀ t, q t ∈ actualCutRadialSet j)
    (v : unitInterval × unitInterval) : 0 < actualCutRadialBlend j p q v := by
  by_cases h : (v.1 : ℝ) = 0
  · simpa [actualCutRadialBlend, h] using (hp v.2).1
  · have hs : 0 < (v.1 : ℝ) := lt_of_le_of_ne v.1.2.1 (Ne.symm h)
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr v.1.2.2) (hp v.2).1.le) (mul_pos hs (hq v.2).1)

private theorem actualCutRadialBlend_le (j : Fin 4) (p q : unitInterval → DoubleTwistOverlapRetraction.PuncturedPlane)
    (hp : ∀ t, p t ∈ actualCutRadialSet j) (hq : ∀ t, q t ∈ actualCutRadialSet j)
    (v : unitInterval × unitInterval) :
    actualCutRadialBlend j p q v ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius := by
  have ha := mul_le_mul_of_nonneg_left (hp v.2).2.1 (sub_nonneg.mpr v.1.2.2)
  have hb := mul_le_mul_of_nonneg_left (hq v.2).2.1 v.1.2.1
  dsimp [actualCutRadialBlend]
  nlinarith

set_option backward.isDefEq.respectTransparency false in
/-- Native relative-endpoint homotopy of actual radial paths; positive zero-avoiding radii are derived throughout. -/
def actualCutRadialPathHomotopy (j : Fin 4) {a b : DoubleTwistOverlapRetraction.PuncturedPlane}
    (p q : Path a b) (hp : ∀ t, p t ∈ actualCutRadialSet j) (hq : ∀ t, q t ∈ actualCutRadialSet j) :
    p.Homotopy q where
  toFun v := circleAtRadius j (actualCutRadialBlend j p q v)
    (actualCutRadialBlend_pos j p q hp hq v) (actualCutRadialBlend_le j p q hp hq v) 1
  continuous_toFun := by
    have hp0 : Continuous (fun v : unitInterval × unitInterval => (p v.2).val 0) :=
      (continuous_apply 0).comp (continuous_subtype_val.comp (p.continuous.comp continuous_snd))
    have hq0 : Continuous (fun v : unitInterval × unitInterval => (q v.2).val 0) :=
      (continuous_apply 0).comp (continuous_subtype_val.comp (q.continuous.comp continuous_snd))
    have hs : Continuous (fun v : unitInterval × unitInterval => (v.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hc : Continuous (fun v : unitInterval × unitInterval => actualCutRadialBlend j p q v) :=
      ((continuous_const.sub hs).mul (hp0.sub continuous_const)).add
        (hs.mul (hq0.sub continuous_const))
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun v : unitInterval × unitInterval => cutY j + actualCutRadialBlend j p q v * 1)
      exact (continuous_const.add hc).congr (fun v => by
        change cutY j + actualCutRadialBlend j p q v = cutY j + actualCutRadialBlend j p q v * 1
        rw [mul_one])
    · change Continuous (fun v : unitInterval × unitInterval => actualCutRadialBlend j p q v * 0)
      exact hc.mul continuous_const
  map_zero_left t := by
    simpa [actualCutRadialBlend] using actualCutRadial_point j (p t) (hp t)
  map_one_left t := by
    simpa [actualCutRadialBlend] using actualCutRadial_point j (q t) (hq t)
  prop' v t ht := by
    change circleAtRadius j (actualCutRadialBlend j p q (v, t))
      (actualCutRadialBlend_pos j p q hp hq (v, t)) (actualCutRadialBlend_le j p q hp hq (v, t)) 1 = p t
    have he : p t = q t := by
      rcases ht with ht | ht
      · rw [ht]
        exact p.source.trans q.source.symm
      · rw [mem_singleton_iff] at ht
        rw [ht]
        exact p.target.trans q.target.symm
    have hr : actualCutRadialBlend j p q (v, t) = (p t).val 0 - cutY j := by
      simp only [actualCutRadialBlend, he]
      ring
    simpa only [hr] using actualCutRadial_point j (p t) (hp t)

private theorem actualRadialAccess_mem (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius) (t : unitInterval) :
    radialAccess j r hr hmax t ∈ actualCutRadialSet j := by
  change 0 < (radialAccess j r hr hmax t).val 0 - cutY j ∧
    (radialAccess j r hr hmax t).val 0 - cutY j ≤ KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius ∧
      (radialAccess j r hr hmax t).val 1 = 0
  rw [radialAccess_val]
  simpa using (show 0 < shrinkRadius r t ∧ shrinkRadius r t ≤
    KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius ∧ (0 : ℝ) = 0 from
      ⟨shrinkRadius_pos r hr t, shrinkRadius_le r hmax t, rfl⟩)

private theorem actualReferenceSmallRadialPath_mem_radial (m : ℕ) (t : unitInterval) :
    actualReferenceSmallRadialPath m t ∈ actualCutRadialSet 0 := by
  change 0 < cutY 0 + actualReferenceSmallRadialRadius m t * 1 - cutY 0 ∧
    cutY 0 + actualReferenceSmallRadialRadius m t * 1 - cutY 0 ≤
      KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius ∧ actualReferenceSmallRadialRadius m t * 0 = 0
  simpa only [mul_one, mul_zero, add_sub_cancel_left] using
    (show 0 < actualReferenceSmallRadialRadius m t ∧ actualReferenceSmallRadialRadius m t ≤
      KnotHolonomy.Topology.FourPuncturedPlane.meridianRadius ∧ (0 : ℝ) = 0 from
      ⟨actualReferenceSmallRadialRadius_pos m t,
        (actualReferenceSmallRadialRadius_le_winding m t).trans (windingRadius_le_quarter m 0), rfl⟩)

/-- The original quarter-to-small radial trace followed by the actual small-to-reference trace is the genuine direct trace up to native homotopy. -/
theorem actualReferenceRadialComposition_homotopic (m : ℕ) :
    ((radialAccess 0 (windingRadius m 0) (windingRadius_pos m 0) (windingRadius_le_quarter m 0)).trans
      (actualReferenceSmallRadialPath m)).Homotopic
        (radialAccess 0 (actualReferenceBoundaryRadius m) (actualReferenceBoundaryRadius_pos m)
          (actualReferenceBoundaryRadius_le_puncture m)) :=
  ⟨actualCutRadialPathHomotopy 0 _ _
    (actualPath_mem_trans _ _ _ (actualRadialAccess_mem 0 _ (windingRadius_pos m 0) (windingRadius_le_quarter m 0))
      (actualReferenceSmallRadialPath_mem_radial m))
    (actualRadialAccess_mem 0 _ (actualReferenceBoundaryRadius_pos m) (actualReferenceBoundaryRadius_le_puncture m))⟩

/-- Positive chart image of the original actual reference access, at the unchanged original cover basepoint. -/
def actualReferencePositiveSpatialAccess (m : ℕ) :
    Path (DoubleTwistComplementInfinity.positiveChartComplementMap m (coverBasePoint m))
      (DoubleTwistComplementInfinity.positiveChartComplementMap m
        (actualReferenceCutPoint m (actualReferenceBoundaryRadius m) (actualReferenceBoundaryRadius_pos m)
          (actualReferenceBoundaryRadius_le_puncture m) 0)) :=
  (actualReferenceSpatialAccess m _ (actualReferenceBoundaryRadius_pos m)
    (actualReferenceBoundaryRadius_le_puncture m)).map
      (DoubleTwistComplementInfinity.positiveChartComplementMap m).continuous

set_option backward.isDefEq.respectTransparency false in
theorem actualReferencePositiveSpatialAccess_eq (m : ℕ) :
    actualReferencePositiveSpatialAccess m = (originalSphereAccess m 0).trans
      (((radialAccess 0 (actualReferenceBoundaryRadius m) (actualReferenceBoundaryRadius_pos m)
        (actualReferenceBoundaryRadius_le_puncture m)).map (positivePlaneMap m).continuous).trans
        ((actualReferenceQuarterArc 0 (actualReferenceBoundaryRadius m) (actualReferenceBoundaryRadius_pos m)
          (actualReferenceBoundaryRadius_le_puncture m)).map (positivePlaneMap m).continuous)) := by
  apply Path.ext
  funext t
  exact actualPath_trans_value_congr (positivePlaneMap m) (KnotHolonomy.Topology.FourPuncturedPlane.baseWhisker 0)
    ((radialAccess 0 (actualReferenceBoundaryRadius m) (actualReferenceBoundaryRadius_pos m)
      (actualReferenceBoundaryRadius_le_puncture m)).trans
        (actualReferenceQuarterArc 0 (actualReferenceBoundaryRadius m) (actualReferenceBoundaryRadius_pos m)
          (actualReferenceBoundaryRadius_le_puncture m))) _ _ (fun _ => rfl)
    (actualPath_trans_value_congr (positivePlaneMap m) _ _ _ _ (fun _ => rfl) (fun _ => rfl)) t

private theorem actualQuotient_trans_symm_rest {X : Type*} [TopologicalSpace X] {a b c : X}
    (q : Path.Homotopic.Quotient a b) (r : Path.Homotopic.Quotient a c) :
    q.trans (q.symm.trans r) = r := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

private theorem actualQuotient_splice_cancel {X : Type*} [TopologicalSpace X] {a b c d e f : X}
    (O : Path a b) (S : Path b c) (B : Path c d) (R : Path c e) (Q : Path e f) :
    Path.Homotopic.Quotient.mk ((O.trans (S.trans B)).trans (B.symm.trans (R.trans Q))) =
      Path.Homotopic.Quotient.mk (O.trans ((S.trans R).trans Q)) := by
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, actualQuotient_trans_symm_rest]

set_option backward.isDefEq.respectTransparency false in
/-- The frozen canonical whisker and the actual supported access recover precisely the original spatial reference access, including literal radial cancellation. -/
theorem actualReferencePositiveAccess_quotient (m : ℕ) :
    Path.Homotopic.Quotient.mk ((cutPeripheralWhisker m 0).trans (actualReferenceCanonicalAccess m)) =
      Path.Homotopic.Quotient.mk (actualReferencePositiveSpatialAccess m) := by
  let O := originalSphereAccess m 0
  let S := (radialAccess 0 (windingRadius m 0) (windingRadius_pos m 0) (windingRadius_le_quarter m 0)).map
    (positivePlaneMap m).continuous
  let B := smallCircleCanonicalAccess m 0
  let R := (actualReferenceSmallRadialPath m).map (positivePlaneMap m).continuous
  let Q := (actualReferenceQuarterArc 0 (actualReferenceBoundaryRadius m) (actualReferenceBoundaryRadius_pos m)
    (actualReferenceBoundaryRadius_le_puncture m)).map (positivePlaneMap m).continuous
  let T := (radialAccess 0 (actualReferenceBoundaryRadius m) (actualReferenceBoundaryRadius_pos m)
    (actualReferenceBoundaryRadius_le_puncture m)).map (positivePlaneMap m).continuous
  have hrad : (S.trans R).Homotopic T := by
    have hh := (actualReferenceRadialComposition_homotopic m).map (positivePlaneMap m)
    rw [Path.map_trans] at hh
    exact hh
  have hsplice : Path.Homotopic.Quotient.mk ((cutPeripheralWhisker m 0).trans (actualReferenceCanonicalAccess m)) =
      Path.Homotopic.Quotient.mk (O.trans ((S.trans R).trans Q)) := by
    unfold cutPeripheralWhisker actualReferenceCanonicalAccess actualReferenceSmallSphereRadialPath
    rw [actualShrinkingHomotopy_trace]
    exact actualQuotient_splice_cancel O S B R Q
  have hcomp : (O.trans ((S.trans R).trans Q)).Homotopic (O.trans (T.trans Q)) :=
    (Path.Homotopic.refl O).hcomp (hrad.hcomp (Path.Homotopic.refl Q))
  have he : O.trans (T.trans Q) = actualReferencePositiveSpatialAccess m :=
    (actualReferencePositiveSpatialAccess_eq m).symm
  exact hsplice.trans ((Quotient.sound hcomp).trans (congrArg Path.Homotopic.Quotient.mk he))



private theorem actualTransport_reference_loop {X : Type*} [TopologicalSpace X] {a b c : X}
    (w : Path a b) (A : Path a c) (B : Path b c) (L : Path c c)
    (hA : Path.Homotopic.Quotient.mk A = Path.Homotopic.Quotient.mk (w.trans B)) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath w
      (FundamentalGroup.fromPath ⟦A.trans (L.trans A.symm)⟧) =
        FundamentalGroup.fromPath ⟦B.trans (L.trans B.symm)⟧ := by
  have hs : Path.Homotopic.Quotient.mk A.symm = Path.Homotopic.Quotient.mk (w.trans B).symm := by
    simpa only [Path.Homotopic.Quotient.mk_symm] using
      congrArg (fun v : Path.Homotopic.Quotient a c => v.symm) hA
  change Path.Homotopic.Quotient.mk (w.symm.trans ((A.trans (L.trans A.symm)).trans w)) =
    Path.Homotopic.Quotient.mk (B.trans (L.trans B.symm))
  simp only [Path.Homotopic.Quotient.mk_trans]
  rw [hA, hs]
  simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, actualQuotient_symm_trans_rest,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]

set_option backward.isDefEq.respectTransparency false in
/-- The SAME positive chart maps the original closed spatial reference to its actual four positive caps, removing only native concat padding. -/
theorem actualReferenceSpatialClass_positive (m : ℕ) :
    DoubleTwistComplementInfinity.positiveInfinityGroupEquiv m
      (actualReferenceSpatialClass m _ (actualReferenceBoundaryRadius_pos m) (actualReferenceBoundaryRadius_le_puncture m)) =
        FundamentalGroup.fromPath ⟦(actualReferencePositiveSpatialAccess m).trans
          ((actualReferenceBoundarySphereFourLoop m).trans (actualReferencePositiveSpatialAccess m).symm)⟧ := by
  rw [DoubleTwistComplementInfinity.positiveInfinityGroupEquiv_apply]
  have hh : (actualBasedReferenceLoop m _ (actualReferenceBoundaryRadius_pos m)
      (actualReferenceBoundaryRadius_le_puncture m)).Homotopic
    ((actualReferenceSpatialAccess m _ (actualReferenceBoundaryRadius_pos m) (actualReferenceBoundaryRadius_le_puncture m)).trans
      ((actualReferenceExplicitFourArcLoop m _ (actualReferenceBoundaryRadius_pos m)
        (actualReferenceBoundaryRadius_le_puncture m)).trans
          (actualReferenceSpatialAccess m _ (actualReferenceBoundaryRadius_pos m) (actualReferenceBoundaryRadius_le_puncture m)).symm)) :=
    (Path.Homotopic.refl _).hcomp
      ((actualReferenceFourArcLoop_homotopic_explicit m _ (actualReferenceBoundaryRadius_pos m)
        (actualReferenceBoundaryRadius_le_puncture m)).hcomp (Path.Homotopic.refl _))
  have hm := hh.map (DoubleTwistComplementInfinity.positiveChartComplementMap m)
  have he : (((actualReferenceSpatialAccess m _ (actualReferenceBoundaryRadius_pos m)
      (actualReferenceBoundaryRadius_le_puncture m)).trans
    ((actualReferenceExplicitFourArcLoop m _ (actualReferenceBoundaryRadius_pos m)
      (actualReferenceBoundaryRadius_le_puncture m)).trans
        (actualReferenceSpatialAccess m _ (actualReferenceBoundaryRadius_pos m)
          (actualReferenceBoundaryRadius_le_puncture m)).symm)).map
      (DoubleTwistComplementInfinity.positiveChartComplementMap m).continuous) =
    (actualReferencePositiveSpatialAccess m).trans
      ((actualReferenceBoundarySphereFourLoop m).trans (actualReferencePositiveSpatialAccess m).symm) := by
    have hfour : (actualReferenceExplicitFourArcLoop m _ (actualReferenceBoundaryRadius_pos m)
        (actualReferenceBoundaryRadius_le_puncture m)).map
      (DoubleTwistComplementInfinity.positiveChartComplementMap m).continuous =
        actualReferenceBoundarySphereFourLoop m := by
      unfold actualReferenceExplicitFourArcLoop
      rw [Path.map_trans, Path.map_trans, Path.map_trans]
      rfl
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm, hfour]
    rfl
  change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
  exact (Quotient.sound hm).trans (congrArg Path.Homotopic.Quotient.mk he)

set_option backward.isDefEq.respectTransparency false in
/-- The original based spatial reference and the actual canonical supported reference are the SAME class after the fixed original whisker. -/
theorem actualReferenceSpatialClass_boundary (m : ℕ) :
    positiveBoundaryGroupEquiv m
      (actualReferenceSpatialClass m _ (actualReferenceBoundaryRadius_pos m) (actualReferenceBoundaryRadius_le_puncture m)) =
        boundaryComplementHom (positiveRepresentative m) (actualReferenceTorusClass m) := by
  have hc : positiveBoundaryGroupEquiv m
      (actualReferenceSpatialClass m _ (actualReferenceBoundaryRadius_pos m) (actualReferenceBoundaryRadius_le_puncture m)) =
        FundamentalGroup.fromPath ⟦actualReferenceCanonicalBasedLoop m⟧ := by
    change FundamentalGroup.fundamentalGroupMulEquivOfPath (cutPeripheralWhisker m 0)
      (DoubleTwistComplementInfinity.positiveInfinityGroupEquiv m
        (actualReferenceSpatialClass m _ (actualReferenceBoundaryRadius_pos m) (actualReferenceBoundaryRadius_le_puncture m))) =
          FundamentalGroup.fromPath ⟦actualReferenceCanonicalBasedLoop m⟧
    rw [actualReferenceSpatialClass_positive]
    exact actualTransport_reference_loop (cutPeripheralWhisker m 0) (actualReferencePositiveSpatialAccess m)
      (actualReferenceCanonicalAccess m) (actualReferenceBoundarySphereFourLoop m)
      (actualReferencePositiveAccess_quotient m).symm
  exact hc.trans (actualReferenceCanonicalBasedLoop_boundary m)

/-- The actual reference torus element has the previously computed original spatial cut word. -/
theorem actualReferenceTorusClass_presented_word (m : ℕ) :
    positiveComplementPi1EquivCutPresented m
      (boundaryComplementHom (positiveRepresentative m) (actualReferenceTorusClass m)) = modelCutWord m := by
  rw [← actualReferenceSpatialClass_boundary m]
  change spatialPi1EquivCutPresented m
    ((positiveBoundaryGroupEquiv m).symm ((positiveBoundaryGroupEquiv m)
      (actualReferenceSpatialClass m _ (actualReferenceBoundaryRadius_pos m) (actualReferenceBoundaryRadius_le_puncture m)))) = _
  rw [MulEquiv.symm_apply_apply]
  exact actualReferenceSpatialClass_word m _ (actualReferenceBoundaryRadius_pos m) (actualReferenceBoundaryRadius_le_puncture m)

/-- Actual based original parallel, for every valid radius, is the actual reference cut word times its proved integer meridian correction. -/
theorem actual_spatial_parallel_word (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    ∃ e : ℤ, spatialPi1EquivCutPresented m (diagramSpatialClass m δ hδ hmax) = modelCutWord m * (cutA m)^e := by
  rcases exists_actual_torus_reference_meridian_correction m with ⟨e, he⟩
  refine ⟨e, ?_⟩
  rw [diagramSpatialClass_cutPresented, he, map_mul, map_zpow, map_mul, map_zpow]
  change positiveComplementPi1EquivCutPresented m
    (boundaryComplementHom (positiveRepresentative m) (actualReferenceTorusClass m)) *
      (positiveComplementPi1EquivCutPresented m (complementMeridian (positiveRepresentative m))) ^ e = _
  rw [actualReferenceTorusClass_presented_word, positiveComplementPi1EquivCutPresented_meridian_eq_of]
  rfl

/-- Concrete original spatial parallel supplier; no word or zero-framing hypothesis appears in its inputs. -/
theorem exists_actual_spatial_parallel_word (m : ℕ) (_hm : 2 ≤ m) :
    ∃ δ : ℝ, ∃ hδ : 0 < δ, ∃ hmax : δ ≤ parallelRadiusBound m, ∃ e : ℤ,
      DoubleTwistComplementPushout.spatialPi1EquivCutPresented m
        (diagramSpatialClass m δ hδ hmax) = modelCutWord m * (cutA m)^e := by
  rcases actual_spatial_parallel_word m (actualParallelRadius m) (actualParallelRadius_pos m)
    (actualParallelRadius_le m) with ⟨e, he⟩
  exact ⟨actualParallelRadius m, actualParallelRadius_pos m, actualParallelRadius_le m, e, he⟩

open DoubleTwistPresentationComparison DoubleTwistCanonicalPeripheral
open KnotHolonomy.Dots.Interface KnotHolonomy.Dots.V2

/-- Actual preferred longitude in the unchanged original C presentation, consuming the newly proved spatial supplier directly. -/
theorem actual_preferredLongitude_presentation (m : ℕ) (hm : 2 ≤ m) :
    positiveComplementPi1EquivCPresentation m (preferredLongitude m) = CPresentation.longitude m := by
  rcases exists_actual_spatial_parallel_word m hm with ⟨δ, hδ, hmax, e, hword⟩
  exact presentation_preferred_of_spatial_word m δ hδ hmax e hword

/-- Original RepresentationInput, same actual nonzero vector, actual meridian and preferred phases; there is no remaining spatial-word premise. -/
theorem actual_same_vector_preferred_eigenvalues
    (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) (hx : x ∈ spectralParameters m) :
    RepresentationInput.eigenvector m hm x hx ≠ 0 ∧
      (RepresentationInput.representation m hm x hx (complementMeridian (positiveRepresentative m)) :
        SU2Characters.CMatrix).mulVec (RepresentationInput.eigenvector m hm x hx) =
          RepresentationInput.meridianPhase m hm x • RepresentationInput.eigenvector m hm x hx ∧
      (RepresentationInput.representation m hm x hx (preferredLongitude m) : SU2Characters.CMatrix).mulVec
        (RepresentationInput.eigenvector m hm x hx) =
          RepresentationInput.modelLongitudePhase m hm x • RepresentationInput.eigenvector m hm x hx := by
  rcases exists_actual_spatial_parallel_word m hm with ⟨δ, hδ, hmax, e, hword⟩
  exact same_vector_preferred_eigenvalues_of_spatial_word m hm x hx δ hδ hmax e hword

-- Full originating declaration audit and ROOT integration/freeze remain separate obligations.

end KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.diagramSpatialClass_eq_actualBasedLoop
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualSpatialCutLoopClass_radius_independent

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualSpatialSourceLoop_cut_event
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualSpatialSourceLoop_closed_seam

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.diagramSpatialClass_eq_actualFourCutLoop

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualRawCurve_cut_tangent
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualParallel_cut_coordinates

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualCutEndpoint_planeSpatialMap

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualParallel_right_clock_windows
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualParallel_left_clock_windows

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualSpatialCutArc_all_four_factors

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualRightUntwistedCutArc_coordinates
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualLeftUntwistedCutArc_coordinates

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualSmallCutCircle_K_spatial_inverse
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualSmallCutCircle_L_spatial_inverse

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferenceArcRaw_not_mem_curve
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferenceArcRaw_zero

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferenceArcRaw_target
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferenceFourArcLoop

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferenceCutArc_all_four_factors
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferenceCutArc_forward_height

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferencePlanarAccess_upper
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferenceSpatialClass

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualUnrotatedPlanarCutMap
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualPlanarReferenceCap_physical

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualPlanarReferenceCap_homotopic

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualPlanarReferenceInterpolation_region
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualFactorReferenceCap_homotopic

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferenceAccessTail_fixed
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferenceAccessDifferenceClass_eq_frozen
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferenceAccessDifferenceClass_K_outer
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferenceAccessDifferenceClass_L_inner

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferenceAccessDifferenceClass_K_all
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferenceAccessDifferenceClass_L_all

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualCapFactorHomeomorph
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualCapFactorHomeomorph_cut
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualPhysicalFactorReferenceForward_homotopic

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualFactorBasedReferenceForwardLoop_all_words

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualCapGroupEquiv_cut
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualCapPlaneGroupEquiv_word_fixed
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualPhysicalFactorBasedReferenceLoop_all_words

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualSpatialReferenceCapBasedLoop_class
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferenceSpatialClass_four_cap_product

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualSpatialCutPresentedHom_meridian
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferenceSpatialClass_word

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.exists_actualReferenceTubeRadius
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferenceSourceCoordinates_zero
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferenceSourceCoordinates_normal_ne_zero

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferenceComparisonRadius_pos
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferenceCoreFourArcLoop_joint_continuous
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferenceCoreArc_zero_coordinates

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferenceBasedCoreLoopHomotopy

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualOriginalCoreFourArcLoop_homotopic
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferenceCoreFourArcLoop_zero_homotopic

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferenceBasedCoreLoop_zero_class
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferenceBasedCoreLoop_degree_one

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferenceCore_class_of_access
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferencePuncturedCoordinates_map

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferencePositiveCutArc_coreProjection
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferenceQuarterArc_mem_tube
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualTorus_same_core_meridian_power

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferenceCanonicalBasedLoop_boundary

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferenceTorusClass_core_degree
#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.exists_actual_torus_reference_meridian_correction

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferencePositiveAccess_quotient

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actualReferenceSpatialClass_boundary

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actual_spatial_parallel_word

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.exists_actual_spatial_parallel_word

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actual_preferredLongitude_presentation

#print axioms KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord.actual_same_vector_preferred_eigenvalues
