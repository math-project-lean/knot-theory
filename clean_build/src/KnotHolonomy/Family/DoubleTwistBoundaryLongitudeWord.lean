import KnotHolonomy.Family.DoubleTwistCutBoundaryWords
import KnotHolonomy.Family.DoubleTwistParallelFraming
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Order.IntermediateValue

/-!
# Actual source-cap word of the positive double-twist parallel

This file develops the actual four chronological cap paths, reference gates,
and local punctured-tube winding comparisons. Source, accesses, positive
normal convention and native reversed path product are the frozen ones.
The final declarations compute the geometric raw word and its preferred-word caller.
No desired word or local-generator identification is supplied as an input.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators
set_option maxHeartbeats 150000
namespace KnotHolonomy.Family.DoubleTwistBoundaryLongitudeWord
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistIntervals
open DoubleTwistPieceData DoubleTwistPieceEvaluations DoubleTwistEmbedding
open DoubleTwistComplementCover DoubleTwistCutOrientation DoubleTwistCutMeridians
open DoubleTwistCutMeridianLocalWinding DoubleTwistCutMeridianComparison
open DoubleTwistBoundaryLongitudeTrace
open KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood KnotExteriorPolarCoordinates
open KnotExteriorPeripheralLoops
open KnotHolonomy.Topology.CircleFundamentalGroup

/-- The original chronological start clock, without reordering the cut indices. -/
def capStartClock (m : ℕ) (j : Fin 4) : ℝ := cutClock m j

/-- The final cap ends at the next literal period's j0 clock. -/
def capEndClock (m : ℕ) : Fin 4 → ℝ :=
  ![cutClock m 1, cutClock m 2, cutClock m 3, period m + cutClock m 0]

/-- Original cyclic cut successor. -/
def capNextCut : Fin 4 → Fin 4 := ![1, 2, 3, 0]

theorem capClock_lt (m : ℕ) (j : Fin 4) : capStartClock m j < capEndClock m j := by
  have hw := width_ge_two m
  fin_cases j <;> norm_num [capStartClock, capEndClock, cutClock, period] <;> linarith

theorem capClock_length_lt_period (m : ℕ) (j : Fin 4) :
    capEndClock m j - capStartClock m j < period m := by
  have hw := width_ge_two m
  fin_cases j <;> norm_num [capStartClock, capEndClock, cutClock, period] <;> linarith

/-- A fixed actual quarter-clock padding, lying in the proved cut collars. -/
def capClockLeft (m : ℕ) (j : Fin 4) : ℝ := capStartClock m j - 1 / 4

def capClockRight (m : ℕ) (j : Fin 4) : ℝ := capEndClock m j + 1 / 4

theorem capClock_padding_proper (m : ℕ) (j : Fin 4) :
    capClockRight m j - capClockLeft m j < period m := by
  have hw := width_ge_two m
  fin_cases j <;>
    norm_num [capClockRight, capClockLeft, capStartClock, capEndClock, cutClock, period] <;>
    linarith

theorem capStartClock_mem_interior (m : ℕ) (j : Fin 4) :
    capClockLeft m j < capStartClock m j ∧ capStartClock m j < capClockRight m j := by
  have h := capClock_lt m j
  dsimp [capClockLeft, capClockRight]
  constructor <;> linarith

theorem capEndClock_mem_interior (m : ℕ) (j : Fin 4) :
    capClockLeft m j < capEndClock m j ∧ capEndClock m j < capClockRight m j := by
  have h := capClock_lt m j
  dsimp [capClockLeft, capClockRight]
  constructor <;> linarith

abbrev CapClockInterval (m : ℕ) (j : Fin 4) :=
  Icc (capClockLeft m j) (capClockRight m j)

/-- The literal affine clock on one chronological cap. -/
def capClockAt (m : ℕ) (j : Fin 4) (u : unitInterval) : ℝ :=
  (1 - (u : ℝ)) * capStartClock m j + (u : ℝ) * capEndClock m j

theorem capClockAt_mem (m : ℕ) (j : Fin 4) (u : unitInterval) :
    capClockAt m j u ∈ CapClockInterval m j := by
  have h := capClock_lt m j
  have hu0 := u.property.1
  have hu1 := u.property.2
  dsimp [capClockAt, CapClockInterval, capClockLeft, capClockRight]
  constructor <;> nlinarith

@[simp] theorem capClockAt_zero (m : ℕ) (j : Fin 4) :
    capClockAt m j 0 = capStartClock m j := by simp [capClockAt]

@[simp] theorem capClockAt_one (m : ℕ) (j : Fin 4) :
    capClockAt m j 1 = capEndClock m j := by simp [capClockAt]

private def cutAffineOffset (m : ℕ) : Fin 4 → ℝ :=
  ![0, 4 * width m + 14, -4 * width m - 20, 8 * width m + 41]

set_option backward.isDefEq.respectTransparency false in
private theorem runPoint_eq_affine_cut_collar (m : ℕ) (j : Fin 4) :
    EqOn (runPoint m (cutRun j)) (runAffine m (cutRun j))
      (Icc (cutClock m j - 1 / 2) (cutClock m j + 1 / 2)) := by
  intro t ht
  fin_cases j
  · have hc : correction m 0 (t - 1) = 0 := by
      apply correction_zero_collar
      right
      norm_num [cutClock, width] at ht ⊢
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
      norm_num [cutClock, width] at ht ⊢
      linarith [ht.2]
    simp [cutRun, runPoint, runCorrection, hc0, hc1]
  · have hc : correction m 1 (t - 5 * width m - 25) = 0 := by
      apply correction_zero_collar
      left
      norm_num [cutClock] at ht
      linarith [ht.2]
    simp [cutRun, runPoint, runCorrection, hc]
  · simp [cutRun, runPoint, runCorrection]

set_option backward.isDefEq.respectTransparency false in
/-- The FULL actual derivative at each cut; transverse y,z components vanish. -/
theorem rawCurve_deriv_cutClock_vector (m : ℕ) (j : Fin 4) :
    deriv (rawCurve m) (cutClock m j) = (Pi.single 0 (cutDirection j) : Space) := by
  rw [rawCurve_deriv_eq_runPoint m (cutRun j) _ (cutClock_mem_run m j)]
  have hd := deriv_eq_of_eqOn_Icc
    (by linarith : cutClock m j - 1 / 2 < cutClock m j + 1 / 2)
    (runPoint_smooth m (cutRun j)) (runAffine_smooth m (cutRun j))
    (runPoint_eq_affine_cut_collar m j)
    (by constructor <;> linarith : cutClock m j ∈
      Icc (cutClock m j - 1 / 2) (cutClock m j + 1 / 2))
  rw [hd]
  have ha : HasDerivAt (runAffine m (cutRun j))
      (Pi.single 0 (cutDirection j) : Space) (cutClock m j) := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · convert! ((hasDerivAt_id (cutClock m j)).const_mul (cutDirection j)).add_const
          (cutAffineOffset m j) using 1
      · funext t
        fin_cases j <;> simp [runAffine, cutRun, cutDirection, cutAffineOffset] <;> ring
      · simp
    · convert! hasDerivAt_const (cutClock m j) (cutY j) using 1
      funext t
      fin_cases j <;> simp [runAffine, cutRun, cutY]
    · convert! hasDerivAt_const (cutClock m j) (0 : ℝ) using 1
      funext t
      fin_cases j <;> simp [runAffine, cutRun]
  exact ha.deriv

/-- Literal actual angular derivative, retaining the source-clock scale. -/
theorem rawAngularTangent_cut (m : ℕ) (j : Fin 4) :
    rawAngularTangent m (cutSource m j) =
      sourceClockScale m • (Pi.single 0 (cutDirection j) : Space) := by
  have hd := spatialAngular_hasDerivAt m (cutClock m j) (cutClock_mem_Ico m j)
  rw [rawCurve_deriv_cutClock_vector] at hd
  exact hd.deriv

/-- Literal unnormalized projected-perpendicular at ALL original cuts. -/
theorem diagramDirection_cut (m : ℕ) (j : Fin 4) :
    diagramDirection m (cutSource m j) =
      sourceClockScale m • (Pi.single 1 (cutDirection j) : Space) := by
  ext i
  fin_cases i <;> simp [diagramDirection, rawAngularTangent_cut]

/-- The raw parallel endpoint, including the negative phases at j1 and j3. -/
theorem rawParallel_cut (m : ℕ) (δ : ℝ) (j : Fin 4) :
    rawParallel m δ (cutSource m j) =
      ![cutAxis m, cutY j + diagramCutRadius m δ * cutDirection j, 0] := by
  have hg : circleCurve m (cutSource m j) = cutPoint m j :=
    (circleCurve_scaled_exp m _ (cutClock_mem_Ico m j)).trans (rawCurve_cutClock m j)
  rw [rawParallel, hg, diagramDirection_cut]
  ext i
  fin_cases i <;> simp [cutPoint, diagramCutRadius]
  all_goals ring

/-- The actual cut endpoint phase, in the SAME original cut order. -/
def cutEndpointPhase (j : Fin 4) : Circle :=
  ⟨(cutDirection j : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    fin_cases j <;> norm_num [cutDirection]⟩

@[simp] theorem cutEndpointPhase_re (j : Fin 4) :
    (cutEndpointPhase j : ℂ).re = cutDirection j := rfl

@[simp] theorem cutEndpointPhase_im (j : Fin 4) :
    (cutEndpointPhase j : ℂ).im = 0 := rfl

theorem cutExponent_sq (j : Fin 4) : cutExponent j * cutExponent j = 1 := by
  fin_cases j <;> norm_num [cutExponent]


private theorem scaledExp_injOn_short_Icc {a b c : ℝ} (hc : 0 < c) (hlen : b - a < c) :
    InjOn (fun t : ℝ => Circle.exp (2 * Real.pi / c * t)) (Icc a b) := by
  intro x hx y hy hxy
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp hxy
  have hnclock : x = y + (n : ℝ) * c := by
    calc
      x = c / (2 * Real.pi) * (2 * Real.pi / c * x) := by
        field_simp [hc.ne', Real.pi_ne_zero]
      _ = c / (2 * Real.pi) * (2 * Real.pi / c * y + (n : ℝ) * (2 * Real.pi)) := by
        rw [hn]
      _ = y + (n : ℝ) * c := by
        field_simp [hc.ne', Real.pi_ne_zero]
  rcases lt_trichotomy n 0 with hnneg | hnzero | hnpos
  · have hni : n ≤ -1 := by omega
    have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast hni
    have hp : (n : ℝ) * c ≤ -c := by
      simpa using mul_le_mul_of_nonneg_right hnr hc.le
    linarith [hx.1, hy.2]
  · simpa [hnzero] using hnclock
  · have hni : 1 ≤ n := by omega
    have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hni
    have hp : c ≤ (n : ℝ) * c := by
      simpa using mul_le_mul_of_nonneg_right hnr hc.le
    linarith [hx.2, hy.1]

/-- The actual proper source arc has its literal unwrapped clock coordinate. -/
def capSourceClockMap (m : ℕ) (j : Fin 4) : C(CapClockInterval m j, Circle) where
  toFun t := Circle.exp (2 * Real.pi / period m * (t : ℝ))
  continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)

theorem capSourceClockMap_injective (m : ℕ) (j : Fin 4) :
    Injective (capSourceClockMap m j) := by
  intro x y h
  apply Subtype.ext
  exact scaledExp_injOn_short_Icc (period_pos m) (capClock_padding_proper m j)
    x.property y.property h

theorem capSourceClockMap_isClosedEmbedding (m : ℕ) (j : Fin 4) :
    Topology.IsClosedEmbedding (capSourceClockMap m j) :=
  (capSourceClockMap m j).continuous.isClosedEmbedding (capSourceClockMap_injective m j)

/-- Literal four cap source paths, including the final actual periodic seam. -/
def capSourcePath (m : ℕ) (j : Fin 4) :
    Path (cutSource m j) (cutSource m (capNextCut j)) where
  toFun t := Circle.exp (2 * Real.pi / period m * capClockAt m j t)
  continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul
    (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)))
  source' := by simp [capClockAt, capStartClock, cutSource]
  target' := by
    fin_cases j
    · simp [capClockAt, capEndClock, capNextCut, cutSource]
    · simp [capClockAt, capEndClock, capNextCut, cutSource]
    · simp [capClockAt, capEndClock, capNextCut, cutSource]
    · rw [capClockAt_one]
      change Circle.exp (2 * Real.pi / period m * (period m + cutClock m 0)) =
        Circle.exp (2 * Real.pi / period m * cutClock m 0)
      simpa only [add_comm] using
        (AddCircle.scaled_exp_map_periodic (T := period m) (cutClock m 0))

@[simp] theorem capSourcePath_apply (m : ℕ) (j : Fin 4) (t : unitInterval) :
    capSourcePath m j t = Circle.exp (2 * Real.pi / period m * capClockAt m j t) := rfl

/-- The actual raw parallel cap, at exactly the original Trace endpoints. -/
def rawCapSpatialPath (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) (j : Fin 4) :
    Path (diagramParallelMap m δ hδ hmax (cutSource m j))
      (diagramParallelMap m δ hδ hmax (cutSource m (capNextCut j))) :=
  (capSourcePath m j).map (diagramParallelMap m δ hδ hmax).continuous

@[simp] theorem rawCapSpatialPath_apply (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) (j : Fin 4) (t : unitInterval) :
    rawCapSpatialPath m δ hδ hmax j t =
      diagramParallelMap m δ hδ hmax (capSourcePath m j t) := rfl

open KnotHolonomy.Topology.FourPuncturedPlane

/-- Actual positive common cut-circle bound, before the further factor-tube restriction. -/
def minimumCutWindingRadius (m : ℕ) : ℝ :=
  min (windingRadius m 0) (min (windingRadius m 1) (min (windingRadius m 2) (windingRadius m 3)))

theorem minimumCutWindingRadius_pos (m : ℕ) : 0 < minimumCutWindingRadius m := by
  exact lt_min (windingRadius_pos m 0)
    (lt_min (windingRadius_pos m 1) (lt_min (windingRadius_pos m 2) (windingRadius_pos m 3)))

theorem minimumCutWindingRadius_le (m : ℕ) (j : Fin 4) :
    minimumCutWindingRadius m ≤ windingRadius m j := by
  unfold minimumCutWindingRadius
  fin_cases j
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

/-- The original Trace bound with all FOUR winding-disk guards discharged. -/
def cutAccessRadiusBound (m : ℕ) : ℝ :=
  min (parallelRadiusBound m) (minimumCutWindingRadius m / (2 * sourceClockScale m))

theorem cutAccessRadiusBound_pos (m : ℕ) : 0 < cutAccessRadiusBound m :=
  lt_min (parallelRadiusBound_pos m)
    (div_pos (minimumCutWindingRadius_pos m) (mul_pos (by norm_num) (sourceClockScale_pos m)))

theorem cutAccessRadiusBound_le_trace (m : ℕ) :
    cutAccessRadiusBound m ≤ parallelRadiusBound m := min_le_left _ _

theorem cutAccessRadiusBound_cut_radius (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ cutAccessRadiusBound m) (j : Fin 4) :
    0 < diagramCutRadius m δ ∧ diagramCutRadius m δ < windingRadius m j := by
  constructor
  · exact diagramCutRadius_pos m δ hδ
  · have hω := sourceClockScale_pos m
    have hδr : δ ≤ minimumCutWindingRadius m / (2 * sourceClockScale m) :=
      hmax.trans (min_le_right _ _)
    have hh := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hω)).mp hδr
    have hpos := minimumCutWindingRadius_pos m
    have hle := minimumCutWindingRadius_le m j
    dsimp [diagramCutRadius]
    nlinarith

theorem cutAccessRadiusBound_cut_le_quarter (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ cutAccessRadiusBound m) (j : Fin 4) :
    diagramCutRadius m δ ≤ meridianRadius :=
  (cutAccessRadiusBound_cut_radius m δ hδ hmax j).2.le.trans (windingRadius_le_quarter m j)

/-- Actual radius tail from EACH original fixed winding circle to the literal parallel cut. -/
def cutSmallRadialRadius (m : ℕ) (δ : ℝ) (j : Fin 4) (t : unitInterval) : ℝ :=
  (1 - (t : ℝ)) * windingRadius m j + (t : ℝ) * diagramCutRadius m δ

theorem cutSmallRadialRadius_pos (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (j : Fin 4) (t : unitInterval) : 0 < cutSmallRadialRadius m δ j t := by
  have hw := windingRadius_pos m j
  have hr := diagramCutRadius_pos m δ hδ
  by_cases h : (t : ℝ) = 0
  · simpa [cutSmallRadialRadius, h] using hw
  · have ht : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm h)
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.2.2) hw.le) (mul_pos ht hr)

theorem cutSmallRadialRadius_le_winding (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ cutAccessRadiusBound m) (j : Fin 4) (t : unitInterval) :
    cutSmallRadialRadius m δ j t ≤ windingRadius m j := by
  have hr := (cutAccessRadiusBound_cut_radius m δ hδ hmax j).2.le
  have ht0 := t.2.1
  dsimp [cutSmallRadialRadius]
  nlinarith

def cutSmallRadialPath (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ cutAccessRadiusBound m) (j : Fin 4) :
    Path (circleAtRadius j (windingRadius m j) (windingRadius_pos m j) (windingRadius_le_quarter m j) 1)
      (circleAtRadius j (diagramCutRadius m δ) (diagramCutRadius_pos m δ hδ)
        (cutAccessRadiusBound_cut_le_quarter m δ hδ hmax j) 1) where
  toFun t := circleAtRadius j (cutSmallRadialRadius m δ j t)
    (cutSmallRadialRadius_pos m δ hδ j t)
    ((cutSmallRadialRadius_le_winding m δ hδ hmax j t).trans (windingRadius_le_quarter m j)) 1
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i <;> simp [cutSmallRadialRadius] <;> fun_prop
  source' := by apply Subtype.ext; simp [cutSmallRadialRadius]
  target' := by apply Subtype.ext; simp [cutSmallRadialRadius]

/-- Actual CCW endpoint phase path, constant at even cuts and the upper half-circle at odd cuts. -/
def cutPhasePath (j : Fin 4) : Path (1 : Circle) (cutEndpointPhase j) :=
  Circle.path 1 (cutEndpointPhase j)

def cutPlanarPhasePath (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ cutAccessRadiusBound m) (j : Fin 4) :
    Path (circleAtRadius j (diagramCutRadius m δ) (diagramCutRadius_pos m δ hδ)
      (cutAccessRadiusBound_cut_le_quarter m δ hδ hmax j) 1)
      (circleAtRadius j (diagramCutRadius m δ) (diagramCutRadius_pos m δ hδ)
        (cutAccessRadiusBound_cut_le_quarter m δ hδ hmax j) (cutEndpointPhase j)) :=
  (cutPhasePath j).map (circleAtRadius_continuous j (diagramCutRadius m δ)
    (diagramCutRadius_pos m δ hδ) (cutAccessRadiusBound_cut_le_quarter m δ hδ hmax j))

/-- The exact original index-dependent access, with the literal TWO-step radial tail and phase. -/
def cutPlaneAccess (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ cutAccessRadiusBound m) (j : Fin 4) :
    Path DoubleTwistOverlapRetraction.planeBasePoint
      (circleAtRadius j (diagramCutRadius m δ) (diagramCutRadius_pos m δ hδ)
        (cutAccessRadiusBound_cut_le_quarter m δ hδ hmax j) (cutEndpointPhase j)) :=
  (((baseWhisker j).trans (radialAccess j (windingRadius m j) (windingRadius_pos m j)
    (windingRadius_le_quarter m j))).trans (cutSmallRadialPath m δ hδ hmax j)).trans
      (cutPlanarPhasePath m δ hδ hmax j)

/-- Every accessed cut endpoint is the actual raw parallel endpoint, with its signed phase. -/
theorem diagramParallelMap_cut (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ cutAccessRadiusBound m) (j : Fin 4) :
    planeSpatialMap m (circleAtRadius j (diagramCutRadius m δ) (diagramCutRadius_pos m δ hδ)
      (cutAccessRadiusBound_cut_le_quarter m δ hδ hmax j) (cutEndpointPhase j)) =
        diagramParallelMap m δ hδ (hmax.trans (cutAccessRadiusBound_le_trace m)) (cutSource m j) := by
  apply Subtype.ext
  rw [show (diagramParallelMap m δ hδ (hmax.trans (cutAccessRadiusBound_le_trace m))
    (cutSource m j) : Space) = rawParallel m δ (cutSource m j) from rfl, rawParallel_cut]
  change ![cutAxis m, _, _] = _
  simp [circleAtRadius, cutEndpointPhase_re, cutEndpointPhase_im]

/-- Literal original j0 Trace access is preserved exactly; other cuts keep their own frozen prefixes. -/
def capSpatialAccess (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ cutAccessRadiusBound m) (j : Fin 4) :
    Path (coverBasePoint m)
      (diagramParallelMap m δ hδ (hmax.trans (cutAccessRadiusBound_le_trace m)) (cutSource m j)) := by
  by_cases hj : j = 0
  · subst j
    exact diagramSpatialAccess m δ hδ (hmax.trans (cutAccessRadiusBound_le_trace m))
  · exact ((cutPlaneAccess m δ hδ hmax j).map (planeSpatialMap m).continuous).cast
      (planeSpatialMap_base m).symm (diagramParallelMap_cut m δ hδ hmax j).symm

@[simp] theorem capSpatialAccess_zero (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ cutAccessRadiusBound m) :
    capSpatialAccess m δ hδ hmax 0 =
      diagramSpatialAccess m δ hδ (hmax.trans (cutAccessRadiusBound_le_trace m)) := by
  simp [capSpatialAccess]

open KnotBoundaryTorus KnotExteriorRetraction

/-- Literal local product model; its eventual actual radii are produced from geometry. -/
private abbrev ClockNormalProduct (a b σ : ℝ) :=
  Icc a b × {n : E2 // n ≠ 0 ∧ ‖n‖ ≤ σ}

private def clockNormalAngle (a b σ : ℝ) : C(ClockNormalProduct a b σ, Circle) where
  toFun p := polarAngle ⟨p.2.1, p.2.2.1⟩
  continuous_toFun := polarAngle_contMDiff.continuous.comp
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _)

private def clockNormalSection (a b σ k : ℝ) (hk : k ∈ Icc a b) (hσ : 0 < σ) :
    C(Circle, ClockNormalProduct a b σ) where
  toFun z := (⟨k, hk⟩, ⟨(σ / 2) • circleCoordinates z, by
    constructor
    · intro hz
      have hn : ‖(σ / 2) • circleCoordinates z‖ = σ / 2 := by
        rw [norm_smul, circleCoordinates_norm, Real.norm_eq_abs, abs_of_pos (half_pos hσ), mul_one]
      rw [hz, norm_zero] at hn
      exact (half_pos hσ).ne' hn.symm
    · rw [norm_smul, circleCoordinates_norm, Real.norm_eq_abs, abs_of_pos (half_pos hσ), mul_one]
      linarith⟩)
  continuous_toFun := by
    have hv : Continuous (fun z : Circle => (σ / 2 : ℝ) • circleCoordinates z) :=
      (continuous_const : Continuous (fun _ : Circle => (σ / 2 : ℝ))).smul
        circleCoordinates_contMDiff.continuous
    exact continuous_const.prodMk (hv.subtype_mk _)

set_option backward.isDefEq.respectTransparency false in
private theorem clockNormalAngle_section (a b σ k : ℝ)
    (hk : k ∈ Icc a b) (hσ : 0 < σ) (z : Circle) :
    clockNormalAngle a b σ (clockNormalSection a b σ k hk hσ z) = z := by
  apply circleCoordinates_injective
  change circleCoordinates (polarAngle ⟨(σ / 2) • circleCoordinates z, _⟩) = circleCoordinates z
  rw [circleCoordinates_polarAngle]
  simp [norm_smul, Real.norm_eq_abs, abs_of_pos hσ, smul_smul, hσ.ne']

private def clockNormalRetract (a b σ k : ℝ) (hk : k ∈ Icc a b) (hσ : 0 < σ) :
    C(ClockNormalProduct a b σ, ClockNormalProduct a b σ) :=
  (clockNormalSection a b σ k hk hσ).comp (clockNormalAngle a b σ)

private theorem clock_interpolate_mem {a b k x : ℝ}
    (hk : k ∈ Icc a b) (hx : x ∈ Icc a b) (t : unitInterval) :
    (1 - (t : ℝ)) * x + (t : ℝ) * k ∈ Icc a b := by
  have ht0 := t.2.1
  have ht1 := t.2.2
  have hxl := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hx.1)
  have hkl := mul_nonneg ht0 (sub_nonneg.mpr hk.1)
  have hxu := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hx.2)
  have hku := mul_nonneg ht0 (sub_nonneg.mpr hk.2)
  constructor <;> nlinarith

private theorem local_radial_norm_le {σ : ℝ} (hσ : 0 < σ)
    (t : unitInterval) {n : E2} (hn : n ≠ 0) (hbound : ‖n‖ ≤ σ) :
    ‖radialVector (σ / 2) t n‖ ≤ σ := by
  rw [radialVector_norm (half_pos hσ) t hn]
  have ht0 := t.2.1
  have ht1 := t.2.2
  have hp := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hbound)
  dsimp [radialLength]
  nlinarith

/-- Actual zero-avoiding product deformation, with no claimed factor membership input. -/
private def clockNormalCoordinates (a b σ k : ℝ) (hk : k ∈ Icc a b) (hσ : 0 < σ)
    (q : unitInterval × ClockNormalProduct a b σ) : ClockNormalProduct a b σ :=
  (⟨(1 - (q.1 : ℝ)) * (q.2.1 : ℝ) + (q.1 : ℝ) * k,
      clock_interpolate_mem hk q.2.1.2 q.1⟩,
    ⟨radialVector (σ / 2) q.1 q.2.2.1,
      radialVector_nonzero (half_pos hσ) q.1 q.2.2.2.1,
      local_radial_norm_le hσ q.1 q.2.2.2.1 q.2.2.2.2⟩)

private theorem clockNormalCoordinates_continuous (a b σ k : ℝ)
    (hk : k ∈ Icc a b) (hσ : 0 < σ) :
    Continuous (clockNormalCoordinates a b σ k hk hσ) := by
  have ht : Continuous (fun q : unitInterval × ClockNormalProduct a b σ => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hx : Continuous (fun q : unitInterval × ClockNormalProduct a b σ => (q.2.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hn : Continuous (fun q : unitInterval × ClockNormalProduct a b σ => (q.2.2 : E2)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hlen : Continuous (fun q : unitInterval × ClockNormalProduct a b σ =>
      radialLength (σ / 2) q.1 q.2.2.1) :=
    ((continuous_const.sub ht).mul hn.norm).add (ht.mul continuous_const)
  have hrad : Continuous (fun q : unitInterval × ClockNormalProduct a b σ =>
      radialVector (σ / 2) q.1 q.2.2.1) :=
    (hlen.div hn.norm (fun q => (norm_pos_iff.mpr q.2.2.2.1).ne')).smul hn
  exact ((((continuous_const.sub ht).mul hx).add (ht.mul continuous_const)).subtype_mk _).prodMk
    (hrad.subtype_mk _)

private def clockNormalDeformation (a b σ k : ℝ) (hk : k ∈ Icc a b) (hσ : 0 < σ) :
    (ContinuousMap.id (ClockNormalProduct a b σ)).Homotopy (clockNormalRetract a b σ k hk hσ) where
  toFun := clockNormalCoordinates a b σ k hk hσ
  continuous_toFun := clockNormalCoordinates_continuous a b σ k hk hσ
  map_zero_left p := by
    apply Prod.ext
    · apply Subtype.ext
      simp [clockNormalCoordinates]
    · apply Subtype.ext
      exact radialVector_zero p.2.2.1
  map_one_left p := by
    apply Prod.ext
    · apply Subtype.ext
      simp [clockNormalCoordinates, clockNormalRetract, clockNormalSection]
    · apply Subtype.ext
      change radialVector (σ / 2) 1 p.2.1 =
        (σ / 2) • circleCoordinates (polarAngle ⟨p.2.1, p.2.2.1⟩)
      rw [circleCoordinates_polarAngle]
      simp [radialVector, radialLength, div_eq_mul_inv, smul_smul]

private theorem clockNormalDeformation_section (a b σ k : ℝ)
    (hk : k ∈ Icc a b) (hσ : 0 < σ) (t : unitInterval) (z : Circle) :
    clockNormalDeformation a b σ k hk hσ (t, clockNormalSection a b σ k hk hσ z) =
      clockNormalSection a b σ k hk hσ z := by
  apply Prod.ext
  · apply Subtype.ext
    change (1 - (t : ℝ)) * k + (t : ℝ) * k = k
    ring
  · apply Subtype.ext
    apply radialVector_boundary (half_pos hσ)
    change ‖(σ / 2) • circleCoordinates z‖ = σ / 2
    rw [norm_smul, circleCoordinates_norm, Real.norm_eq_abs, abs_of_pos (half_pos hσ), mul_one]

/-- Genuine proper-source arc homeomorphism; its inverse is the continuous clock lift. -/
def capSourceClockHomeomorph (m : ℕ) (j : Fin 4) :
    CapClockInterval m j ≃ₜ range (capSourceClockMap m j) :=
  (capSourceClockMap_isClosedEmbedding m j).isEmbedding.toHomeomorph

@[simp] theorem capSourceClockHomeomorph_symm_apply (m : ℕ) (j : Fin 4)
    (t : CapClockInterval m j) :
    (capSourceClockHomeomorph m j).symm ⟨capSourceClockMap m j t, ⟨t, rfl⟩⟩ = t :=
  (capSourceClockMap_isClosedEmbedding m j).isEmbedding.toHomeomorph_symm_apply t

open CategoryTheory

private theorem word_mapOfEq_rfl_apply {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) (g : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq f rfl g = FundamentalGroup.map f x g := by
  change (𝟙 (FundamentalGroupoid.mk (f x))) ≫ FundamentalGroup.map f x g ≫
    (𝟙 (FundamentalGroupoid.mk (f x))) = FundamentalGroup.map f x g
  simp

private theorem word_map_id_apply {X : Type} [TopologicalSpace X]
    (x : X) (g : FundamentalGroup X x) :
    FundamentalGroup.map (ContinuousMap.id X) x g = g := by
  change Path.Homotopic.Quotient.map g (ContinuousMap.id X) = g
  induction g using Path.Homotopic.Quotient.ind with
  | mk p => rfl

set_option backward.isDefEq.respectTransparency false in
private theorem word_mapOfEq_id_apply {X : Type} [TopologicalSpace X]
    (x : X) (g : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq (ContinuousMap.id X) (show (ContinuousMap.id X) x = x from rfl) g = g := by
  change (𝟙 (FundamentalGroupoid.mk x)) ≫ FundamentalGroup.map (ContinuousMap.id X) x g ≫
    (𝟙 (FundamentalGroupoid.mk x)) = g
  simp only [Category.id_comp, word_map_id_apply]
  exact Category.comp_id g
private theorem word_map_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (x : X) (a : FundamentalGroup X x) :
    FundamentalGroup.map (g.comp f) x a = FundamentalGroup.map g (f x) (FundamentalGroup.map f x a) := by
  change Path.Homotopic.Quotient.map a (g.comp f) = (Path.Homotopic.Quotient.map a f).map g
  exact Path.Homotopic.Quotient.map_comp

private theorem word_mapOfEq_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) {x : X} {y : Y} {z : Z}
    (hf : f x = y) (hg : g y = z) (a : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq (g.comp f) ((congrArg g hf).trans hg) a =
      FundamentalGroup.mapOfEq g hg (FundamentalGroup.mapOfEq f hf a) := by
  subst y
  subst z
  rw [word_mapOfEq_rfl_apply, word_mapOfEq_rfl_apply, word_mapOfEq_rfl_apply]
  exact word_map_comp f g x a

private theorem word_mapOfEq_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (hfg : f = g) {x : X} {y : Y}
    (hf : f x = y) (hg : g x = y) (a : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq f hf a = FundamentalGroup.mapOfEq g hg a := by
  cases hfg
  rfl

private theorem word_pathTransport_refl {X : Type} [TopologicalSpace X]
    (x : X) (g : FundamentalGroup X x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl x) g = g := by
  change (𝟙 (FundamentalGroupoid.mk x)) ≫ g ≫ (𝟙 (FundamentalGroupoid.mk x)) = g
  simp

private def clockNormalBase (a b σ k : ℝ) (hk : k ∈ Icc a b) (hσ : 0 < σ) :
    ClockNormalProduct a b σ := clockNormalSection a b σ k hk hσ 1

private def clockNormalPi1Forward (a b σ k : ℝ) (hk : k ∈ Icc a b) (hσ : 0 < σ) :
    FundamentalGroup (ClockNormalProduct a b σ) (clockNormalBase a b σ k hk hσ) →*
      FundamentalGroup Circle 1 :=
  FundamentalGroup.mapOfEq (clockNormalAngle a b σ) (clockNormalAngle_section a b σ k hk hσ 1)

private def clockNormalPi1Backward (a b σ k : ℝ) (hk : k ∈ Icc a b) (hσ : 0 < σ) :
    FundamentalGroup Circle 1 →*
      FundamentalGroup (ClockNormalProduct a b σ) (clockNormalBase a b σ k hk hσ) :=
  FundamentalGroup.map (clockNormalSection a b σ k hk hσ) 1

set_option backward.isDefEq.respectTransparency false in
private theorem clockNormalPi1_right_inverse (a b σ k : ℝ)
    (hk : k ∈ Icc a b) (hσ : 0 < σ) (g : FundamentalGroup Circle 1) :
    clockNormalPi1Forward a b σ k hk hσ (clockNormalPi1Backward a b σ k hk hσ g) = g := by
  have hfun : (clockNormalAngle a b σ).comp (clockNormalSection a b σ k hk hσ) =
      ContinuousMap.id Circle := by
    apply ContinuousMap.ext
    intro z
    exact clockNormalAngle_section a b σ k hk hσ z
  have hm := word_mapOfEq_comp (clockNormalSection a b σ k hk hσ) (clockNormalAngle a b σ)
    rfl (clockNormalAngle_section a b σ k hk hσ 1) g
  have hi := word_mapOfEq_congr hfun
    ((congrArg (clockNormalAngle a b σ) rfl).trans (clockNormalAngle_section a b σ k hk hσ 1))
    rfl g
  rw [hi, word_mapOfEq_id_apply, word_mapOfEq_rfl_apply] at hm
  exact hm.symm

set_option backward.isDefEq.respectTransparency false in
private theorem clockNormalPi1_left_inverse (a b σ k : ℝ)
    (hk : k ∈ Icc a b) (hσ : 0 < σ)
    (g : FundamentalGroup (ClockNormalProduct a b σ) (clockNormalBase a b σ k hk hσ)) :
    clockNormalPi1Backward a b σ k hk hσ (clockNormalPi1Forward a b σ k hk hσ g) = g := by
  have hr : clockNormalRetract a b σ k hk hσ (clockNormalBase a b σ k hk hσ) =
      clockNormalBase a b σ k hk hσ :=
    congrArg (clockNormalSection a b σ k hk hσ) (clockNormalAngle_section a b σ k hk hσ 1)
  have hzero : (ContinuousMap.id (ClockNormalProduct a b σ)) (clockNormalBase a b σ k hk hσ) =
      clockNormalBase a b σ k hk hσ := rfl
  have hh := basedHomotopyTransportOfEq (clockNormalDeformation a b σ k hk hσ)
    (clockNormalBase a b σ k hk hσ) hzero hr g
  have hp : ((clockNormalDeformation a b σ k hk hσ).evalAt (clockNormalBase a b σ k hk hσ)).cast
      hzero.symm hr.symm = Path.refl (clockNormalBase a b σ k hk hσ) := by
    apply Path.ext
    funext t
    exact clockNormalDeformation_section a b σ k hk hσ t 1
  rw [hp, word_mapOfEq_id_apply, word_pathTransport_refl] at hh
  have hm := word_mapOfEq_comp (clockNormalAngle a b σ) (clockNormalSection a b σ k hk hσ)
    (clockNormalAngle_section a b σ k hk hσ 1) rfl g
  rw [word_mapOfEq_rfl_apply] at hm
  exact hm.symm.trans hh.symm

/-- Actual inverse laws come from the explicit product deformation, not a pi1 hypothesis. -/
private def clockNormalPi1EquivCircle (a b σ k : ℝ) (hk : k ∈ Icc a b) (hσ : 0 < σ) :
    FundamentalGroup (ClockNormalProduct a b σ) (clockNormalBase a b σ k hk hσ) ≃*
      FundamentalGroup Circle 1 where
  toFun := clockNormalPi1Forward a b σ k hk hσ
  invFun := clockNormalPi1Backward a b σ k hk hσ
  left_inv := clockNormalPi1_left_inverse a b σ k hk hσ
  right_inv := clockNormalPi1_right_inverse a b σ k hk hσ
  map_mul' := (clockNormalPi1Forward a b σ k hk hσ).map_mul

private theorem clockNormalPi1_commute (a b σ k : ℝ) (hk : k ∈ Icc a b) (hσ : 0 < σ)
    (p q : FundamentalGroup (ClockNormalProduct a b σ) (clockNormalBase a b σ k hk hσ)) :
    Commute p q := by
  let E := (clockNormalPi1EquivCircle a b σ k hk hσ).trans circlePi1EquivInt
  change p * q = q * p
  apply E.injective
  rw [map_mul, map_mul]
  exact mul_comm _ _

private theorem word_pathTransport_symm {X : Type} [TopologicalSpace X] {x y : X}
    (p : Path x y) (g : FundamentalGroup X y) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath p.symm g =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm g := by
  let ep : FundamentalGroupoid.mk x ≅ FundamentalGroupoid.mk y :=
    (Groupoid.isoEquivHom _ _).symm ⟦p⟧
  have he : (Groupoid.isoEquivHom (FundamentalGroupoid.mk y) (FundamentalGroupoid.mk x)).symm
      ⟦p.symm⟧ = ep.symm := by
    apply Iso.ext
    rfl
  change ((Groupoid.isoEquivHom (FundamentalGroupoid.mk y) (FundamentalGroupoid.mk x)).symm
    ⟦p.symm⟧).conj g = ep.conj.symm g
  rw [he]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem word_pathTransport_loop_commute {X : Type} [TopologicalSpace X] {x : X}
    (p : Path x x) (g : FundamentalGroup X x)
    (h : Commute (FundamentalGroup.fromPath ⟦p⟧) g) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath p g = g := by
  let d : FundamentalGroup X x := FundamentalGroup.fromPath ⟦p⟧
  change (d * g) * d⁻¹ = g
  rw [h.eq, mul_assoc, mul_inv_cancel, mul_one]

/-- Transport independence is proved IN the literal local product via its actual Circle equivalence. -/
private theorem clockNormal_two_trace_transport (a b σ k : ℝ)
    (hk : k ∈ Icc a b) (hσ : 0 < σ) {x : ClockNormalProduct a b σ}
    (p q : Path x (clockNormalBase a b σ k hk hσ))
    (g : FundamentalGroup (ClockNormalProduct a b σ) (clockNormalBase a b σ k hk hσ)) :
    (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm g =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm g := by
  have hd := word_pathTransport_loop_commute (p.symm.trans q) g
    (clockNormalPi1_commute a b σ k hk hσ (FundamentalGroup.fromPath ⟦p.symm.trans q⟧) g)
  rw [basedTransport_trans, word_pathTransport_symm] at hd
  have hh := congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm hd
  simpa only [MulEquiv.symm_apply_apply] using hh

private def clockNormalPositiveLoop (a b σ k : ℝ) (hk : k ∈ Icc a b) (hσ : 0 < σ) :
    Path (clockNormalBase a b σ k hk hσ) (clockNormalBase a b σ k hk hσ) :=
  positiveLoop.map (clockNormalSection a b σ k hk hσ).continuous

private def clockNormalPositiveClass (a b σ k : ℝ) (hk : k ∈ Icc a b) (hσ : 0 < σ) :
    FundamentalGroup (ClockNormalProduct a b σ) (clockNormalBase a b σ k hk hσ) :=
  FundamentalGroup.fromPath ⟦clockNormalPositiveLoop a b σ k hk hσ⟧

private theorem clockNormalPositiveClass_eq_backward (a b σ k : ℝ)
    (hk : k ∈ Icc a b) (hσ : 0 < σ) :
    clockNormalPositiveClass a b σ k hk hσ =
      clockNormalPi1Backward a b σ k hk hσ positiveClass := rfl

private theorem clockNormalPositiveClass_normalization (a b σ k : ℝ)
    (hk : k ∈ Icc a b) (hσ : 0 < σ) :
    clockNormalPi1EquivCircle a b σ k hk hσ (clockNormalPositiveClass a b σ k hk hσ) =
      positiveClass := by
  rw [clockNormalPositiveClass_eq_backward]
  exact clockNormalPi1_right_inverse a b σ k hk hσ positiveClass

set_option backward.isDefEq.respectTransparency false in
private theorem word_pathTransport_symm_loop {X : Type} [TopologicalSpace X] {x y : X}
    (p : Path x y) (l : Path y y) :
    (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm (FundamentalGroup.fromPath ⟦l⟧) =
      FundamentalGroup.fromPath ⟦p.trans (l.trans p.symm)⟧ := by
  rfl
/-- Endpoint-fixed two-trace PATH homotopy, not a based-generator identification assumption. -/
private theorem clockNormal_two_trace_normal_loop_homotopic (a b σ k : ℝ)
    (hk : k ∈ Icc a b) (hσ : 0 < σ) {x : ClockNormalProduct a b σ}
    (p q : Path x (clockNormalBase a b σ k hk hσ)) :
    (p.trans ((clockNormalPositiveLoop a b σ k hk hσ).trans p.symm)).Homotopic
      (q.trans ((clockNormalPositiveLoop a b σ k hk hσ).trans q.symm)) := by
  apply (FundamentalGroupoid.fromPath_eq_iff_homotopic _ _).mp
  have h := clockNormal_two_trace_transport a b σ k hk hσ p q
    (clockNormalPositiveClass a b σ k hk hσ)
  rw [clockNormalPositiveClass, word_pathTransport_symm_loop, word_pathTransport_symm_loop] at h
  exact h

private theorem clockNormal_two_trace_normal_power_transport (a b σ k : ℝ)
    (hk : k ∈ Icc a b) (hσ : 0 < σ) {x : ClockNormalProduct a b σ}
    (p q : Path x (clockNormalBase a b σ k hk hσ)) (e : ℤ) :
    (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm
        (clockNormalPositiveClass a b σ k hk hσ ^ e) =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm
        (clockNormalPositiveClass a b σ k hk hσ ^ e) :=
  clockNormal_two_trace_transport a b σ k hk hσ p q _

/-- The actual unwrapped spatial clock, including the final periodic seam. -/
def capCenter (m : ℕ) (t : ℝ) : Space :=
  circleCurve m (Circle.exp (2 * Real.pi / period m * t))

theorem capCenter_continuous (m : ℕ) : Continuous (capCenter m) :=
  (circleCurve_smooth m).continuous.comp
    (Circle.exp.continuous.comp (continuous_const.mul continuous_id))

theorem capCenter_periodic (m : ℕ) : Function.Periodic (capCenter m) (period m) := by
  intro t
  exact congrArg (circleCurve m) (AddCircle.scaled_exp_map_periodic (T := period m) t)

theorem capCenter_eq_raw (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    capCenter m t = rawCurve m t := circleCurve_scaled_exp m t ht

@[simp] theorem capCenter_cut (m : ℕ) (j : Fin 4) :
    capCenter m (cutClock m j) = cutPoint m j :=
  (capCenter_eq_raw m _ (cutClock_mem_Ico m j)).trans (rawCurve_cutClock m j)

private theorem cutDirection_sq (j : Fin 4) : cutDirection j * cutDirection j = 1 := by
  fin_cases j <;> norm_num [cutDirection]

private theorem cutDirection_ne_zero (j : Fin 4) : cutDirection j ≠ 0 := by
  fin_cases j <;> norm_num [cutDirection]

private theorem capCenter_cut_collar (m : ℕ) (j : Fin 4) (t : ℝ)
    (ht : t ∈ Icc (cutClock m j - 1 / 2) (cutClock m j + 1 / 2)) :
    capCenter m t 0 = cutAxis m + cutDirection j * (t - cutClock m j) := by
  have hw := width_ge_two m
  have hrun : t ∈ runInterval m (cutRun j) := by
    fin_cases j <;>
      norm_num [cutClock, cutRun, runInterval, runStart, runEnd, cornerStart, cornerEnd,
        cornerTime, radius] at ht ⊢ <;> constructor <;> linarith [ht.1, ht.2]
  have hico : t ∈ Ico 0 (period m) := by
    fin_cases j <;> norm_num [cutClock, period] at ht ⊢ <;>
      constructor <;> linarith [ht.1, ht.2]
  rw [capCenter_eq_raw m t hico, rawCurve_eq_runPoint m (cutRun j) t hrun,
    runPoint_eq_affine_cut_collar m j ht]
  fin_cases j <;> simp [runAffine, cutRun, cutAxis, cutDirection, cutClock] <;> ring

private theorem capEndDirection (j : Fin 4) :
    cutDirection (capNextCut j) = -cutDirection j := by
  fin_cases j <;> norm_num [capNextCut, cutDirection]

private theorem capCenter_end_collar (m : ℕ) (j : Fin 4) (t : ℝ)
    (ht : t ∈ Icc (capEndClock m j - 1 / 2) (capEndClock m j + 1 / 2)) :
    capCenter m t 0 = cutAxis m + cutDirection (capNextCut j) * (t - capEndClock m j) := by
  fin_cases j
  · simpa [capEndClock, capNextCut] using
      capCenter_cut_collar m 1 t ht
  · simpa [capEndClock, capNextCut] using capCenter_cut_collar m 2 t ht
  · simpa [capEndClock, capNextCut] using capCenter_cut_collar m 3 t ht
  · have hp : capCenter m t = capCenter m (t - period m) := by
      simpa only [sub_add_cancel] using capCenter_periodic m (t - period m)
    have hs : t - period m ∈ Icc (cutClock m 0 - 1 / 2) (cutClock m 0 + 1 / 2) := by
      norm_num [capEndClock] at ht
      constructor <;> linarith [ht.1, ht.2]
    rw [hp, capCenter_cut_collar m 0 (t - period m) hs]
    simp [capNextCut, capEndClock, cutDirection]
    ring

@[simp] theorem capCenter_end (m : ℕ) (j : Fin 4) :
    capCenter m (capEndClock m j) 0 = cutAxis m := by
  have h := capCenter_end_collar m j (capEndClock m j)
    (by constructor <;> linarith)
  simpa using h

private theorem capCenter_cut_clock_mod_period (m : ℕ) (t : ℝ)
    (hx : capCenter m t 0 = cutAxis m) :
    ∃ (k : Fin 4) (n : ℤ), t = cutClock m k + (n : ℝ) * period m := by
  have hmem : capCenter m t ∈ range (circleCurve m) ∩ cutPlane m :=
    ⟨⟨Circle.exp (2 * Real.pi / period m * t), rfl⟩, hx⟩
  rw [circle_image_cut m] at hmem
  obtain ⟨k, hk⟩ := hmem
  have hsource : Circle.exp (2 * Real.pi / period m * t) =
      Circle.exp (2 * Real.pi / period m * cutClock m k) := by
    apply (circleCurve_isSmoothEmbedding m).2.injective
    exact hk.symm.trans (capCenter_cut m k).symm
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp hsource
  refine ⟨k, n, ?_⟩
  calc
    t = period m / (2 * Real.pi) * (2 * Real.pi / period m * t) := by
      field_simp [(period_pos m).ne', Real.pi_ne_zero]
    _ = period m / (2 * Real.pi) *
        (2 * Real.pi / period m * cutClock m k + (n : ℝ) * (2 * Real.pi)) := by rw [hn]
    _ = cutClock m k + (n : ℝ) * period m := by
      field_simp [(period_pos m).ne', Real.pi_ne_zero]

/-- No extra cut-plane intersection lies on any actual open chronological cap. -/
theorem capCenter_not_on_cut (m : ℕ) (j : Fin 4) (t : ℝ)
    (ht : t ∈ Ioo (capStartClock m j) (capEndClock m j)) :
    capCenter m t 0 ≠ cutAxis m := by
  intro hx
  obtain ⟨k, n, hn⟩ := capCenter_cut_clock_mod_period m t hx
  have hw := width_ge_two m
  have ht0 : 0 < t := lt_of_le_of_lt (cutClock_mem_Ico m j).1 ht.1
  have ht2 : t < 2 * period m := by
    fin_cases j <;> norm_num [capEndClock, period, cutClock] at ht ⊢ <;> linarith [ht.2]
  have hn0 : 0 ≤ n := by
    by_contra h
    have hni : n ≤ -1 := by omega
    have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast hni
    have hm := mul_le_mul_of_nonneg_right hnr (period_pos m).le
    linarith [(cutClock_mem_Ico m k).2]
  have hn1 : n ≤ 1 := by
    by_contra h
    have hni : 2 ≤ n := by omega
    have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hni
    have hm := mul_le_mul_of_nonneg_right hnr (period_pos m).le
    linarith [(cutClock_mem_Ico m k).1]
  have hcases : n = 0 ∨ n = 1 := by omega
  rcases hcases with rfl | rfl
  all_goals fin_cases j <;> fin_cases k <;>
    norm_num [capStartClock, capEndClock, cutClock, period] at ht hn <;>
    linarith [ht.1, ht.2]

private theorem positive_on_open_interval_of_no_zero {f : ℝ → ℝ} {a b s : ℝ}
    (hf : Continuous f) (hs : s ∈ Ioo a b) (hfs : 0 < f s)
    (hn : ∀ t ∈ Ioo a b, f t ≠ 0) : ∀ t ∈ Ioo a b, 0 < f t := by
  intro t ht
  by_contra h
  have hft : f t < 0 := lt_of_le_of_ne (le_of_not_gt h) (hn t ht)
  by_cases hst : s ≤ t
  · obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' hst hf.continuousOn
      (show (0 : ℝ) ∈ Icc (f t) (f s) from ⟨hft.le, hfs.le⟩)
    exact hn z ⟨lt_of_lt_of_le hs.1 hz.1, lt_of_le_of_lt hz.2 ht.2⟩ hfz
  · have hts : t ≤ s := (lt_of_not_ge hst).le
    obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc hts hf.continuousOn
      (show (0 : ℝ) ∈ Icc (f t) (f s) from ⟨hft.le, hfs.le⟩)
    exact hn z ⟨lt_of_lt_of_le ht.1 hz.1, lt_of_le_of_lt hz.2 hs.2⟩ hfz

/-- The actual open cap lies strictly on its prescribed side of the cut. -/
theorem capCenter_signed_positive (m : ℕ) (j : Fin 4) (t : ℝ)
    (ht : t ∈ Ioo (capStartClock m j) (capEndClock m j)) :
    0 < cutDirection j * (capCenter m t 0 - cutAxis m) := by
  let f : ℝ → ℝ := fun u => cutDirection j * (capCenter m u 0 - cutAxis m)
  have hf : Continuous f := continuous_const.mul
    (((continuous_apply 0).comp (capCenter_continuous m)).sub continuous_const)
  have hs : capStartClock m j + 1 / 4 ∈ Ioo (capStartClock m j) (capEndClock m j) := by
    have hw := width_ge_two m
    fin_cases j <;> norm_num [capStartClock, capEndClock, cutClock, period] <;> linarith
  have hfs : 0 < f (capStartClock m j + 1 / 4) := by
    have he := capCenter_cut_collar m j (cutClock m j + 1 / 4)
      (by constructor <;> linarith)
    dsimp [f, capStartClock]
    rw [he]
    have heps := cutDirection_sq j
    nlinarith
  have hn : ∀ u ∈ Ioo (capStartClock m j) (capEndClock m j), f u ≠ 0 := by
    intro u hu h
    have hmul : cutDirection j * (capCenter m u 0 - cutAxis m) = 0 := h
    rcases mul_eq_zero.mp hmul with hε | hx
    · exact cutDirection_ne_zero j hε
    · exact capCenter_not_on_cut m j u hu (sub_eq_zero.mp hx)
  exact positive_on_open_interval_of_no_zero hf hs hfs hn t ht

/-- Closed-cap endpoints are the actual cut points; the same side bound includes them. -/
theorem capCenter_signed_nonneg (m : ℕ) (j : Fin 4) (t : ℝ)
    (ht : t ∈ Icc (capStartClock m j) (capEndClock m j)) :
    0 ≤ cutDirection j * (capCenter m t 0 - cutAxis m) := by
  by_cases hleft : t = capStartClock m j
  · subst t
    simp [capStartClock, capCenter_cut, cutPoint]
  by_cases hright : t = capEndClock m j
  · subst t
    simp
  exact (capCenter_signed_positive m j t
    ⟨lt_of_le_of_ne ht.1 (Ne.symm hleft), lt_of_le_of_ne ht.2 hright⟩).le

/-- A literal quarter-clock padding has a uniform strict ambient factor margin. -/
theorem capCenter_padding_signed_bound (m : ℕ) (j : Fin 4) (t : CapClockInterval m j) :
    -(1 / 4 : ℝ) ≤ cutDirection j * (capCenter m t 0 - cutAxis m) := by
  by_cases hleft : (t : ℝ) < capStartClock m j
  · have ht : (t : ℝ) ∈ Icc (cutClock m j - 1 / 2) (cutClock m j + 1 / 2) := by
      have hp := t.property
      dsimp [CapClockInterval, capClockLeft, capClockRight, capStartClock] at hp hleft
      constructor <;> linarith [hp.1]
    rw [capCenter_cut_collar m j t ht]
    have heps := cutDirection_sq j
    have hp := t.property.1
    dsimp [CapClockInterval, capClockLeft, capStartClock] at hp
    nlinarith
  by_cases hright : capEndClock m j < (t : ℝ)
  · have ht : (t : ℝ) ∈ Icc (capEndClock m j - 1 / 2) (capEndClock m j + 1 / 2) := by
      have hp := t.property
      dsimp [CapClockInterval, capClockLeft, capClockRight] at hp
      constructor <;> linarith [hp.2]
    rw [capCenter_end_collar m j t ht, capEndDirection]
    have heps := cutDirection_sq j
    have hp := t.property.2
    dsimp [CapClockInterval, capClockRight] at hp
    nlinarith
  have hc := capCenter_signed_nonneg m j t
    ⟨le_of_not_gt hleft, le_of_not_gt hright⟩
  linarith

/-- The actual ambient halfspace for a chronological original cap.
It intentionally includes its knot zero section; its punctured tube will lie in the factor. -/
def capAmbientFactor (m : ℕ) (j : Fin 4) : Set Space :=
  {p | -1 < cutDirection j * (p 0 - cutAxis m)}

theorem capAmbientFactor_isOpen (m : ℕ) (j : Fin 4) : IsOpen (capAmbientFactor m j) :=
  isOpen_lt continuous_const (continuous_const.mul ((continuous_apply 0).sub continuous_const))

theorem capCenter_mem_factor (m : ℕ) (j : Fin 4) (t : CapClockInterval m j) :
    capCenter m t ∈ capAmbientFactor m j := by
  have h := capCenter_padding_signed_bound m j t
  change -1 < cutDirection j * (capCenter m t 0 - cutAxis m)
  linarith

/-- Exact right-factor region for the chronological j0/j2 cap. -/
theorem capAmbientFactor_right (m : ℕ) (j : Fin 4) (hj : j = 0 ∨ j = 2) (p : Space) :
    p ∈ capAmbientFactor m j ↔ cutAxis m - 1 < p 0 := by
  rcases hj with rfl | rfl <;> simp [capAmbientFactor, cutDirection] <;> constructor <;> intro h <;> linarith

/-- Exact left-factor region for the chronological j1/j3 cap. -/
theorem capAmbientFactor_left (m : ℕ) (j : Fin 4) (hj : j = 1 ∨ j = 3) (p : Space) :
    p ∈ capAmbientFactor m j ↔ p 0 < cutAxis m + 1 := by
  rcases hj with rfl | rfl <;> simp [capAmbientFactor, cutDirection] <;> constructor <;> intro h <;> linarith

open KnotHolonomy.Unknotting KnotHolonomy.Geometry
open DoubleTwistComplementInfinity DoubleTwistOriginalUntwist DoubleTwistUntwistedFactorGeometry

/-- The actual positive chart image of the original ambient factor halfspace. -/
def capSphereFactor (m : ℕ) (j : Fin 4) : Set SphereChart.S3 :=
  ((Subtype.val : NorthPatch → SphereChart.S3) ∘ positiveChartHomeomorph) '' capAmbientFactor m j

theorem capSphereFactor_isOpen (m : ℕ) (j : Fin 4) : IsOpen (capSphereFactor m j) := by
  rw [capSphereFactor, image_comp]
  exact isOpen_compl_singleton.isOpenEmbedding_subtypeVal.isOpenMap _
    (positiveChartHomeomorph.isOpenMap _ (capAmbientFactor_isOpen m j))

theorem capSphereFactor_not_north (m : ℕ) (j : Fin 4) (y : SphereChart.S3)
    (hy : y ∈ capSphereFactor m j) : y ≠ SphereChart.northPole := by
  obtain ⟨x, hx, hxy⟩ := hy
  rw [← hxy]
  exact (positiveChartHomeomorph x).property

private theorem compact_zero_normal_strip {A V : Type} [PseudoMetricSpace A] [CompactSpace A]
    [NormedAddCommGroup V] (U : Set (A × V)) (hU : IsOpen U)
    (h0 : ∀ a : A, (a, (0 : V)) ∈ U) :
    ∃ ε > 0, ∀ (a : A) (v : V), ‖v‖ ≤ ε → (a, v) ∈ U := by
  have hc : IsCompact ((univ : Set A).prod ({0} : Set V)) :=
    isCompact_univ.prod isCompact_singleton
  have hs : (univ : Set A).prod ({0} : Set V) ⊆ U := by
    rintro ⟨a, v⟩ ⟨_, hv⟩
    have he : v = 0 := mem_singleton_iff.mp hv
    subst v
    exact h0 a
  obtain ⟨r, hr, hsub⟩ := hc.exists_thickening_subset_open hU hs
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro a v hv
  apply hsub
  apply Metric.mem_thickening_iff.mpr
  refine ⟨(a, (0 : V)), ⟨mem_univ a, by simp⟩, ?_⟩
  simpa [Prod.dist_eq, dist_zero_right] using lt_of_le_of_lt hv (half_lt_self hr)

/-- The literal actual tube over the padded proper source arc. -/
def capTubeParameters (m : ℕ) (j : Fin 4) :
    C(CapClockInterval m j × E2, SphereChart.S3) where
  toFun q := tubeMap (positiveRepresentative m) (capSourceClockMap m j q.1, q.2)
  continuous_toFun := (tubeMap_contMDiff (positiveRepresentative m)).continuous.comp
    (((capSourceClockMap m j).continuous.comp continuous_fst).prodMk continuous_snd)

@[simp] theorem capTubeParameters_zero (m : ℕ) (j : Fin 4) (t : CapClockInterval m j) :
    capTubeParameters m j (t, 0) = OrientedSphereChart.embedding (capCenter m t) := by
  change tubeMap (positiveRepresentative m) (capSourceClockMap m j t, 0) = _
  rw [tubeMap_zero]
  rfl

/-- Actual compactness supplies a positive finite-chart/factor tube radius.
No factor-support or inverse-foot claim is an input. -/
theorem exists_capTubeRadius (m : ℕ) (j : Fin 4) :
    ∃ σ > 0, σ < tubeRadius (positiveRepresentative m) ∧
      ∀ (t : CapClockInterval m j) (n : E2), ‖n‖ ≤ σ →
        capTubeParameters m j (t, n) ∈ capSphereFactor m j := by
  let U := (capTubeParameters m j) ⁻¹' capSphereFactor m j
  have hU : IsOpen U := (capSphereFactor_isOpen m j).preimage (capTubeParameters m j).continuous
  have h0 : ∀ t : CapClockInterval m j, (t, (0 : E2)) ∈ U := by
    intro t
    change capTubeParameters m j (t, 0) ∈ capSphereFactor m j
    rw [capTubeParameters_zero]
    exact ⟨capCenter m t, capCenter_mem_factor m j t, rfl⟩
  obtain ⟨ε, hε, hstrip⟩ := compact_zero_normal_strip U hU h0
  refine ⟨min ε (tubeRadius (positiveRepresentative m) / 2),
    lt_min hε (half_pos (tubeRadius_pos _)), ?_, ?_⟩
  · exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self (tubeRadius_pos _))
  · intro t n hn
    exact hstrip t n (hn.trans (min_le_left _ _))

def capTubeRadius (m : ℕ) (j : Fin 4) : ℝ := Classical.choose (exists_capTubeRadius m j)

theorem capTubeRadius_pos (m : ℕ) (j : Fin 4) : 0 < capTubeRadius m j :=
  (Classical.choose_spec (exists_capTubeRadius m j)).1

theorem capTubeRadius_lt_global (m : ℕ) (j : Fin 4) :
    capTubeRadius m j < tubeRadius (positiveRepresentative m) :=
  (Classical.choose_spec (exists_capTubeRadius m j)).2.1

theorem capTubeRadius_support (m : ℕ) (j : Fin 4) (t : CapClockInterval m j) (n : E2)
    (hn : ‖n‖ ≤ capTubeRadius m j) :
    capTubeParameters m j (t, n) ∈ capSphereFactor m j :=
  (Classical.choose_spec (exists_capTubeRadius m j)).2.2 t n hn

/-- All nonzero normals in the actual small factor tube avoid the actual knot. -/
theorem capTubeParameters_not_knot (m : ℕ) (j : Fin 4) (t : CapClockInterval m j) (n : E2)
    (hn0 : n ≠ 0) (hn : ‖n‖ ≤ capTubeRadius m j) :
    capTubeParameters m j (t, n) ∉ range (positiveRepresentative m) := by
  let K := positiveRepresentative m
  have hnR : ‖n‖ ≤ tubeRadius K := hn.trans (capTubeRadius_lt_global m j).le
  let p : KnotExterior.ClosedTubeSource K := ⟨(capSourceClockMap m j t, n), hnR⟩
  intro hk
  have hzero := (KnotExterior.closedTubeMap_mem_knotImage_iff K p).mp hk
  exact hn0 hzero

/-- The actual raw parallel family restricted to the padded source arc. -/
def capRawParameters (m : ℕ) (j : Fin 4) : C(CapClockInterval m j × ℝ, Space) where
  toFun q := rawParallel m q.2 (capSourceClockMap m j q.1)
  continuous_toFun := by
    have hs : Continuous (fun q : CapClockInterval m j × ℝ => capSourceClockMap m j q.1) :=
      (capSourceClockMap m j).continuous.comp continuous_fst
    change Continuous (fun q : CapClockInterval m j × ℝ =>
      circleCurve m (capSourceClockMap m j q.1) + q.2 • diagramDirection m (capSourceClockMap m j q.1))
    exact ((circleCurve_smooth m).continuous.comp hs).add
      (continuous_snd.smul ((diagramDirection_contMDiff m).continuous.comp hs))

@[simp] theorem capRawParameters_zero (m : ℕ) (j : Fin 4) (t : CapClockInterval m j) :
    capRawParameters m j (t, 0) = capCenter m t := by simp [capRawParameters, capCenter, capSourceClockMap]

/-- Every sufficiently small positive OR negative offset stays in the actual original factor. -/
theorem exists_capRawFactorRadius (m : ℕ) (j : Fin 4) :
    ∃ ε > 0, ∀ (t : CapClockInterval m j) (δ : ℝ), |δ| ≤ ε →
      capRawParameters m j (t, δ) ∈ capAmbientFactor m j := by
  let U := (capRawParameters m j) ⁻¹' capAmbientFactor m j
  have hU : IsOpen U := (capAmbientFactor_isOpen m j).preimage (capRawParameters m j).continuous
  have h0 : ∀ t : CapClockInterval m j, (t, (0 : ℝ)) ∈ U := by
    intro t
    change capRawParameters m j (t, 0) ∈ capAmbientFactor m j
    rw [capRawParameters_zero]
    exact capCenter_mem_factor m j t
  simpa only [Real.norm_eq_abs, U, mem_preimage] using compact_zero_normal_strip U hU h0

def capRawFactorRadius (m : ℕ) (j : Fin 4) : ℝ :=
  Classical.choose (exists_capRawFactorRadius m j)

theorem capRawFactorRadius_pos (m : ℕ) (j : Fin 4) : 0 < capRawFactorRadius m j :=
  (Classical.choose_spec (exists_capRawFactorRadius m j)).1

theorem capRawFactorRadius_support (m : ℕ) (j : Fin 4) (t : CapClockInterval m j) (δ : ℝ)
    (hδ : |δ| ≤ capRawFactorRadius m j) :
    capRawParameters m j (t, δ) ∈ capAmbientFactor m j :=
  (Classical.choose_spec (exists_capRawFactorRadius m j)).2 t δ hδ

/-- The exact chronological untwist: right caps use L and left caps use K. -/
def capUntwist (m : ℕ) (j : Fin 4) : Space ≃ₜ Space :=
  if j = 0 ∨ j = 2 then lUntwist m else kUntwist m

@[simp] theorem capUntwist_axial (m : ℕ) (j : Fin 4) (p : Space) :
    capUntwist m j p 0 = p 0 := by
  by_cases hj : j = 0 ∨ j = 2 <;> simp [capUntwist, hj]

@[simp] theorem capUntwist_symm_axial (m : ℕ) (j : Fin 4) (p : Space) :
    (capUntwist m j).symm p 0 = p 0 := by
  by_cases hj : j = 0 ∨ j = 2 <;> simp [capUntwist, hj]

/-- Actual whole-cap untwisting lands in the literal planar baseline, including the seam. -/
theorem capUntwist_center_planar (m : ℕ) (j : Fin 4) (t : CapClockInterval m j) :
    capUntwist m j (capCenter m t) 2 = 0 := by
  have hc : capCenter m t ∈ capAmbientFactor m j := capCenter_mem_factor m j t
  have himage : capCenter m t ∈ range (circleCurve m) :=
    ⟨Circle.exp (2 * Real.pi / period m * (t : ℝ)), rfl⟩
  by_cases hj : j = 0 ∨ j = 2
  · have hx := (capAmbientFactor_right m j hj (capCenter m t)).mp hc
    have hbase := (lForward_mem_baselineImage_iff m (capCenter m t) hx).mpr himage
    simpa [capUntwist, hj] using baselineImage_planar m _ hbase
  · have hleft : j = 1 ∨ j = 3 := by fin_cases j <;> simp_all
    have hx := (capAmbientFactor_left m j hleft (capCenter m t)).mp hc
    have hbase := (kForward_mem_baselineImage_iff m (capCenter m t) hx).mpr himage
    simpa [capUntwist, hj] using baselineImage_planar m _ hbase

/-- Literal upper half-circle angle at the signed original endpoints. -/
def cutPhaseAngle : Fin 4 → ℝ := ![0, Real.pi, 0, Real.pi]

@[simp] theorem cutEndpointPhase_arg (j : Fin 4) :
    (cutEndpointPhase j : ℂ).arg = cutPhaseAngle j := by
  fin_cases j <;> norm_num [cutEndpointPhase, cutDirection, cutPhaseAngle, Complex.arg_neg_one]

/-- The actual existing Circle.path has the upper-π formula at odd cuts. -/
theorem cutPhasePath_exp (j : Fin 4) (t : unitInterval) :
    cutPhasePath j t = Circle.exp ((t : ℝ) * cutPhaseAngle j) := by
  rw [cutPhasePath, Circle.path_apply, Path.segment_apply]
  simp only [Circle.coe_one, Complex.arg_one]
  have hangle : Circle.angleDiff 1 (cutEndpointPhase j) = cutPhaseAngle j := by
    rw [Circle.angleDiff]
    simp only [Circle.coe_one, Complex.arg_one]
    fin_cases j <;> simp [cutPhaseAngle, Real.pi_pos.le]
  rw [hangle]
  simp [AffineMap.lineMap_apply_ring]

/-- The phase tail is genuinely in the closed upper half-plane. -/
theorem cutPhasePath_height_nonneg (j : Fin 4) (t : unitInterval) :
    0 ≤ (cutPhasePath j t : ℂ).im := by
  rw [cutPhasePath_exp]
  have him : (Circle.exp ((t : ℝ) * cutPhaseAngle j) : ℂ).im =
      Real.sin ((t : ℝ) * cutPhaseAngle j) := by
    change (Complex.exp (((((t : ℝ) * cutPhaseAngle j) : ℝ) : ℂ) * Complex.I)).im = _
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add, add_zero]
  rw [him]
  apply Real.sin_nonneg_of_mem_Icc
  have ha : 0 ≤ cutPhaseAngle j ∧ cutPhaseAngle j ≤ Real.pi := by
    fin_cases j <;> norm_num [cutPhaseAngle, Real.pi_pos.le]
  exact ⟨mul_nonneg t.property.1 ha.1,
    (mul_le_mul_of_nonneg_right t.property.2 ha.1).trans (by simpa using ha.2)⟩

private theorem complex_small_disk_bounds (z : ℂ) (hz : ‖z‖ ≤ (1 / 4 : ℝ)) :
    -(1 / 4 : ℝ) ≤ z.re ∧ z.re ≤ 1 / 4 ∧ z.re ^ 2 + z.im ^ 2 ≤ 1 / 16 := by
  have ha : |z.re| ≤ (1 / 4 : ℝ) := (Complex.abs_re_le_norm z).trans hz
  have hsq := Complex.sq_norm z
  simp only [Complex.normSq_apply] at hsq
  rcases abs_le.mp ha with ⟨hl, hr⟩
  refine ⟨hl, hr, ?_⟩
  nlinarith [norm_nonneg z]

/-- Every point of ALL four actual small cut disks is fixed by K.
This uses the proved inner full-turn or outer zero cutoff, never the transition annulus. -/
theorem kUntwist_cutDisk_fixed (m : ℕ) (j : Fin 4) (z : ℂ) (hz : ‖z‖ ≤ (1 / 4 : ℝ)) :
    kUntwist m (cutDiskCoordinates m j ![z.re, z.im]) = cutDiskCoordinates m j ![z.re, z.im] := by
  rcases complex_small_disk_bounds z hz with ⟨hl, hr, hs⟩
  rw [cutDiskCoordinates_literal]
  change kForward m ![cutAxis m, cutY j + z.re, z.im] = _
  fin_cases j
  · apply kForward_cut_inner_fixed m _ rfl
    norm_num [TwistCancellationMotion.radiusSquared, cutY]
    nlinarith
  · apply kForward_cut_inner_fixed m _ rfl
    norm_num [TwistCancellationMotion.radiusSquared, cutY]
    nlinarith
  · apply kForward_outer_fixed
    norm_num [TwistCancellationMotion.radiusSquared, cutY]
    nlinarith [sq_nonneg z.im]
  · apply kForward_outer_fixed
    norm_num [TwistCancellationMotion.radiusSquared, cutY]
    nlinarith [sq_nonneg z.im]

/-- Every point of ALL four actual small cut disks is fixed by L. -/
theorem lUntwist_cutDisk_fixed (m : ℕ) (j : Fin 4) (z : ℂ) (hz : ‖z‖ ≤ (1 / 4 : ℝ)) :
    lUntwist m (cutDiskCoordinates m j ![z.re, z.im]) = cutDiskCoordinates m j ![z.re, z.im] := by
  rcases complex_small_disk_bounds z hz with ⟨hl, hr, hs⟩
  rw [cutDiskCoordinates_literal]
  change lForward m ![cutAxis m, cutY j + z.re, z.im] = _
  fin_cases j
  · apply lForward_outer_fixed
    norm_num [TwistCancellationMotion.radiusSquared, lAxisShift, cutY]
    nlinarith [sq_nonneg z.im]
  · apply lForward_cut_inner_fixed m _ rfl
    norm_num [TwistCancellationMotion.radiusSquared, lAxisShift, cutY]
    nlinarith
  · apply lForward_cut_inner_fixed m _ rfl
    norm_num [TwistCancellationMotion.radiusSquared, lAxisShift, cutY]
    nlinarith
  · apply lForward_outer_fixed
    norm_num [TwistCancellationMotion.radiusSquared, lAxisShift, cutY]
    nlinarith [sq_nonneg z.im]

theorem capUntwist_cutDisk_fixed (m : ℕ) (j k : Fin 4) (z : ℂ) (hz : ‖z‖ ≤ (1 / 4 : ℝ)) :
    capUntwist m j (cutDiskCoordinates m k ![z.re, z.im]) =
      cutDiskCoordinates m k ![z.re, z.im] := by
  by_cases hj : j = 0 ∨ j = 2
  · simpa only [capUntwist, ite_eq_left hj] using lUntwist_cutDisk_fixed m k z hz
  · simpa only [capUntwist, ite_eq_right hj] using kUntwist_cutDisk_fixed m k z hz

theorem capUntwist_symm_cutDisk_fixed (m : ℕ) (j k : Fin 4) (z : ℂ)
    (hz : ‖z‖ ≤ (1 / 4 : ℝ)) :
    (capUntwist m j).symm (cutDiskCoordinates m k ![z.re, z.im]) =
      cutDiskCoordinates m k ![z.re, z.im] := by
  apply (capUntwist m j).injective
  rw [Homeomorph.apply_symm_apply, capUntwist_cutDisk_fixed m j k z hz]

@[simp] theorem capUntwist_cutPoint (m : ℕ) (j k : Fin 4) :
    capUntwist m j (cutPoint m k) = cutPoint m k := by
  simpa only [Complex.zero_re, Complex.zero_im,
    show (![0, 0] : DiskCoordinates) = 0 by ext i; fin_cases i <;> rfl,
    cutDiskCoordinates_zero] using
      capUntwist_cutDisk_fixed m j k 0 (by norm_num)

@[simp] theorem capUntwist_source_cut (m : ℕ) (j k : Fin 4) :
    capUntwist m j (circleCurve m (cutSource m k)) = circleCurve m (cutSource m k) := by
  have hg : circleCurve m (cutSource m k) = cutPoint m k := capCenter_cut m k
  rw [hg, capUntwist_cutPoint]

/-- The actual signed parallel endpoints lie in disks where BOTH untwists are fixed. -/
theorem capUntwist_rawParallel_cut (m : ℕ) (j k : Fin 4) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ cutAccessRadiusBound m) :
    capUntwist m j (rawParallel m δ (cutSource m k)) = rawParallel m δ (cutSource m k) := by
  let z : ℂ := (diagramCutRadius m δ * cutDirection k : ℝ)
  have hρ := diagramCutRadius_pos m δ hδ
  have hquarter := cutAccessRadiusBound_cut_le_quarter m δ hδ hmax k
  have hε : |cutDirection k| = 1 := by fin_cases k <;> norm_num [cutDirection]
  have hz : ‖z‖ ≤ (1 / 4 : ℝ) := by
    simpa [z, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hρ, hε, meridianRadius]
      using hquarter
  have he : rawParallel m δ (cutSource m k) = cutDiskCoordinates m k ![z.re, z.im] := by
    rw [rawParallel_cut, cutDiskCoordinates_literal]
    simp [z]
  rw [he]
  exact capUntwist_cutDisk_fixed m j k z hz

theorem capUntwist_symm_rawParallel_cut (m : ℕ) (j k : Fin 4) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ cutAccessRadiusBound m) :
    (capUntwist m j).symm (rawParallel m δ (cutSource m k)) = rawParallel m δ (cutSource m k) := by
  apply (capUntwist m j).injective
  rw [Homeomorph.apply_symm_apply, capUntwist_rawParallel_cut m j k δ hδ hmax]

/-- A literal reference family in the original factor: unnormalized raw b,
plus a positive interior height in the actual untwisted planar cap. -/
def capReferencePoint (m : ℕ) (j : Fin 4) (δ : ℝ) (u : unitInterval) : Space :=
  (capUntwist m j).symm (capUntwist m j (circleCurve m (capSourcePath m j u)) +
    δ • (diagramDirection m (capSourcePath m j u) +
      ((u : ℝ) * (1 - (u : ℝ))) • (Pi.single 2 (1 : ℝ) : Space)))

theorem capReferencePoint_joint_continuous (m : ℕ) (j : Fin 4) :
    Continuous (fun q : unitInterval × ℝ => capReferencePoint m j q.2 q.1) := by
  have hs : Continuous (fun q : unitInterval × ℝ => capSourcePath m j q.1) :=
    (capSourcePath m j).continuous.comp continuous_fst
  have hc := (capUntwist m j).continuous_toFun.comp ((circleCurve_smooth m).continuous.comp hs)
  have hb := (diagramDirection_contMDiff m).continuous.comp hs
  have hu : Continuous (fun q : unitInterval × ℝ => (q.1 : ℝ) * (1 - (q.1 : ℝ))) :=
    (continuous_subtype_val.comp continuous_fst).mul
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
  exact (capUntwist m j).continuous_invFun.comp
    (hc.add (continuous_snd.smul (hb.add (hu.smul continuous_const))))

@[simp] theorem capReferencePoint_zero_offset (m : ℕ) (j : Fin 4) (u : unitInterval) :
    capReferencePoint m j 0 u = circleCurve m (capSourcePath m j u) := by
  simp [capReferencePoint]

theorem capReferencePoint_source (m : ℕ) (j : Fin 4) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ cutAccessRadiusBound m) :
    capReferencePoint m j δ 0 = rawParallel m δ (cutSource m j) := by
  simpa only [capReferencePoint, Path.source, show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_mul, zero_smul,
    add_zero, capUntwist_source_cut, rawParallel] using
      capUntwist_symm_rawParallel_cut m j j δ hδ hmax

theorem capReferencePoint_target (m : ℕ) (j : Fin 4) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ cutAccessRadiusBound m) :
    capReferencePoint m j δ 1 = rawParallel m δ (cutSource m (capNextCut j)) := by
  simpa only [capReferencePoint, Path.target, show ((1 : unitInterval) : ℝ) = 1 from rfl, sub_self, mul_zero, zero_smul,
    add_zero, capUntwist_source_cut, rawParallel] using
      capUntwist_symm_rawParallel_cut m j (capNextCut j) δ hδ hmax

/-- Actual untwist/inverse preserve the axial coordinate of this literal raw-b reference. -/
theorem capReferencePoint_axial (m : ℕ) (j : Fin 4) (δ : ℝ) (u : unitInterval) :
    capReferencePoint m j δ u 0 = rawParallel m δ (capSourcePath m j u) 0 := by
  simp [capReferencePoint, capUntwist_symm_axial, capUntwist_axial, rawParallel,
    Pi.add_apply, Pi.smul_apply]

/-- Every sufficiently small reference cap lies in the actual same factor as the raw cap. -/
theorem capReferencePoint_mem_factor (m : ℕ) (j : Fin 4) (δ : ℝ) (u : unitInterval)
    (hδ : |δ| ≤ capRawFactorRadius m j) : capReferencePoint m j δ u ∈ capAmbientFactor m j := by
  have hr := capRawFactorRadius_support m j ⟨capClockAt m j u, capClockAt_mem m j u⟩ δ hδ
  change -1 < cutDirection j * (rawParallel m δ (capSourcePath m j u) 0 - cutAxis m) at hr
  change -1 < cutDirection j * (capReferencePoint m j δ u 0 - cutAxis m)
  rw [capReferencePoint_axial]
  exact hr

/-- The interior of the reference is strictly ABOVE the actual planar untwisted knot. -/
theorem capReferencePoint_untwisted_height (m : ℕ) (j : Fin 4) (δ : ℝ) (u : unitInterval) :
    capUntwist m j (capReferencePoint m j δ u) 2 = δ * ((u : ℝ) * (1 - (u : ℝ))) := by
  have hplanar := capUntwist_center_planar m j ⟨capClockAt m j u, capClockAt_mem m j u⟩
  change capUntwist m j (circleCurve m (capSourcePath m j u)) 2 = 0 at hplanar
  rw [capReferencePoint, Homeomorph.apply_symm_apply]
  have hb : diagramDirection m (capSourcePath m j u) 2 = 0 := by simp [diagramDirection]
  simp only [Pi.add_apply, Pi.smul_apply, hplanar, hb, Pi.single_eq_same, zero_add, smul_eq_mul, mul_one]

private theorem capUntwist_baseline_iff (m : ℕ) (j : Fin 4) (p : Space)
    (hp : p ∈ capAmbientFactor m j) :
    capUntwist m j p ∈ baselineImage m ↔ p ∈ range (circleCurve m) := by
  by_cases hj : j = 0 ∨ j = 2
  · have hx := (capAmbientFactor_right m j hj p).mp hp
    simpa [capUntwist, hj] using lForward_mem_baselineImage_iff m p hx
  · have hleft : j = 1 ∨ j = 3 := by fin_cases j <;> simp_all
    have hx := (capAmbientFactor_left m j hleft p).mp hp
    simpa [capUntwist, hj] using kForward_mem_baselineImage_iff m p hx

/-- Actual reference avoidance: positive interior height and the SAME actual signed endpoints. -/
theorem capReferencePoint_not_knot (m : ℕ) (j : Fin 4) (δ : ℝ) (u : unitInterval)
    (hδ : 0 < δ) (hcut : δ ≤ cutAccessRadiusBound m)
    (hfactor : δ ≤ capRawFactorRadius m j) :
    capReferencePoint m j δ u ∉ range (circleCurve m) := by
  have htrace := hcut.trans (cutAccessRadiusBound_le_trace m)
  by_cases hu0 : u = 0
  · subst u
    rw [capReferencePoint_source m j δ hδ hcut]
    exact (diagramParallelMap m δ hδ htrace (cutSource m j)).property
  by_cases hu1 : u = 1
  · subst u
    rw [capReferencePoint_target m j δ hδ hcut]
    exact (diagramParallelMap m δ hδ htrace (cutSource m (capNextCut j))).property
  have huv0 : (u : ℝ) ≠ 0 := by intro h; exact hu0 (Subtype.ext h)
  have huv1 : (u : ℝ) ≠ 1 := by intro h; exact hu1 (Subtype.ext h)
  have hu0' : 0 < (u : ℝ) := lt_of_le_of_ne u.property.1 (Ne.symm huv0)
  have hu1' : (u : ℝ) < 1 := lt_of_le_of_ne u.property.2 huv1
  have hheight : 0 < capUntwist m j (capReferencePoint m j δ u) 2 := by
    rw [capReferencePoint_untwisted_height]
    exact mul_pos hδ (mul_pos hu0' (sub_pos.mpr hu1'))
  intro hk
  have hm := (capUntwist_baseline_iff m j (capReferencePoint m j δ u)
    (capReferencePoint_mem_factor m j δ u (by simpa [abs_of_pos hδ] using hfactor))).mpr hk
  exact hheight.ne' (baselineImage_planar m _ hm)

def capReferenceRadiusBound (m : ℕ) (j : Fin 4) : ℝ :=
  min (cutAccessRadiusBound m) (capRawFactorRadius m j)

theorem capReferenceRadiusBound_pos (m : ℕ) (j : Fin 4) : 0 < capReferenceRadiusBound m j :=
  lt_min (cutAccessRadiusBound_pos m) (capRawFactorRadius_pos m j)

/-- A genuine endpoint-fixed comparison reference PATH in the actual spatial complement. -/
def capReferenceSpatialPath (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) :
    Path (diagramParallelMap m δ hδ
      (hmax.trans ((min_le_left _ _).trans (cutAccessRadiusBound_le_trace m))) (cutSource m j))
    (diagramParallelMap m δ hδ
      (hmax.trans ((min_le_left _ _).trans (cutAccessRadiusBound_le_trace m)))
      (cutSource m (capNextCut j))) where
  toFun u := ⟨capReferencePoint m j δ u, capReferencePoint_not_knot m j δ u hδ
    (hmax.trans (min_le_left _ _)) (hmax.trans (min_le_right _ _))⟩
  continuous_toFun := ((capReferencePoint_joint_continuous m j).comp
    (continuous_id.prodMk continuous_const)).subtype_mk _
  source' := Subtype.ext (capReferencePoint_source m j δ hδ (hmax.trans (min_le_left _ _)))
  target' := Subtype.ext (capReferencePoint_target m j δ hδ (hmax.trans (min_le_left _ _)))

/-- The ACTUAL local punctured product uses the radius proved from the actual factor geometry. -/
abbrev CapLocalProduct (m : ℕ) (j : Fin 4) :=
  CapClockInterval m j × {n : E2 // n ≠ 0 ∧ ‖n‖ ≤ capTubeRadius m j}

def capLocalSphereMap (m : ℕ) (j : Fin 4) : C(CapLocalProduct m j, SphereChart.S3) :=
  (capTubeParameters m j).comp
    ⟨fun q => (q.1, q.2.1), continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩

theorem capLocalSphereMap_factor (m : ℕ) (j : Fin 4) (q : CapLocalProduct m j) :
    capLocalSphereMap m j q ∈ capSphereFactor m j := capTubeRadius_support m j q.1 q.2.1 q.2.2.2

theorem capLocalSphereMap_not_north (m : ℕ) (j : Fin 4) (q : CapLocalProduct m j) :
    capLocalSphereMap m j q ≠ SphereChart.northPole :=
  capSphereFactor_not_north m j _ (capLocalSphereMap_factor m j q)

def capLocalPatchMap (m : ℕ) (j : Fin 4) : C(CapLocalProduct m j, NorthPatch) where
  toFun q := ⟨capLocalSphereMap m j q, capLocalSphereMap_not_north m j q⟩
  continuous_toFun := (capLocalSphereMap m j).continuous.subtype_mk _

def capLocalSpaceMap (m : ℕ) (j : Fin 4) : C(CapLocalProduct m j, Space) :=
  (positiveChartHomeomorph.symm : C(NorthPatch, Space)).comp (capLocalPatchMap m j)

/-- Literal spatial coordinates, using the EXISTING positive chart inverse. -/
theorem capLocalSpaceMap_chart (m : ℕ) (j : Fin 4) (q : CapLocalProduct m j) :
    OrientedSphereChart.embedding (capLocalSpaceMap m j q) = capLocalSphereMap m j q := by
  change (positiveChartHomeomorph (positiveChartHomeomorph.symm (capLocalPatchMap m j q)) :
    SphereChart.S3) = capLocalSphereMap m j q
  rw [Homeomorph.apply_symm_apply]
  rfl

theorem capLocalSpaceMap_factor (m : ℕ) (j : Fin 4) (q : CapLocalProduct m j) :
    capLocalSpaceMap m j q ∈ capAmbientFactor m j := by
  obtain ⟨p, hp, he⟩ := capLocalSphereMap_factor m j q
  have hc : OrientedSphereChart.embedding (capLocalSpaceMap m j q) =
      OrientedSphereChart.embedding p := (capLocalSpaceMap_chart m j q).trans he.symm
  have heq := OrientedSphereChart.embedding.isEmbedding.injective hc
  rw [heq]
  exact hp

theorem capLocalSpaceMap_not_knot (m : ℕ) (j : Fin 4) (q : CapLocalProduct m j) :
    capLocalSpaceMap m j q ∉ range (circleCurve m) := by
  rintro ⟨s, hs⟩
  apply capTubeParameters_not_knot m j q.1 q.2.1 q.2.2.1 q.2.2.2
  refine ⟨s, ?_⟩
  change OrientedSphereChart.embedding (circleCurve m s) = capLocalSphereMap m j q
  rw [hs]
  exact capLocalSpaceMap_chart m j q

/-- Genuine inclusion of the actual punctured factor tube in the actual spatial complement. -/
def capLocalSpatialMap (m : ℕ) (j : Fin 4) : C(CapLocalProduct m j, SpatialComplement m) where
  toFun q := ⟨capLocalSpaceMap m j q, capLocalSpaceMap_not_knot m j q⟩
  continuous_toFun := (capLocalSpaceMap m j).continuous.subtype_mk _

theorem capLocalSpatialMap_right (m : ℕ) (j : Fin 4) (hj : j = 0 ∨ j = 2)
    (q : CapLocalProduct m j) : capLocalSpatialMap m j q ∈ rightRegion m :=
  (capAmbientFactor_right m j hj (capLocalSpaceMap m j q)).mp (capLocalSpaceMap_factor m j q)

theorem capLocalSpatialMap_left (m : ℕ) (j : Fin 4) (hj : j = 1 ∨ j = 3)
    (q : CapLocalProduct m j) : capLocalSpatialMap m j q ∈ leftRegion m :=
  (capAmbientFactor_left m j hj (capLocalSpaceMap m j q)).mp (capLocalSpaceMap_factor m j q)

/-- This actual map is injective from existing closed-tube injectivity and the proper clock chart. -/
theorem capLocalSpatialMap_injective (m : ℕ) (j : Fin 4) :
    Injective (capLocalSpatialMap m j) := by
  intro p q hpq
  have hspace : capLocalSpaceMap m j p = capLocalSpaceMap m j q := congrArg Subtype.val hpq
  have hsphere := congrArg OrientedSphereChart.embedding hspace
  rw [capLocalSpaceMap_chart, capLocalSpaceMap_chart] at hsphere
  change tubeMap (positiveRepresentative m) (capSourceClockMap m j p.1, p.2.1) =
    tubeMap (positiveRepresentative m) (capSourceClockMap m j q.1, q.2.1) at hsphere
  have hp : (capSourceClockMap m j p.1, p.2.1) ∈
      closedRadialDomain (tubeRadius (positiveRepresentative m)) :=
    p.2.2.2.trans (capTubeRadius_lt_global m j).le
  have hq : (capSourceClockMap m j q.1, q.2.1) ∈
      closedRadialDomain (tubeRadius (positiveRepresentative m)) :=
    q.2.2.2.trans (capTubeRadius_lt_global m j).le
  have he := tubeMap_injOn_closed (positiveRepresentative m) hp hq hsphere
  apply Prod.ext
  · exact capSourceClockMap_injective m j (congrArg Prod.fst he)
  · exact Subtype.ext (congrArg Prod.snd he)

private theorem capStartClock_mem (m : ℕ) (j : Fin 4) : capStartClock m j ∈ CapClockInterval m j :=
  ⟨(capStartClock_mem_interior m j).1.le, (capStartClock_mem_interior m j).2.le⟩

/-- Actual increasing-angle normal Circle at the literal cap-start clock and sigma/2 radius. -/
def capLocalNormalCircle (m : ℕ) (j : Fin 4) : C(Circle, CapLocalProduct m j) :=
  clockNormalSection (capClockLeft m j) (capClockRight m j) (capTubeRadius m j)
    (capStartClock m j) (capStartClock_mem m j) (capTubeRadius_pos m j)

def capLocalNormalPoint (m : ℕ) (j : Fin 4) : CapLocalProduct m j := capLocalNormalCircle m j 1

def capLocalNormalLoop (m : ℕ) (j : Fin 4) :
    Path (capLocalNormalPoint m j) (capLocalNormalPoint m j) :=
  positiveLoop.map (capLocalNormalCircle m j).continuous

def capLocalNormalClass (m : ℕ) (j : Fin 4) :
    FundamentalGroup (CapLocalProduct m j) (capLocalNormalPoint m j) :=
  FundamentalGroup.fromPath ⟦capLocalNormalLoop m j⟧

/-- Both inverse laws specialize the ACTUAL product deformation to the PROVED actual radius. -/
def capLocalPi1EquivCircle (m : ℕ) (j : Fin 4) :
    FundamentalGroup (CapLocalProduct m j) (capLocalNormalPoint m j) ≃*
      FundamentalGroup Circle 1 :=
  clockNormalPi1EquivCircle (capClockLeft m j) (capClockRight m j) (capTubeRadius m j)
    (capStartClock m j) (capStartClock_mem m j) (capTubeRadius_pos m j)

theorem capLocalPi1EquivCircle_normal (m : ℕ) (j : Fin 4) :
    capLocalPi1EquivCircle m j (capLocalNormalClass m j) = positiveClass :=
  clockNormalPositiveClass_normalization (capClockLeft m j) (capClockRight m j) (capTubeRadius m j)
    (capStartClock m j) (capStartClock_mem m j) (capTubeRadius_pos m j)

private theorem cap_two_trace_normal_loop_homotopic (m : ℕ) (j : Fin 4)
    {x : CapLocalProduct m j} (p q : Path x (capLocalNormalPoint m j)) :
    (p.trans ((capLocalNormalLoop m j).trans p.symm)).Homotopic
      (q.trans ((capLocalNormalLoop m j).trans q.symm)) :=
  clockNormal_two_trace_normal_loop_homotopic (capClockLeft m j) (capClockRight m j)
    (capTubeRadius m j) (capStartClock m j) (capStartClock_mem m j) (capTubeRadius_pos m j) p q

private theorem cap_two_trace_normal_power_transport (m : ℕ) (j : Fin 4)
    {x : CapLocalProduct m j} (p q : Path x (capLocalNormalPoint m j)) (e : ℤ) :
    (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm (capLocalNormalClass m j ^ e) =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm (capLocalNormalClass m j ^ e) :=
  clockNormal_two_trace_normal_power_transport (capClockLeft m j) (capClockRight m j)
    (capTubeRadius m j) (capStartClock m j) (capStartClock_mem m j) (capTubeRadius_pos m j) p q e

private theorem positive_mul_image_Ioo {c a b : ℝ} (hc : 0 < c) :
    (fun t : ℝ => c * t) '' Ioo a b = Ioo (c * a) (c * b) := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨mul_lt_mul_of_pos_left ht.1 hc, mul_lt_mul_of_pos_left ht.2 hc⟩
  · intro hx
    refine ⟨x / c, ⟨?_, ?_⟩, ?_⟩
    · exact (lt_div_iff₀ hc).mpr (by simpa [mul_comm] using hx.1)
    · exact (div_lt_iff₀ hc).mpr (by simpa [mul_comm] using hx.2)
    · field_simp [hc.ne']

/-- The actual OPEN source arc inside the previously proved compact proper clock arc. -/
def capOpenSourceArc (m : ℕ) (j : Fin 4) : Set Circle :=
  (fun t : ℝ => Circle.exp (2 * Real.pi / period m * t)) ''
    Ioo (capClockLeft m j) (capClockRight m j)

theorem capOpenSourceArc_isOpen (m : ℕ) (j : Fin 4) : IsOpen (capOpenSourceArc m j) := by
  have hscale : 0 < 2 * Real.pi / period m := div_pos (by positivity) (period_pos m)
  change IsOpen ((Circle.exp ∘ fun t : ℝ => 2 * Real.pi / period m * t) '' _)
  rw [image_comp, positive_mul_image_Ioo hscale]
  exact isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo

theorem capOpenSourceArc_subset_range (m : ℕ) (j : Fin 4) :
    capOpenSourceArc m j ⊆ range (capSourceClockMap m j) := by
  rintro s ⟨t, ht, rfl⟩
  exact ⟨⟨t, ⟨ht.1.le, ht.2.le⟩⟩, rfl⟩

theorem capClockAt_mem_core (m : ℕ) (j : Fin 4) (u : unitInterval) :
    capClockAt m j u ∈ Icc (capStartClock m j) (capEndClock m j) := by
  have h := capClock_lt m j
  dsimp [capClockAt]
  constructor <;> nlinarith [u.property.1, u.property.2]

theorem capSourcePath_mem_open_arc (m : ℕ) (j : Fin 4) (u : unitInterval) :
    capSourcePath m j u ∈ capOpenSourceArc m j := by
  have hu := capClockAt_mem_core m j u
  exact ⟨capClockAt m j u,
    ⟨lt_of_lt_of_le (capStartClock_mem_interior m j).1 hu.1,
      lt_of_le_of_lt hu.2 (capEndClock_mem_interior m j).2⟩, rfl⟩

/-- Literal source open arc times the actual small open normal disk. -/
def capOpenTubeDomain (m : ℕ) (j : Fin 4) : Set (Circle × E2) :=
  (capOpenSourceArc m j).prod (Metric.ball 0 (capTubeRadius m j))

theorem capOpenTubeDomain_isOpen (m : ℕ) (j : Fin 4) : IsOpen (capOpenTubeDomain m j) :=
  (capOpenSourceArc_isOpen m j).prod Metric.isOpen_ball

theorem capOpenTubeDomain_subset_global (m : ℕ) (j : Fin 4) :
    capOpenTubeDomain m j ⊆ (tubularHomeomorph (positiveRepresentative m)).source := by
  rintro ⟨s, n⟩ ⟨hs, hn⟩
  change ‖n‖ < tubeRadius (positiveRepresentative m)
  exact lt_trans (by simpa [Metric.mem_ball, dist_zero_right] using hn) (capTubeRadius_lt_global m j)

/-- This is an ACTUAL ambient open tube window, not a supplied local-chart certificate. -/
def capTubeWindow (m : ℕ) (j : Fin 4) : Set SphereChart.S3 :=
  tubeMap (positiveRepresentative m) '' capOpenTubeDomain m j

theorem capTubeWindow_isOpen (m : ℕ) (j : Fin 4) : IsOpen (capTubeWindow m j) :=
  (tubularHomeomorph (positiveRepresentative m)).isOpen_image_of_subset_source
    (capOpenTubeDomain_isOpen m j) (capOpenTubeDomain_subset_global m j)

theorem capTubeWindow_subset_global (m : ℕ) (j : Fin 4) :
    capTubeWindow m j ⊆ (tubularHomeomorph (positiveRepresentative m)).target := by
  rintro y ⟨p, hp, rfl⟩
  exact (tubularHomeomorph (positiveRepresentative m)).map_source (capOpenTubeDomain_subset_global m j hp)

theorem capTubeWindow_subset_factor (m : ℕ) (j : Fin 4) :
    capTubeWindow m j ⊆ capSphereFactor m j := by
  rintro y ⟨⟨s, n⟩, ⟨⟨t, ht, hts⟩, hn⟩, hty⟩
  change Circle.exp (2 * Real.pi / period m * t) = s at hts
  rw [← hty, ← hts]
  exact capTubeRadius_support m j ⟨t, ⟨ht.1.le, ht.2.le⟩⟩ n
    (by exact (show ‖n‖ < capTubeRadius m j from by simpa [Metric.mem_ball, dist_zero_right] using hn).le)

/-- Both raw/reference zero-offset caps lie in the interior of THIS same actual window. -/
theorem capTubeWindow_center (m : ℕ) (j : Fin 4) (u : unitInterval) :
    positiveRepresentative m (capSourcePath m j u) ∈ capTubeWindow m j := by
  refine ⟨(capSourcePath m j u, (0 : E2)), ⟨capSourcePath_mem_open_arc m j u, ?_⟩,
    tubeMap_zero _ _⟩
  simpa using capTubeRadius_pos m j

/-- Actual inverse coordinate membership follows from the frozen actual inverse laws. -/
theorem capTubeWindow_inverse_mem (m : ℕ) (j : Fin 4) (y : SphereChart.S3)
    (hy : y ∈ capTubeWindow m j) :
    (tubularHomeomorph (positiveRepresentative m)).symm y ∈ capOpenTubeDomain m j := by
  obtain ⟨p, hp, hpy⟩ := hy
  have hi : (tubularHomeomorph (positiveRepresentative m)).symm y = p := by
    rw [← hpy]
    exact (tubularHomeomorph (positiveRepresentative m)).left_inv
      (capOpenTubeDomain_subset_global m j hp)
  rw [hi]
  exact hp

def capWindowInverse (m : ℕ) (j : Fin 4) : C(↥(capTubeWindow m j), Circle × E2) where
  toFun y := (tubularHomeomorph (positiveRepresentative m)).symm y.1
  continuous_toFun := (tubularHomeomorph (positiveRepresentative m)).continuousOn_symm.comp_continuous
    continuous_subtype_val (fun y => capTubeWindow_subset_global m j y.property)

def capWindowClock (m : ℕ) (j : Fin 4) : C(↥(capTubeWindow m j), CapClockInterval m j) :=
  ((capSourceClockHomeomorph m j).symm : C(range (capSourceClockMap m j), CapClockInterval m j)).comp
    { toFun := fun y => ⟨(capWindowInverse m j y).1,
        capOpenSourceArc_subset_range m j (capTubeWindow_inverse_mem m j y.1 y.2).1⟩
      continuous_toFun := (continuous_fst.comp (capWindowInverse m j).continuous).subtype_mk _ }

/-- Actual inverse foot lifted by the proper clock HOMEOMORPHISM, never an argument choice. -/
theorem capWindowClock_source (m : ℕ) (j : Fin 4) (y : ↥(capTubeWindow m j)) :
    capSourceClockMap m j (capWindowClock m j y) = (capWindowInverse m j y).1 := by
  change (capSourceClockHomeomorph m j ((capSourceClockHomeomorph m j).symm
    ⟨(capWindowInverse m j y).1, _⟩) : Circle) = (capWindowInverse m j y).1
  rw [Homeomorph.apply_symm_apply]

def capWindowCoordinates (m : ℕ) (j : Fin 4) :
    C(↥(capTubeWindow m j), CapClockInterval m j × E2) :=
  (capWindowClock m j).prodMk
    ⟨fun y => (capWindowInverse m j y).2, continuous_snd.comp (capWindowInverse m j).continuous⟩

theorem capWindowCoordinates_norm_lt (m : ℕ) (j : Fin 4) (y : ↥(capTubeWindow m j)) :
    ‖(capWindowCoordinates m j y).2‖ < capTubeRadius m j := by
  change ‖((tubularHomeomorph (positiveRepresentative m)).symm y.1).2‖ < capTubeRadius m j
  simpa [Metric.mem_ball, dist_zero_right] using (capTubeWindow_inverse_mem m j y.1 y.2).2

theorem capWindowCoordinates_map (m : ℕ) (j : Fin 4) (y : ↥(capTubeWindow m j)) :
    capTubeParameters m j (capWindowCoordinates m j y) = y.1 := by
  change tubeMap (positiveRepresentative m)
    (capSourceClockMap m j (capWindowClock m j y), (capWindowInverse m j y).2) = y.1
  rw [capWindowClock_source]
  exact (tubularHomeomorph (positiveRepresentative m)).right_inv (capTubeWindow_subset_global m j y.2)

/-- Actual normal nonvanishing at every knot-free point of the same window. -/
theorem capWindowCoordinates_normal_ne_zero (m : ℕ) (j : Fin 4) (y : ↥(capTubeWindow m j))
    (hy : y.1 ∉ range (positiveRepresentative m)) : (capWindowCoordinates m j y).2 ≠ 0 := by
  intro hzero
  apply hy
  have hm := capWindowCoordinates_map m j y
  change tubeMap (positiveRepresentative m)
    (capSourceClockMap m j (capWindowClock m j y), (capWindowCoordinates m j y).2) = y.1 at hm
  rw [hzero, tubeMap_zero] at hm
  exact ⟨capSourceClockMap m j (capWindowClock m j y), hm⟩

/-- The raw family is kept literal for every smaller offset, including zero. -/
def capRawSphereParameters (m : ℕ) (j : Fin 4) : C(unitInterval × ℝ, SphereChart.S3) where
  toFun q := positiveParallel m q.2 (capSourcePath m j q.1)
  continuous_toFun := by
    have hs : Continuous (fun q : unitInterval × ℝ => capSourcePath m j q.1) :=
      (capSourcePath m j).continuous.comp continuous_fst
    exact OrientedSphereChart.chartMap_contMDiff.continuous.comp
      (((circleCurve_smooth m).continuous.comp hs).add
        (continuous_snd.smul ((diagramDirection_contMDiff m).continuous.comp hs)))

def capReferenceSphereParameters (m : ℕ) (j : Fin 4) : C(unitInterval × ℝ, SphereChart.S3) :=
  ⟨fun q => OrientedSphereChart.embedding (capReferencePoint m j q.2 q.1),
    OrientedSphereChart.chartMap_contMDiff.continuous.comp (capReferencePoint_joint_continuous m j)⟩

/-- Actual uniform common window for BOTH traces. Every smaller delta remains usable. -/
theorem exists_capComparisonRadius (m : ℕ) (j : Fin 4) :
    ∃ ε > 0, ∀ (u : unitInterval) (δ : ℝ), |δ| ≤ ε →
      capRawSphereParameters m j (u, δ) ∈ capTubeWindow m j ∧
      capReferenceSphereParameters m j (u, δ) ∈ capTubeWindow m j := by
  let U := (capRawSphereParameters m j) ⁻¹' capTubeWindow m j ∩
    (capReferenceSphereParameters m j) ⁻¹' capTubeWindow m j
  have hU : IsOpen U := ((capTubeWindow_isOpen m j).preimage (capRawSphereParameters m j).continuous).inter
    ((capTubeWindow_isOpen m j).preimage (capReferenceSphereParameters m j).continuous)
  have hzero : ∀ u : unitInterval, (u, (0 : ℝ)) ∈ U := by
    intro u
    constructor
    · change positiveParallel m 0 (capSourcePath m j u) ∈ capTubeWindow m j
      rw [positiveParallel_zero]
      exact capTubeWindow_center m j u
    · change OrientedSphereChart.embedding (capReferencePoint m j 0 u) ∈ capTubeWindow m j
      rw [capReferencePoint_zero_offset]
      exact capTubeWindow_center m j u
  simpa only [Real.norm_eq_abs, U, mem_inter_iff, mem_preimage] using compact_zero_normal_strip U hU hzero

def capComparisonRadius (m : ℕ) (j : Fin 4) : ℝ := Classical.choose (exists_capComparisonRadius m j)

theorem capComparisonRadius_pos (m : ℕ) (j : Fin 4) : 0 < capComparisonRadius m j :=
  (Classical.choose_spec (exists_capComparisonRadius m j)).1

theorem capComparisonRadius_support (m : ℕ) (j : Fin 4) (u : unitInterval) (δ : ℝ)
    (hδ : |δ| ≤ capComparisonRadius m j) :
    capRawSphereParameters m j (u, δ) ∈ capTubeWindow m j ∧
      capReferenceSphereParameters m j (u, δ) ∈ capTubeWindow m j :=
  (Classical.choose_spec (exists_capComparisonRadius m j)).2 u δ hδ

/-- Literal actual tube points in the smaller open window, with their explicit clock witnesses. -/
theorem capTubeWindow_tube (m : ℕ) (j : Fin 4) (t : CapClockInterval m j) (n : E2)
    (ht : (t : ℝ) ∈ Ioo (capClockLeft m j) (capClockRight m j))
    (hn : ‖n‖ < capTubeRadius m j) : capTubeParameters m j (t, n) ∈ capTubeWindow m j :=
  ⟨(capSourceClockMap m j t, n),
    ⟨⟨t.1, ht, rfl⟩, by simpa [Metric.mem_ball, dist_zero_right] using hn⟩, rfl⟩

/-- Exact inverse law in the proper CLOCK model, not only the sphere tube inverse. -/
theorem capWindowCoordinates_tube (m : ℕ) (j : Fin 4) (t : CapClockInterval m j) (n : E2)
    (ht : (t : ℝ) ∈ Ioo (capClockLeft m j) (capClockRight m j))
    (hn : ‖n‖ < capTubeRadius m j) :
    capWindowCoordinates m j ⟨capTubeParameters m j (t, n), capTubeWindow_tube m j t n ht hn⟩ = (t, n) := by
  let y : ↥(capTubeWindow m j) := ⟨capTubeParameters m j (t, n), capTubeWindow_tube m j t n ht hn⟩
  have hs : (capSourceClockMap m j t, n) ∈ (tubularHomeomorph (positiveRepresentative m)).source :=
    lt_trans hn (capTubeRadius_lt_global m j)
  have hi : capWindowInverse m j y = (capSourceClockMap m j t, n) :=
    (tubularHomeomorph (positiveRepresentative m)).left_inv hs
  apply Prod.ext
  · change capWindowClock m j y = t
    apply capSourceClockMap_injective m j
    rw [capWindowClock_source]
    exact congrArg Prod.fst hi
  · change (capWindowInverse m j y).2 = n
    exact congrArg Prod.snd hi

/-- Actual small cut disk contained in the SAME factor window, independent of the global winding radius. -/
theorem exists_capCutDiskRadius (m : ℕ) (j : Fin 4) :
    ∃ ρ > 0, ρ < windingRadius m j ∧
      ∀ z : ℂ, ‖z‖ ≤ ρ → cutDiskComplex m j z ∈ capTubeWindow m j := by
  let U : Set (unitInterval × ℂ) := {q | cutDiskComplex m j q.2 ∈ capTubeWindow m j}
  have hU : IsOpen U := (capTubeWindow_isOpen m j).preimage
    ((cutDiskComplex_continuous m j).comp continuous_snd)
  have hzero : ∀ u : unitInterval, (u, (0 : ℂ)) ∈ U := by
    intro u
    change cutDiskComplex m j 0 ∈ capTubeWindow m j
    rw [cutDiskComplex_zero]
    simpa only [Path.source] using capTubeWindow_center m j 0
  obtain ⟨ε, hε, hstrip⟩ := compact_zero_normal_strip U hU hzero
  refine ⟨min ε (windingRadius m j / 2), lt_min hε (half_pos (windingRadius_pos m j)), ?_, ?_⟩
  · exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self (windingRadius_pos m j))
  · intro z hz
    exact hstrip 0 z (hz.trans (min_le_left _ _))

def capCutDiskRadius (m : ℕ) (j : Fin 4) : ℝ := Classical.choose (exists_capCutDiskRadius m j)

theorem capCutDiskRadius_pos (m : ℕ) (j : Fin 4) : 0 < capCutDiskRadius m j :=
  (Classical.choose_spec (exists_capCutDiskRadius m j)).1

theorem capCutDiskRadius_lt_winding (m : ℕ) (j : Fin 4) : capCutDiskRadius m j < windingRadius m j :=
  (Classical.choose_spec (exists_capCutDiskRadius m j)).2.1

theorem capCutDiskRadius_support (m : ℕ) (j : Fin 4) (z : ℂ) (hz : ‖z‖ ≤ capCutDiskRadius m j) :
    cutDiskComplex m j z ∈ capTubeWindow m j :=
  (Classical.choose_spec (exists_capCutDiskRadius m j)).2.2 z hz

theorem capCutDiskRadius_lt_tube (m : ℕ) (j : Fin 4) : capCutDiskRadius m j < tubeDiskRadius m j :=
  lt_trans (capCutDiskRadius_lt_winding m j) (windingRadius_lt_tube_disk m j)

/-- One cap's common ACTUAL positive bound: original access, factor, two-family inverse window,
and the smaller cut disk used for the local-generator comparison. -/
def capGeometryRadiusBound (m : ℕ) (j : Fin 4) : ℝ :=
  min (capReferenceRadiusBound m j)
    (min (capComparisonRadius m j) (capCutDiskRadius m j / (2 * sourceClockScale m)))

theorem capGeometryRadiusBound_pos (m : ℕ) (j : Fin 4) : 0 < capGeometryRadiusBound m j :=
  lt_min (capReferenceRadiusBound_pos m j)
    (lt_min (capComparisonRadius_pos m j)
      (div_pos (capCutDiskRadius_pos m j) (mul_pos (by norm_num) (sourceClockScale_pos m))))

theorem capGeometryRadiusBound_le_reference (m : ℕ) (j : Fin 4) :
    capGeometryRadiusBound m j ≤ capReferenceRadiusBound m j := min_le_left _ _

theorem capGeometryRadiusBound_le_comparison (m : ℕ) (j : Fin 4) :
    capGeometryRadiusBound m j ≤ capComparisonRadius m j :=
  (min_le_right _ _).trans (min_le_left _ _)

/-- The actual planar radius is inside the local cut window AND the frozen winding disk. -/
theorem capGeometryRadiusBound_cut_radius (m : ℕ) (j : Fin 4) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ capGeometryRadiusBound m j) :
    0 < diagramCutRadius m δ ∧ diagramCutRadius m δ < capCutDiskRadius m j := by
  have hscale := sourceClockScale_pos m
  have hd : δ ≤ capCutDiskRadius m j / (2 * sourceClockScale m) :=
    hmax.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hm := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hscale)).mp hd
  refine ⟨diagramCutRadius_pos m δ hδ, ?_⟩
  dsimp [diagramCutRadius]
  nlinarith [capCutDiskRadius_pos m j]

open KnotHolonomy.Topology.ComplexLinearLocalWinding KnotHolonomy.Topology.FourPuncturedPlaneSinglePoint

/-- Actual inverse normal circle at ANY of the smaller radii, not an opaque chosen radius. -/
def capSmallCutNormalCircleMap (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ capCutDiskRadius m j) : C(Circle, NonzeroComplex) :=
  derivativeCircleMap (complexNormalCoordinates m j) (complexNormalDifferential m j)
    (complexNormalDifferential_det_ne_zero m j) (windingDiskRadius m j) r hr
    (lt_trans (lt_of_le_of_lt hmax (capCutDiskRadius_lt_winding m j)) (windingRadius_lt_disk m j))
    (complexNormalCoordinates_continuousOn m j) (windingDiskRadius_error m j)

def capSmallCutNormalDirectionMap (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ capCutDiskRadius m j) : C(Circle, Circle) :=
  basedDirectionMap (capSmallCutNormalCircleMap m j r hr hmax)

def capSmallCutNormalWindingClass (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ capCutDiskRadius m j) : FundamentalGroup Circle 1 :=
  FundamentalGroup.mapOfEq (capSmallCutNormalDirectionMap m j r hr hmax)
    (basedDirectionMap_one _) positiveClass

/-- Actual derivative-error homotopies give the existing [+,-,+,-] sign at EVERY small radius. -/
theorem capSmallCutNormalWindingClass_eq (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ capCutDiskRadius m j) :
    capSmallCutNormalWindingClass m j r hr hmax = positiveClass ^ cutExponent j := by
  have hp (k : Fin 4) (hk : k = 0 ∨ k = 2) (hrk : r ≤ capCutDiskRadius m k) :
      capSmallCutNormalWindingClass m k r hr hrk = positiveClass := by
    have hJ : 0 < (realMatrix (complexNormalDifferential m k)).det := by
      rw [complexNormalDifferential_det_pos_iff]
      rcases hk with rfl | rfl <;> norm_num [cutDirection]
    exact positive_derivative_circle_winding (complexNormalCoordinates m k) (complexNormalDifferential m k)
      hJ (windingDiskRadius m k) r hr
      (lt_trans (lt_of_le_of_lt hrk (capCutDiskRadius_lt_winding m k)) (windingRadius_lt_disk m k))
      (complexNormalCoordinates_continuousOn m k) (windingDiskRadius_error m k)
  have hn (k : Fin 4) (hk : k = 1 ∨ k = 3) (hrk : r ≤ capCutDiskRadius m k) :
      capSmallCutNormalWindingClass m k r hr hrk = positiveClass⁻¹ := by
    have hJ : (realMatrix (complexNormalDifferential m k)).det < 0 := by
      rw [complexNormalDifferential_det_neg_iff]
      rcases hk with rfl | rfl <;> norm_num [cutDirection]
    exact negative_derivative_circle_winding (complexNormalCoordinates m k) (complexNormalDifferential m k)
      hJ (windingDiskRadius m k) r hr
      (lt_trans (lt_of_le_of_lt hrk (capCutDiskRadius_lt_winding m k)) (windingRadius_lt_disk m k))
      (complexNormalCoordinates_continuousOn m k) (windingDiskRadius_error m k)
  fin_cases j
  · simpa [cutExponent] using hp 0 (Or.inl rfl) hmax
  · simpa [cutExponent] using hn 1 (Or.inl rfl) hmax
  · simpa [cutExponent] using hp 2 (Or.inr rfl) hmax
  · simpa [cutExponent] using hn 3 (Or.inr rfl) hmax

private def circlePhaseMultiplyMap (ζ : Circle) : C(Circle, Circle) :=
  ⟨fun z => ζ * z, continuous_const.mul continuous_id⟩

/-- An actual phase-rotation homotopy of ANY nonzero circle map, retaining its base trace. -/
private def nonzeroCirclePhaseHomotopy (f : C(Circle, NonzeroComplex)) (ζ : Circle) :
    f.Homotopy (f.comp (circlePhaseMultiplyMap ζ)) where
  toFun q := f (Circle.path 1 ζ q.1 * q.2)
  continuous_toFun := f.continuous.comp
    (((Circle.path 1 ζ).continuous.comp continuous_fst).mul continuous_snd)
  map_zero_left z := by simp only [Path.source, one_mul]
  map_one_left z := by simp only [Path.target]; rfl

/-- The literal odd starting phase does NOT change the actual signed winding:
this equality comes from the constructed phase homotopy, not an orientation-to-pi1 shortcut. -/
theorem capSmallCutNormalPhaseWinding_eq (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ capCutDiskRadius m j) (ζ : Circle) :
    FundamentalGroup.mapOfEq
      (basedDirectionMap ((capSmallCutNormalCircleMap m j r hr hmax).comp (circlePhaseMultiplyMap ζ)))
      (basedDirectionMap_one _) positiveClass = positiveClass ^ cutExponent j := by
  have hh := basedDirectionHom_homotopy_eq
    (nonzeroCirclePhaseHomotopy (capSmallCutNormalCircleMap m j r hr hmax) ζ)
  exact (DFunLike.congr_fun hh positiveClass).symm.trans (capSmallCutNormalWindingClass_eq m j r hr hmax)

theorem capGeometryRadiusBound_le_cut (m : ℕ) (j : Fin 4) :
    capGeometryRadiusBound m j ≤ cutAccessRadiusBound m :=
  (capGeometryRadiusBound_le_reference m j).trans (min_le_left _ _)

theorem capGeometryRadiusBound_le_trace (m : ℕ) (j : Fin 4) :
    capGeometryRadiusBound m j ≤ parallelRadiusBound m :=
  (capGeometryRadiusBound_le_cut m j).trans (cutAccessRadiusBound_le_trace m)

theorem capGeometryRadiusBound_le_factor (m : ℕ) (j : Fin 4) :
    capGeometryRadiusBound m j ≤ capRawFactorRadius m j :=
  (capGeometryRadiusBound_le_reference m j).trans (min_le_right _ _)

/-- Continuous actual raw inverse-window family for every allowed positive delta. -/
def capRawWindowMap (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) : C(unitInterval, ↥(capTubeWindow m j)) where
  toFun u := ⟨capRawSphereParameters m j (u, δ),
    (capComparisonRadius_support m j u δ
      (by simpa [abs_of_pos hδ] using hmax.trans (capGeometryRadiusBound_le_comparison m j))).1⟩
  continuous_toFun := ((capRawSphereParameters m j).continuous.comp
    (continuous_id.prodMk continuous_const)).subtype_mk _

def capReferenceWindowMap (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) : C(unitInterval, ↥(capTubeWindow m j)) where
  toFun u := ⟨capReferenceSphereParameters m j (u, δ),
    (capComparisonRadius_support m j u δ
      (by simpa [abs_of_pos hδ] using hmax.trans (capGeometryRadiusBound_le_comparison m j))).2⟩
  continuous_toFun := ((capReferenceSphereParameters m j).continuous.comp
    (continuous_id.prodMk continuous_const)).subtype_mk _

theorem capRawWindowMap_not_knot (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) (u : unitInterval) :
    (capRawWindowMap m j δ hδ hmax u).1 ∉ range (positiveRepresentative m) := by
  have hk := (parallelComplementMap m δ hδ (hmax.trans (capGeometryRadiusBound_le_trace m j))
    (capSourcePath m j u)).property
  change (parallelComplementMap m δ hδ (hmax.trans (capGeometryRadiusBound_le_trace m j))
    (capSourcePath m j u) : SphereChart.S3) ∉ range (positiveRepresentative m) at hk
  rw [parallelComplementMap_literal] at hk
  change positiveParallel m δ (capSourcePath m j u) ∉ range (positiveRepresentative m)
  exact hk

theorem capReferenceWindowMap_not_knot (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) (u : unitInterval) :
    (capReferenceWindowMap m j δ hδ hmax u).1 ∉ range (positiveRepresentative m) := by
  rintro ⟨s, hs⟩
  apply capReferencePoint_not_knot m j δ u hδ
    (hmax.trans (capGeometryRadiusBound_le_cut m j))
    (hmax.trans (capGeometryRadiusBound_le_factor m j))
  refine ⟨s, ?_⟩
  exact OrientedSphereChart.embedding.isEmbedding.injective hs

/-- ACTUAL raw cap lifted into the SAME proper-clock punctured product. -/
def capRawLocalCoordinates (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) : C(unitInterval, CapLocalProduct m j) where
  toFun u :=
    ((capWindowCoordinates m j (capRawWindowMap m j δ hδ hmax u)).1,
      ⟨(capWindowCoordinates m j (capRawWindowMap m j δ hδ hmax u)).2,
        capWindowCoordinates_normal_ne_zero m j _ (capRawWindowMap_not_knot m j δ hδ hmax u),
        (capWindowCoordinates_norm_lt m j _).le⟩)
  continuous_toFun :=
    (continuous_fst.comp ((capWindowCoordinates m j).continuous.comp
      (capRawWindowMap m j δ hδ hmax).continuous)).prodMk
      ((continuous_snd.comp ((capWindowCoordinates m j).continuous.comp
        (capRawWindowMap m j δ hδ hmax).continuous)).subtype_mk _)

/-- ACTUAL reference cap lifted into the SAME product, using proved reference avoidance. -/
def capReferenceLocalCoordinates (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) : C(unitInterval, CapLocalProduct m j) where
  toFun u :=
    ((capWindowCoordinates m j (capReferenceWindowMap m j δ hδ hmax u)).1,
      ⟨(capWindowCoordinates m j (capReferenceWindowMap m j δ hδ hmax u)).2,
        capWindowCoordinates_normal_ne_zero m j _ (capReferenceWindowMap_not_knot m j δ hδ hmax u),
        (capWindowCoordinates_norm_lt m j _).le⟩)
  continuous_toFun :=
    (continuous_fst.comp ((capWindowCoordinates m j).continuous.comp
      (capReferenceWindowMap m j δ hδ hmax).continuous)).prodMk
      ((continuous_snd.comp ((capWindowCoordinates m j).continuous.comp
        (capReferenceWindowMap m j δ hδ hmax).continuous)).subtype_mk _)

/-- The actual two moving-basepoint families have the SAME literal cut-start point. -/
theorem capReferenceLocalCoordinates_source (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) :
    capReferenceLocalCoordinates m j δ hδ hmax 0 = capRawLocalCoordinates m j δ hδ hmax 0 := by
  have hy : capReferenceWindowMap m j δ hδ hmax 0 = capRawWindowMap m j δ hδ hmax 0 := by
    apply Subtype.ext
    change OrientedSphereChart.embedding (capReferencePoint m j δ 0) = positiveParallel m δ (capSourcePath m j 0)
    rw [capReferencePoint_source m j δ hδ (hmax.trans (capGeometryRadiusBound_le_cut m j)), Path.source]
    rfl
  have hc := congrArg (capWindowCoordinates m j) hy
  apply Prod.ext
  · change (capWindowCoordinates m j (capReferenceWindowMap m j δ hδ hmax 0)).1 =
      (capWindowCoordinates m j (capRawWindowMap m j δ hδ hmax 0)).1
    exact congrArg Prod.fst hc
  · apply Subtype.ext
    change (capWindowCoordinates m j (capReferenceWindowMap m j δ hδ hmax 0)).2 =
      (capWindowCoordinates m j (capRawWindowMap m j δ hδ hmax 0)).2
    exact congrArg Prod.snd hc

theorem capReferenceLocalCoordinates_target (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) :
    capReferenceLocalCoordinates m j δ hδ hmax 1 = capRawLocalCoordinates m j δ hδ hmax 1 := by
  have hy : capReferenceWindowMap m j δ hδ hmax 1 = capRawWindowMap m j δ hδ hmax 1 := by
    apply Subtype.ext
    change OrientedSphereChart.embedding (capReferencePoint m j δ 1) = positiveParallel m δ (capSourcePath m j 1)
    rw [capReferencePoint_target m j δ hδ (hmax.trans (capGeometryRadiusBound_le_cut m j)), Path.target]
    rfl
  have hc := congrArg (capWindowCoordinates m j) hy
  apply Prod.ext
  · change (capWindowCoordinates m j (capReferenceWindowMap m j δ hδ hmax 1)).1 =
      (capWindowCoordinates m j (capRawWindowMap m j δ hδ hmax 1)).1
    exact congrArg Prod.fst hc
  · apply Subtype.ext
    change (capWindowCoordinates m j (capReferenceWindowMap m j δ hδ hmax 1)).2 =
      (capWindowCoordinates m j (capRawWindowMap m j δ hδ hmax 1)).2
    exact congrArg Prod.snd hc

def capRawLocalPath (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) :
    Path (capRawLocalCoordinates m j δ hδ hmax 0) (capRawLocalCoordinates m j δ hδ hmax 1) where
  toFun := capRawLocalCoordinates m j δ hδ hmax
  continuous_toFun := (capRawLocalCoordinates m j δ hδ hmax).continuous
  source' := rfl
  target' := rfl

def capReferenceLocalPath (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) :
    Path (capRawLocalCoordinates m j δ hδ hmax 0) (capRawLocalCoordinates m j δ hδ hmax 1) where
  toFun := capReferenceLocalCoordinates m j δ hδ hmax
  continuous_toFun := (capReferenceLocalCoordinates m j δ hδ hmax).continuous
  source' := capReferenceLocalCoordinates_source m j δ hδ hmax
  target' := capReferenceLocalCoordinates_target m j δ hδ hmax

/-- The actual difference LOOP of the original raw/reference paths, not a supplied local-loop field. -/
def capDifferenceLocalLoop (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) :
    Path (capRawLocalCoordinates m j δ hδ hmax 0) (capRawLocalCoordinates m j δ hδ hmax 0) :=
  (capRawLocalPath m j δ hδ hmax).trans (capReferenceLocalPath m j δ hδ hmax).symm

def capDifferenceLocalClass (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) :
    FundamentalGroup (CapLocalProduct m j) (capRawLocalCoordinates m j δ hδ hmax 0) :=
  FundamentalGroup.fromPath ⟦capDifferenceLocalLoop m j δ hδ hmax⟧

/-- Literal actual raw coordinates are recovered by the existing tube/positive-chart inverse laws. -/
theorem capRawLocalCoordinates_spatial (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) (u : unitInterval) :
    capLocalSpatialMap m j (capRawLocalCoordinates m j δ hδ hmax u) =
      diagramParallelMap m δ hδ (hmax.trans (capGeometryRadiusBound_le_trace m j)) (capSourcePath m j u) := by
  apply Subtype.ext
  apply OrientedSphereChart.embedding.isEmbedding.injective
  change OrientedSphereChart.embedding (capLocalSpaceMap m j (capRawLocalCoordinates m j δ hδ hmax u)) =
    OrientedSphereChart.embedding (rawParallel m δ (capSourcePath m j u))
  rw [capLocalSpaceMap_chart]
  change capTubeParameters m j (capWindowCoordinates m j (capRawWindowMap m j δ hδ hmax u)) = _
  rw [capWindowCoordinates_map]
  rfl

theorem capReferenceLocalCoordinates_spatial (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) (u : unitInterval) :
    (capLocalSpatialMap m j (capReferenceLocalCoordinates m j δ hδ hmax u) : Space) =
      capReferencePoint m j δ u := by
  apply OrientedSphereChart.embedding.isEmbedding.injective
  change OrientedSphereChart.embedding (capLocalSpaceMap m j (capReferenceLocalCoordinates m j δ hδ hmax u)) =
    OrientedSphereChart.embedding (capReferencePoint m j δ u)
  rw [capLocalSpaceMap_chart]
  change capTubeParameters m j (capWindowCoordinates m j (capReferenceWindowMap m j δ hδ hmax u)) = _
  rw [capWindowCoordinates_map]
  rfl

private def capLocalClockPoint (m : ℕ) (j : Fin 4) (x : CapLocalProduct m j) : CapLocalProduct m j :=
  (⟨capStartClock m j, capStartClock_mem m j⟩, x.2)

/-- FIRST shrink only the actual proper clock, keeping the ORIGINAL nonzero normal unchanged. -/
private def capLocalClockPath (m : ℕ) (j : Fin 4) (x : CapLocalProduct m j) :
    Path x (capLocalClockPoint m j x) where
  toFun t := (⟨(1 - (t : ℝ)) * (x.1 : ℝ) + (t : ℝ) * capStartClock m j, by
    have hx := x.1.property
    have hk := capStartClock_mem m j
    have ht0 := t.property.1
    have ht1 := t.property.2
    constructor <;> nlinarith [mul_nonneg ht0 (sub_nonneg.mpr hk.1),
      mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hx.1),
      mul_nonneg ht0 (sub_nonneg.mpr hk.2), mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hx.2)]⟩, x.2)
  continuous_toFun :=
    ((((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)).subtype_mk _).prodMk continuous_const
  source' := by apply Prod.ext <;> first | rfl | apply Subtype.ext; simp
  target' := by apply Prod.ext <;> first | rfl | apply Subtype.ext; simp [capLocalClockPoint]

/-- Literal local access: fixed-normal clock stage, then actual radial evalAt trace,
then the actual section phase path. No frozen nonlocal prefix is contracted here. -/
def capLocalAccessToNormal (m : ℕ) (j : Fin 4) (x : CapLocalProduct m j) :
    Path x (capLocalNormalPoint m j) :=
  (capLocalClockPath m j x).trans
    (((clockNormalDeformation (capClockLeft m j) (capClockRight m j) (capTubeRadius m j)
      (capStartClock m j) (capStartClock_mem m j) (capTubeRadius_pos m j)).evalAt
        (capLocalClockPoint m j x)).trans
          ((Circle.path (clockNormalAngle (capClockLeft m j) (capClockRight m j) (capTubeRadius m j) x) 1).map
            (capLocalNormalCircle m j).continuous))

/-- A TRUE integer of the actual local based loop, in the actual positive normal coordinate. -/
private def capLocalWinding (m : ℕ) (j : Fin 4) (x : CapLocalProduct m j)
    (g : FundamentalGroup (CapLocalProduct m j) x) : ℤ :=
  Multiplicative.toAdd (circlePi1EquivInt (capLocalPi1EquivCircle m j
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (capLocalAccessToNormal m j x) g)))

private theorem capLocalWinding_normalization (m : ℕ) (j : Fin 4) (x : CapLocalProduct m j)
    (g : FundamentalGroup (CapLocalProduct m j) x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (capLocalAccessToNormal m j x) g =
      capLocalNormalClass m j ^ capLocalWinding m j x g := by
  apply (capLocalPi1EquivCircle m j).injective
  apply circlePi1EquivInt.injective
  rw [map_zpow, map_zpow, capLocalPi1EquivCircle_normal, positive_generator_normalization,
    ← ofAdd_zsmul]
  simp only [capLocalWinding, Int.zsmul_eq_mul, mul_one, ofAdd_toAdd]

/-- The per-cap exponent is DEFINED from the actual raw/reference difference loop.
It is not a field asserting a desired meridian or word identity. -/
def capNormalInteger (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) : ℤ :=
  capLocalWinding m j (capRawLocalCoordinates m j δ hδ hmax 0) (capDifferenceLocalClass m j δ hδ hmax)

/-- Actual local normal-power classification with its explicit based access trace. -/
theorem capDifferenceLocalClass_normalization (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath
      (capLocalAccessToNormal m j (capRawLocalCoordinates m j δ hδ hmax 0))
      (capDifferenceLocalClass m j δ hδ hmax) =
        capLocalNormalClass m j ^ capNormalInteger m j δ hδ hmax :=
  capLocalWinding_normalization m j _ _

/-- Literal small planar circle in the ACTUAL same cap window, including its signed start phase. -/
def capCutCircleWindowMap (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ capCutDiskRadius m j) (ζ : Circle) : C(Circle, ↥(capTubeWindow m j)) where
  toFun z := ⟨cutDiskComplex m j (r • ((ζ * z : Circle) : ℂ)), capCutDiskRadius_support m j _ (by
    simpa only [norm_smul, Circle.norm_coe, Real.norm_eq_abs, abs_of_pos hr, mul_one] using hmax)⟩
  continuous_toFun := by
    have hz : Continuous (fun z : Circle => ζ * z) := continuous_const.mul continuous_id
    have hc : Continuous (fun z : Circle => (r : ℝ) • ((ζ * z : Circle) : ℂ)) :=
      (continuous_const : Continuous (fun _ : Circle => (r : ℝ))).smul (continuous_subtype_val.comp hz)
    exact ((cutDiskComplex_continuous m j).comp hc).subtype_mk _

def capCutLocalCircleMap (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ capCutDiskRadius m j) (ζ : Circle) : C(Circle, CapLocalProduct m j) where
  toFun z :=
    ((capWindowCoordinates m j (capCutCircleWindowMap m j r hr hmax ζ z)).1,
      ⟨(capWindowCoordinates m j (capCutCircleWindowMap m j r hr hmax ζ z)).2, by
        change inverseNormalCoordinates m j (r • ((ζ * z : Circle) : ℂ)) ≠ 0
        exact inverseNormalCoordinates_circle_ne_zero m j r hr
          (hmax.trans ((capCutDiskRadius_lt_winding m j).le.trans (windingRadius_le_quarter m j)))
          (lt_of_le_of_lt hmax (capCutDiskRadius_lt_tube m j)) (ζ * z),
        (capWindowCoordinates_norm_lt m j _).le⟩)
  continuous_toFun :=
    (continuous_fst.comp ((capWindowCoordinates m j).continuous.comp
      (capCutCircleWindowMap m j r hr hmax ζ).continuous)).prodMk
      ((continuous_snd.comp ((capWindowCoordinates m j).continuous.comp
        (capCutCircleWindowMap m j r hr hmax ζ).continuous)).subtype_mk _)

/-- Actual existing inverse-normal direction agrees literally with the same local product's polar angle. -/
theorem capCutLocalCircleMap_angle (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ capCutDiskRadius m j) (ζ z : Circle) :
    clockNormalAngle (capClockLeft m j) (capClockRight m j) (capTubeRadius m j)
      (capCutLocalCircleMap m j r hr hmax ζ z) =
        unitDirection (capSmallCutNormalCircleMap m j r hr hmax (ζ * z)) := by
  apply Circle.ext
  rw [unitDirection_coe]
  change Complex.orthonormalBasisOneI.repr.symm
    (‖inverseNormalCoordinates m j (r • ((ζ * z : Circle) : ℂ))‖⁻¹ •
      inverseNormalCoordinates m j (r • ((ζ * z : Circle) : ℂ))) =
    ‖Complex.orthonormalBasisOneI.repr.symm
      (inverseNormalCoordinates m j (r • ((ζ * z : Circle) : ℂ)))‖⁻¹ •
      Complex.orthonormalBasisOneI.repr.symm
        (inverseNormalCoordinates m j (r • ((ζ * z : Circle) : ℂ)))
  rw [Complex.orthonormalBasisOneI.repr.symm.norm_map, map_smul]

private def capLocalClockMap (m : ℕ) (j : Fin 4) : C(CapLocalProduct m j, CapLocalProduct m j) :=
  ⟨capLocalClockPoint m j, continuous_const.prodMk continuous_snd⟩

/-- Joint actual clock contraction: ORIGINAL normals remain nonzero and unchanged at every time. -/
private def capLocalClockHomotopy (m : ℕ) (j : Fin 4) :
    (ContinuousMap.id (CapLocalProduct m j)).Homotopy (capLocalClockMap m j) where
  toFun q := capLocalClockPath m j q.2 q.1
  continuous_toFun := by
    have hc : Continuous (fun q : unitInterval × CapLocalProduct m j =>
        (1 - (q.1 : ℝ)) * (q.2.1 : ℝ) + (q.1 : ℝ) * capStartClock m j) :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
    exact (hc.subtype_mk _).prodMk (continuous_snd.comp continuous_snd)
  map_zero_left x := by exact (capLocalClockPath m j x).source
  map_one_left x := by exact (capLocalClockPath m j x).target

private def capCutLocalClockMap (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ capCutDiskRadius m j) (ζ : Circle) : C(Circle, CapLocalProduct m j) :=
  (capLocalClockMap m j).comp (capCutLocalCircleMap m j r hr hmax ζ)

private def capCutLocalAngleMap (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ capCutDiskRadius m j) (ζ : Circle) : C(Circle, Circle) :=
  (clockNormalAngle (capClockLeft m j) (capClockRight m j) (capTubeRadius m j)).comp
    (capCutLocalCircleMap m j r hr hmax ζ)

private def capCutLocalSectionMap (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ capCutDiskRadius m j) (ζ : Circle) : C(Circle, CapLocalProduct m j) :=
  (capLocalNormalCircle m j).comp (capCutLocalAngleMap m j r hr hmax ζ)

private def capCutLocalNormalizedMap (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ capCutDiskRadius m j) (ζ : Circle) : C(Circle, CapLocalProduct m j) :=
  (capLocalNormalCircle m j).comp
    (basedDirectionMap ((capSmallCutNormalCircleMap m j r hr hmax).comp (circlePhaseMultiplyMap ζ)))

private def capCutLocalClockHomotopy (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ capCutDiskRadius m j) (ζ : Circle) :
    (capCutLocalCircleMap m j r hr hmax ζ).Homotopy (capCutLocalClockMap m j r hr hmax ζ) where
  toFun q := capLocalClockHomotopy m j (q.1, capCutLocalCircleMap m j r hr hmax ζ q.2)
  continuous_toFun := (capLocalClockHomotopy m j).continuous.comp
    (continuous_fst.prodMk ((capCutLocalCircleMap m j r hr hmax ζ).continuous.comp continuous_snd))
  map_zero_left z := (capLocalClockHomotopy m j).map_zero_left (capCutLocalCircleMap m j r hr hmax ζ z)
  map_one_left z := (capLocalClockHomotopy m j).map_one_left (capCutLocalCircleMap m j r hr hmax ζ z)

private def capCutLocalRadialHomotopy (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ capCutDiskRadius m j) (ζ : Circle) :
    (capCutLocalClockMap m j r hr hmax ζ).Homotopy (capCutLocalSectionMap m j r hr hmax ζ) where
  toFun q := clockNormalDeformation (capClockLeft m j) (capClockRight m j) (capTubeRadius m j)
    (capStartClock m j) (capStartClock_mem m j) (capTubeRadius_pos m j)
      (q.1, capCutLocalClockMap m j r hr hmax ζ q.2)
  continuous_toFun := (clockNormalDeformation _ _ _ _ (capStartClock_mem m j)
    (capTubeRadius_pos m j)).continuous.comp
      (continuous_fst.prodMk ((capCutLocalClockMap m j r hr hmax ζ).continuous.comp continuous_snd))
  map_zero_left z := (clockNormalDeformation _ _ _ _ (capStartClock_mem m j)
    (capTubeRadius_pos m j)).map_zero_left (capCutLocalClockMap m j r hr hmax ζ z)
  map_one_left z := (clockNormalDeformation _ _ _ _ (capStartClock_mem m j)
    (capTubeRadius_pos m j)).map_one_left (capCutLocalClockMap m j r hr hmax ζ z)

/-- Literal local phase homotopy; only a single actual endpoint phase is used, no global arg choice. -/
private def capCutLocalPhaseHomotopy (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ capCutDiskRadius m j) (ζ : Circle) :
    (capCutLocalSectionMap m j r hr hmax ζ).Homotopy (capCutLocalNormalizedMap m j r hr hmax ζ) where
  toFun q := capLocalNormalCircle m j
    (capCutLocalAngleMap m j r hr hmax ζ q.2 *
      Circle.path (capCutLocalAngleMap m j r hr hmax ζ 1) 1 q.1 *
        (capCutLocalAngleMap m j r hr hmax ζ 1)⁻¹)
  continuous_toFun := (capLocalNormalCircle m j).continuous.comp
    ((((capCutLocalAngleMap m j r hr hmax ζ).continuous.comp continuous_snd).mul
      ((Circle.path (capCutLocalAngleMap m j r hr hmax ζ 1) 1).continuous.comp continuous_fst)).mul
        continuous_const)
  map_zero_left z := by
    simp only [Path.source, mul_inv_cancel_right]
    rfl
  map_one_left z := by
    simp only [Path.target, mul_one]
    rw [show capCutLocalAngleMap m j r hr hmax ζ z =
      unitDirection (capSmallCutNormalCircleMap m j r hr hmax (ζ * z)) from
        capCutLocalCircleMap_angle m j r hr hmax ζ z,
      show capCutLocalAngleMap m j r hr hmax ζ 1 =
        unitDirection (capSmallCutNormalCircleMap m j r hr hmax (ζ * 1)) from
          capCutLocalCircleMap_angle m j r hr hmax ζ 1]
    rfl

/-- Actual local circle comparison keeps every point in SAME proper-source-arc punctured disk. -/
private def capCutLocalHomotopy (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ capCutDiskRadius m j) (ζ : Circle) :
    (capCutLocalCircleMap m j r hr hmax ζ).Homotopy (capCutLocalNormalizedMap m j r hr hmax ζ) :=
  (capCutLocalClockHomotopy m j r hr hmax ζ).trans
    ((capCutLocalRadialHomotopy m j r hr hmax ζ).trans (capCutLocalPhaseHomotopy m j r hr hmax ζ))

private theorem capCutLocalNormalizedMap_one (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ capCutDiskRadius m j) (ζ : Circle) :
    capCutLocalNormalizedMap m j r hr hmax ζ 1 = capLocalNormalPoint m j := by
  change capLocalNormalCircle m j (basedDirectionMap _ 1) = capLocalNormalCircle m j 1
  rw [basedDirectionMap_one]

/-- Literal complete actual evalAt trace to the canonical local normal basepoint. -/
private def capCutLocalTrace (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ capCutDiskRadius m j) (ζ : Circle) :
    Path (capCutLocalCircleMap m j r hr hmax ζ 1) (capLocalNormalPoint m j) :=
  ((capCutLocalHomotopy m j r hr hmax ζ).evalAt 1).cast rfl
    (capCutLocalNormalizedMap_one m j r hr hmax ζ).symm

/- ACTUAL transported small planar loop is the positive local normal generator with its computed sign. -/
set_option backward.isDefEq.respectTransparency false in
private theorem capCutLocalTrace_normalization (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ capCutDiskRadius m j) (ζ : Circle) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (capCutLocalTrace m j r hr hmax ζ)
      (FundamentalGroup.mapOfEq (capCutLocalCircleMap m j r hr hmax ζ) rfl positiveClass) =
        capLocalNormalClass m j ^ cutExponent j := by
  have htarget := capCutLocalNormalizedMap_one m j r hr hmax ζ
  have hh := basedHomotopyTransportOfEq (capCutLocalHomotopy m j r hr hmax ζ)
    (1 : Circle) (show capCutLocalCircleMap m j r hr hmax ζ 1 = capCutLocalCircleMap m j r hr hmax ζ 1 from rfl) htarget positiveClass
  have hm := word_mapOfEq_comp
    (basedDirectionMap ((capSmallCutNormalCircleMap m j r hr hmax).comp (circlePhaseMultiplyMap ζ)))
    (capLocalNormalCircle m j) (basedDirectionMap_one _) rfl positiveClass
  rw [capSmallCutNormalPhaseWinding_eq, map_zpow] at hm
  have hn : FundamentalGroup.mapOfEq (capLocalNormalCircle m j) rfl positiveClass = capLocalNormalClass m j := by
    rw [word_mapOfEq_rfl_apply]
    rfl
  rw [hn] at hm
  exact hh.trans hm

/-- Literal signed planar endpoint is the actual raw parallel endpoint at EVERY original cut. -/
theorem capSignedCutDisk_eq_parallel (m : ℕ) (j : Fin 4) (δ : ℝ) :
    cutDiskComplex m j (diagramCutRadius m δ • (cutEndpointPhase j : ℂ)) =
      positiveParallel m δ (cutSource m j) := by
  change OrientedSphereChart.embedding (cutDiskCoordinates m j
    ![(diagramCutRadius m δ • (cutEndpointPhase j : ℂ)).re,
      (diagramCutRadius m δ • (cutEndpointPhase j : ℂ)).im]) =
    OrientedSphereChart.embedding (rawParallel m δ (cutSource m j))
  apply congrArg OrientedSphereChart.embedding
  rw [cutDiskCoordinates_literal, rawParallel_cut]
  ext i
  fin_cases j <;> fin_cases i <;> simp [cutEndpointPhase, cutDirection]

def capSignedCutLocalCircleMap (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) : C(Circle, CapLocalProduct m j) :=
  capCutLocalCircleMap m j (diagramCutRadius m δ) (diagramCutRadius_pos m δ hδ)
    (capGeometryRadiusBound_cut_radius m j δ hδ hmax).2.le (cutEndpointPhase j)

/-- SAME actual inverse cut-start point; no moving-basepoint identification is an input. -/
theorem capSignedCutLocalCircleMap_base (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) :
    capSignedCutLocalCircleMap m j δ hδ hmax 1 = capRawLocalCoordinates m j δ hδ hmax 0 := by
  let hρ := (capGeometryRadiusBound_cut_radius m j δ hδ hmax).2.le
  have hy : capCutCircleWindowMap m j (diagramCutRadius m δ) (diagramCutRadius_pos m δ hδ)
      hρ (cutEndpointPhase j) 1 = capRawWindowMap m j δ hδ hmax 0 := by
    apply Subtype.ext
    change cutDiskComplex m j (diagramCutRadius m δ • ((cutEndpointPhase j * 1 : Circle) : ℂ)) =
      positiveParallel m δ (capSourcePath m j 0)
    rw [mul_one, Path.source]
    exact capSignedCutDisk_eq_parallel m j δ
  have hc := congrArg (capWindowCoordinates m j) hy
  apply Prod.ext
  · change (capWindowCoordinates m j (capCutCircleWindowMap m j (diagramCutRadius m δ)
      (diagramCutRadius_pos m δ hδ) hρ (cutEndpointPhase j) 1)).1 =
        (capWindowCoordinates m j (capRawWindowMap m j δ hδ hmax 0)).1
    exact congrArg Prod.fst hc
  · apply Subtype.ext
    change (capWindowCoordinates m j (capCutCircleWindowMap m j (diagramCutRadius m δ)
      (diagramCutRadius_pos m δ hδ) hρ (cutEndpointPhase j) 1)).2 =
        (capWindowCoordinates m j (capRawWindowMap m j δ hδ hmax 0)).2
    exact congrArg Prod.snd hc

/-- Actual small planar CCW loop, starting at the SIGNED raw cut endpoint. -/
def capSignedCutLocalLoop (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) :
    Path (capRawLocalCoordinates m j δ hδ hmax 0) (capRawLocalCoordinates m j δ hδ hmax 0) :=
  (positiveLoop.map (capSignedCutLocalCircleMap m j δ hδ hmax).continuous).cast
    (capSignedCutLocalCircleMap_base m j δ hδ hmax).symm
    (capSignedCutLocalCircleMap_base m j δ hδ hmax).symm

def capSignedCutLocalClass (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) :
    FundamentalGroup (CapLocalProduct m j) (capRawLocalCoordinates m j δ hδ hmax 0) :=
  FundamentalGroup.mapOfEq (capSignedCutLocalCircleMap m j δ hδ hmax)
    (capSignedCutLocalCircleMap_base m j δ hδ hmax) positiveClass

set_option backward.isDefEq.respectTransparency false in
/-- The based class is proved to be the class of the literal LOOP just constructed. -/
theorem capSignedCutLocalClass_loop (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) :
    capSignedCutLocalClass m j δ hδ hmax = FundamentalGroup.fromPath ⟦capSignedCutLocalLoop m j δ hδ hmax⟧ := by
  rw [capSignedCutLocalClass, FundamentalGroup.mapOfEq_apply]
  change ((Path.Homotopic.Quotient.mk positiveLoop).map (capSignedCutLocalCircleMap m j δ hδ hmax)).cast _ _ = _
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  rfl

/-- Entire actual clock/radial/phase endpoint trace, cast using the PROVED common raw endpoint. -/
def capSignedCutLocalTrace (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) :
    Path (capRawLocalCoordinates m j δ hδ hmax 0) (capLocalNormalPoint m j) :=
  ((capCutLocalHomotopy m j (diagramCutRadius m δ) (diagramCutRadius_pos m δ hδ)
    (capGeometryRadiusBound_cut_radius m j δ hδ hmax).2.le (cutEndpointPhase j)).evalAt 1).cast
      (capSignedCutLocalCircleMap_base m j δ hδ hmax).symm
      (capCutLocalNormalizedMap_one m j (diagramCutRadius m δ) (diagramCutRadius_pos m δ hδ)
        (capGeometryRadiusBound_cut_radius m j δ hδ hmax).2.le (cutEndpointPhase j)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Computed [+,-,+,-] generator WITH the literal actual based trace. -/
theorem capSignedCutLocalTrace_normalization (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (capSignedCutLocalTrace m j δ hδ hmax)
      (capSignedCutLocalClass m j δ hδ hmax) = capLocalNormalClass m j ^ cutExponent j := by
  let r := diagramCutRadius m δ
  let hr := diagramCutRadius_pos m δ hδ
  let hρ := (capGeometryRadiusBound_cut_radius m j δ hδ hmax).2.le
  let ζ := cutEndpointPhase j
  have htarget := capCutLocalNormalizedMap_one m j r hr hρ ζ
  have hh := basedHomotopyTransportOfEq (capCutLocalHomotopy m j r hr hρ ζ) (1 : Circle)
    (capSignedCutLocalCircleMap_base m j δ hδ hmax) htarget positiveClass
  have hm := word_mapOfEq_comp
    (basedDirectionMap ((capSmallCutNormalCircleMap m j r hr hρ).comp (circlePhaseMultiplyMap ζ)))
    (capLocalNormalCircle m j) (basedDirectionMap_one _) rfl positiveClass
  rw [capSmallCutNormalPhaseWinding_eq, map_zpow] at hm
  have hn : FundamentalGroup.mapOfEq (capLocalNormalCircle m j) rfl positiveClass = capLocalNormalClass m j := by
    rw [word_mapOfEq_rfl_apply]
    rfl
  rw [hn] at hm
  exact hh.trans hm

private theorem cap_two_trace_winding_compare (m : ℕ) (j : Fin 4) {x : CapLocalProduct m j}
    (d k : FundamentalGroup (CapLocalProduct m j) x)
    (p q : Path x (capLocalNormalPoint m j)) (e : ℤ)
    (hd : FundamentalGroup.fundamentalGroupMulEquivOfPath p d = capLocalNormalClass m j ^ e)
    (hk : FundamentalGroup.fundamentalGroupMulEquivOfPath q k = capLocalNormalClass m j ^ cutExponent j) :
    d = k ^ (cutExponent j * e) := by
  have hback := congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm hk
  simp only [MulEquiv.symm_apply_apply] at hback
  have hkp : FundamentalGroup.fundamentalGroupMulEquivOfPath p k = capLocalNormalClass m j ^ cutExponent j := by
    rw [hback, ← cap_two_trace_normal_power_transport m j p q (cutExponent j), MulEquiv.apply_symm_apply]
  apply (FundamentalGroup.fundamentalGroupMulEquivOfPath p).injective
  rw [hd, map_zpow, hkp, ← zpow_mul, ← mul_assoc, cutExponent_sq, one_mul]

/-- Actual raw/reference difference = signed planar cut-loop power.
Both intermediate winding equations and both local traces are supplied by the ACTUAL preceding constructions. -/
theorem capDifferenceLocalClass_eq_cut_power (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) :
    capDifferenceLocalClass m j δ hδ hmax =
      capSignedCutLocalClass m j δ hδ hmax ^ (cutExponent j * capNormalInteger m j δ hδ hmax) :=
  cap_two_trace_winding_compare m j _ _
    (capLocalAccessToNormal m j (capRawLocalCoordinates m j δ hδ hmax 0))
    (capSignedCutLocalTrace m j δ hδ hmax) (capNormalInteger m j δ hδ hmax)
    (capDifferenceLocalClass_normalization m j δ hδ hmax)
    (capSignedCutLocalTrace_normalization m j δ hδ hmax)

/-- Actual local planar circle recovers the literal existing planar cut inclusion. -/
theorem capCutLocalCircleMap_spatial (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ capCutDiskRadius m j) (ζ z : Circle) :
    capLocalSpatialMap m j (capCutLocalCircleMap m j r hr hmax ζ z) =
      planeSpatialMap m (circleAtRadius j r hr
        (hmax.trans ((capCutDiskRadius_lt_winding m j).le.trans (windingRadius_le_quarter m j))) (ζ * z)) := by
  apply Subtype.ext
  apply OrientedSphereChart.embedding.isEmbedding.injective
  change OrientedSphereChart.embedding (capLocalSpaceMap m j (capCutLocalCircleMap m j r hr hmax ζ z)) = _
  rw [capLocalSpaceMap_chart]
  change capTubeParameters m j (capWindowCoordinates m j (capCutCircleWindowMap m j r hr hmax ζ z)) = _
  rw [capWindowCoordinates_map]
  exact cutDiskComplex_on_circle m j r hr
    (hmax.trans ((capCutDiskRadius_lt_winding m j).le.trans (windingRadius_le_quarter m j))) (ζ * z)

open DoubleTwistOverlapRetraction (Plane PuncturedPlane)

private theorem word_homotopy_evalAt_trans {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g h : C(X, Y)} (H : f.Homotopy g) (K : g.Homotopy h) (x : X) :
    (H.trans K).evalAt x = (H.evalAt x).trans (K.evalAt x) := by
  apply Path.ext
  funext t
  change (if (t : ℝ) ≤ 1 / 2 then H.extend (2 * t) x else K.extend (2 * t - 1) x) =
    (if (t : ℝ) ≤ 1 / 2 then (H.evalAt x).extend (2 * t) else (K.evalAt x).extend (2 * t - 1))
  simp only [ContinuousMap.Homotopy.pathExtend_evalAt]

/-- The literal second radial stage as a WHOLE circle homotopy, retaining its original endpoint trace. -/
def capSmallPlanarRadialHomotopy (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (j : Fin 4) :
    (circleAtRadiusMap j (windingRadius m j) (windingRadius_pos m j) (windingRadius_le_quarter m j)).Homotopy
      (circleAtRadiusMap j (diagramCutRadius m δ) (diagramCutRadius_pos m δ hδ)
        (cutAccessRadiusBound_cut_le_quarter m δ hδ hmax j)) where
  toFun q := circleAtRadius j (cutSmallRadialRadius m δ j q.1)
    (cutSmallRadialRadius_pos m δ hδ j q.1)
    ((cutSmallRadialRadius_le_winding m δ hδ hmax j q.1).trans (windingRadius_le_quarter m j)) q.2
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro a
    fin_cases a <;> simp [cutSmallRadialRadius] <;> fun_prop
  map_zero_left z := by apply Subtype.ext; simp [circleAtRadius, circleAtRadiusMap, cutSmallRadialRadius]
  map_one_left z := by apply Subtype.ext; simp [circleAtRadius, circleAtRadiusMap, cutSmallRadialRadius]

theorem capSmallPlanarRadialHomotopy_trace (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (j : Fin 4) :
    (capSmallPlanarRadialHomotopy m δ hδ hmax j).evalAt 1 = cutSmallRadialPath m δ hδ hmax j := by
  apply Path.ext
  funext t
  rfl

/-- Actual signed small cut-circle map in the ORIGINAL punctured plane. -/
def capPlanarSignedCircleMap (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (j : Fin 4) : C(Circle, PuncturedPlane) :=
  (circleAtRadiusMap j (diagramCutRadius m δ) (diagramCutRadius_pos m δ hδ)
    (cutAccessRadiusBound_cut_le_quarter m δ hδ hmax j)).comp (circlePhaseMultiplyMap (cutEndpointPhase j))

/-- The third stage is the ACTUAL upper-half-circle phase, not a based-class input. -/
def capPlanarPhaseHomotopy (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (j : Fin 4) :
    (circleAtRadiusMap j (diagramCutRadius m δ) (diagramCutRadius_pos m δ hδ)
      (cutAccessRadiusBound_cut_le_quarter m δ hδ hmax j)).Homotopy
        (capPlanarSignedCircleMap m δ hδ hmax j) where
  toFun q := circleAtRadius j (diagramCutRadius m δ) (diagramCutRadius_pos m δ hδ)
    (cutAccessRadiusBound_cut_le_quarter m δ hδ hmax j) (cutPhasePath j q.1 * q.2)
  continuous_toFun := (circleAtRadius_continuous j (diagramCutRadius m δ)
    (diagramCutRadius_pos m δ hδ) (cutAccessRadiusBound_cut_le_quarter m δ hδ hmax j)).comp
      (((cutPhasePath j).continuous.comp continuous_fst).mul continuous_snd)
  map_zero_left z := by simp only [Path.source, one_mul]; rfl
  map_one_left z := by simp only [Path.target]; rfl

/-- Original quarter→winding→actual radius→signed phase homotopy, preserving the frozen prefix. -/
def capOriginalPlanarCircleHomotopy (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (j : Fin 4) :
    (circleAroundMap j).Homotopy (capPlanarSignedCircleMap m δ hδ hmax j) :=
  (circleShrinkingHomotopy j (windingRadius m j) (windingRadius_pos m j) (windingRadius_le_quarter m j)).trans
    ((capSmallPlanarRadialHomotopy m δ hδ hmax j).trans (capPlanarPhaseHomotopy m δ hδ hmax j))

private theorem word_path_trans_height {a b c : PuncturedPlane} (p : Path a b) (q : Path b c)
    (hp : ∀ t, 0 ≤ (p t).val 1) (hq : ∀ t, 0 ≤ (q t).val 1) :
    ∀ t, 0 ≤ (p.trans q t).val 1 := by
  intro t
  rw [Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

theorem cutPlaneAccess_height_nonneg (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (j : Fin 4) (t : unitInterval) :
    0 ≤ (cutPlaneAccess m δ hδ hmax j t).val 1 := by
  have hbase : ∀ u : unitInterval, 0 ≤ (baseWhisker j u).val 1 := by
    apply word_path_trans_height
    · intro u; simp [upperWhisker]
    · intro u; simp [downWhisker]; exact u.property.2
  have hradial : ∀ u : unitInterval, 0 ≤ (radialAccess j (windingRadius m j)
      (windingRadius_pos m j) (windingRadius_le_quarter m j) u).val 1 := by
    intro u
    simp [radialAccess_val]
  have hsmall : ∀ u : unitInterval, 0 ≤ (cutSmallRadialPath m δ hδ hmax j u).val 1 := by
    intro u
    change 0 ≤ (circleAtRadius j (cutSmallRadialRadius m δ j u)
      (cutSmallRadialRadius_pos m δ hδ j u)
      ((cutSmallRadialRadius_le_winding m δ hδ hmax j u).trans (windingRadius_le_quarter m j))
        (1 : Circle) : Plane) 1
    simp [circleAtRadius]
  have hphase : ∀ u : unitInterval, 0 ≤ (cutPlanarPhasePath m δ hδ hmax j u).val 1 := by
    intro u
    change 0 ≤ diagramCutRadius m δ * (cutPhasePath j u : ℂ).im
    exact mul_nonneg (diagramCutRadius_pos m δ hδ).le (cutPhasePath_height_nonneg j u)
  exact word_path_trans_height _ _
    (word_path_trans_height _ _ (word_path_trans_height _ _ hbase hradial) hsmall) hphase t

private theorem capPlanarSignedCircleMap_one (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (j : Fin 4) :
    capPlanarSignedCircleMap m δ hδ hmax j 1 =
      circleAtRadius j (diagramCutRadius m δ) (diagramCutRadius_pos m δ hδ)
        (cutAccessRadiusBound_cut_le_quarter m δ hδ hmax j) (cutEndpointPhase j) := by
  change circleAtRadius j (diagramCutRadius m δ) (diagramCutRadius_pos m δ hδ)
    (cutAccessRadiusBound_cut_le_quarter m δ hδ hmax j) (cutEndpointPhase j * 1) =
      circleAtRadius j (diagramCutRadius m δ) (diagramCutRadius_pos m δ hδ)
        (cutAccessRadiusBound_cut_le_quarter m δ hδ hmax j) (cutEndpointPhase j)
  rw [mul_one]

/-- Actual quarter→winding→small signed point TRACE, with original radial stages intact. -/
def capOriginalPlanarTrace (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (j : Fin 4) :
    Path (meridianPoint j)
      (circleAtRadius j (diagramCutRadius m δ) (diagramCutRadius_pos m δ hδ)
        (cutAccessRadiusBound_cut_le_quarter m δ hδ hmax j) (cutEndpointPhase j)) :=
  ((capOriginalPlanarCircleHomotopy m δ hδ hmax j).evalAt 1).cast (show meridianPoint j = circleAroundMap j 1 from rfl)
    (capPlanarSignedCircleMap_one m δ hδ hmax j).symm

/-- The signed original-plane CCW class at the actual endpoint. -/
def capPlanarSignedClass (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (j : Fin 4) :
    FundamentalGroup PuncturedPlane
      (circleAtRadius j (diagramCutRadius m δ) (diagramCutRadius_pos m δ hδ)
        (cutAccessRadiusBound_cut_le_quarter m δ hδ hmax j) (cutEndpointPhase j)) :=
  FundamentalGroup.mapOfEq (capPlanarSignedCircleMap m δ hδ hmax j)
    (capPlanarSignedCircleMap_one m δ hδ hmax j) positiveClass

set_option backward.isDefEq.respectTransparency false in
private theorem word_quarterCircleClass_map (j : Fin 4)
    (hf : circleAroundMap j (1 : Circle) = meridianPoint j) :
    FundamentalGroup.mapOfEq (circleAroundMap j) hf positiveClass =
      FundamentalGroup.fromPath ⟦smallCircleLoop j⟧ := by
  rw [FundamentalGroup.mapOfEq_apply]
  change ((Path.Homotopic.Quotient.mk positiveLoop).map (circleAroundMap j)).cast _ _ = _
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext t
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Based positive circle transport is derived from the actual homotopy with its evalAt trace. -/
theorem capOriginalPlanarTrace_transports (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (j : Fin 4) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (capOriginalPlanarTrace m δ hδ hmax j)
      (FundamentalGroup.fromPath ⟦smallCircleLoop j⟧) =
        capPlanarSignedClass m δ hδ hmax j := by
  have hf : circleAroundMap j (1 : Circle) = meridianPoint j := rfl
  have hh := basedHomotopyTransportOfEq (capOriginalPlanarCircleHomotopy m δ hδ hmax j)
    (1 : Circle) hf (capPlanarSignedCircleMap_one m δ hδ hmax j) positiveClass
  rw [word_quarterCircleClass_map j hf] at hh
  exact hh
private theorem capPlanarPhaseHomotopy_trace (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (j : Fin 4) :
    ((capPlanarPhaseHomotopy m δ hδ hmax j).evalAt 1).cast rfl
      (capPlanarSignedCircleMap_one m δ hδ hmax j).symm = cutPlanarPhasePath m δ hδ hmax j := by
  apply Path.ext
  funext t
  change circleAtRadius j (diagramCutRadius m δ) (diagramCutRadius_pos m δ hδ)
    (cutAccessRadiusBound_cut_le_quarter m δ hδ hmax j) (cutPhasePath j t * 1) =
      circleAtRadius j (diagramCutRadius m δ) (diagramCutRadius_pos m δ hδ)
        (cutAccessRadiusBound_cut_le_quarter m δ hδ hmax j) (cutPhasePath j t)
  rw [mul_one]

/- Exact literal two-step radius and phase TRACE used by the original accesses. -/
set_option backward.isDefEq.respectTransparency false in
theorem capOriginalPlanarTrace_eq_radial_phase (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (j : Fin 4) :
    capOriginalPlanarTrace m δ hδ hmax j =
      (radialAccess j (windingRadius m j) (windingRadius_pos m j) (windingRadius_le_quarter m j)).trans
        ((cutSmallRadialPath m δ hδ hmax j).trans (cutPlanarPhasePath m δ hδ hmax j)) := by
  unfold capOriginalPlanarTrace capOriginalPlanarCircleHomotopy
  rw [word_homotopy_evalAt_trans, word_homotopy_evalAt_trans]
  rw [Path.cast_trans _ _ rfl rfl (capPlanarSignedCircleMap_one m δ hδ hmax j).symm,
    Path.cast_rfl_rfl]
  rw [Path.cast_trans _ _ rfl rfl (capPlanarSignedCircleMap_one m δ hδ hmax j).symm,
    Path.cast_rfl_rfl, capSmallPlanarRadialHomotopy_trace, capPlanarPhaseHomotopy_trace]
  rfl

/-- The frozen nonlocal prefix is kept, and only native associator reparameterization is used. -/
theorem cutPlaneAccess_homotopic_original_trace (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (j : Fin 4) :
    (cutPlaneAccess m δ hδ hmax j).Homotopic
      ((baseWhisker j).trans (capOriginalPlanarTrace m δ hδ hmax j)) := by
  rw [capOriginalPlanarTrace_eq_radial_phase]
  exact (Path.Homotopic.trans_assoc
    ((baseWhisker j).trans (radialAccess j (windingRadius m j) (windingRadius_pos m j)
      (windingRadius_le_quarter m j))) (cutSmallRadialPath m δ hδ hmax j)
        (cutPlanarPhasePath m δ hδ hmax j)).trans
    (Path.Homotopic.trans_assoc (baseWhisker j)
      (radialAccess j (windingRadius m j) (windingRadius_pos m j) (windingRadius_le_quarter m j))
      ((cutSmallRadialPath m δ hδ hmax j).trans (cutPlanarPhasePath m δ hδ hmax j)))

set_option backward.isDefEq.respectTransparency false in
private theorem word_basedTransport_homotopic {X : Type} [TopologicalSpace X] {a b : X}
    {p q : Path a b} (h : p.Homotopic q) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath p = FundamentalGroup.fundamentalGroupMulEquivOfPath q := by
  have he : (FundamentalGroupoid.fromPath ⟦p⟧ : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) =
      FundamentalGroupoid.fromPath ⟦q⟧ := (FundamentalGroupoid.fromPath_eq_iff_homotopic p q).mpr h
  exact congrArg (fun u : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b =>
    ((Groupoid.isoEquivHom (FundamentalGroupoid.mk a) (FundamentalGroupoid.mk b)).symm u).conj) he

private theorem word_basedTransport_trans_equiv {X : Type} [TopologicalSpace X] {a b c : X}
    (p : Path a b) (q : Path b c) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (p.trans q) =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath p).trans
        (FundamentalGroup.fundamentalGroupMulEquivOfPath q) := by
  apply MulEquiv.ext
  intro g
  exact basedTransport_trans p q g

/- Actual ORIGINAL based meridian identity, retaining the frozen index-dependent prefix. -/
set_option backward.isDefEq.respectTransparency false in
theorem capPlanarSignedClass_based_meridian (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (j : Fin 4) :
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (cutPlaneAccess m δ hδ hmax j)).symm
      (capPlanarSignedClass m δ hδ hmax j) = meridianClass j := by
  rw [word_basedTransport_homotopic (cutPlaneAccess_homotopic_original_trace m δ hδ hmax j), word_basedTransport_trans_equiv]
  change (FundamentalGroup.fundamentalGroupMulEquivOfPath (baseWhisker j)).symm
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath (capOriginalPlanarTrace m δ hδ hmax j)).symm
      (capPlanarSignedClass m δ hδ hmax j)) = meridianClass j
  rw [← capOriginalPlanarTrace_transports, MulEquiv.symm_apply_apply]
  rfl

/- Literal cut0 radial path agrees with the frozen Trace radial path. -/
theorem cutSmallRadialPath_zero_eq_trace (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) :
    cutSmallRadialPath m δ hδ hmax 0 =
      diagramSmallRadialPath m δ hδ (hmax.trans (cutAccessRadiusBound_le_trace m)) := by
  apply Path.ext
  funext t
  rfl

/- At cut0 the phase is literally the constant path, including its parameterization. -/
theorem cutPlanarPhasePath_zero (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) :
    cutPlanarPhasePath m δ hδ hmax 0 = Path.refl
      (circleAtRadius 0 (diagramCutRadius m δ) (diagramCutRadius_pos m δ hδ)
        (cutAccessRadiusBound_cut_le_quarter m δ hδ hmax 0) 1) := by
  unfold cutPlanarPhasePath cutPhasePath
  change (Circle.path (1 : Circle) 1).map _ = _
  rw [Circle.path_self]
  rfl

/- Actual endpoint-fixed reparameterization to the original cut0 Trace access.
For the other indices the index-dependent frozen prefix stays literally unchanged. -/
set_option backward.isDefEq.respectTransparency false in
theorem capSpatialAccess_homotopic_mapped (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (j : Fin 4) :
    (capSpatialAccess m δ hδ hmax j).Homotopic
      (((cutPlaneAccess m δ hδ hmax j).map (planeSpatialMap m).continuous).cast
        (planeSpatialMap_base m).symm (diagramParallelMap_cut m δ hδ hmax j).symm) := by
  by_cases hj : j = 0
  · subst j
    rw [capSpatialAccess_zero]
    have hp : (cutPlaneAccess m δ hδ hmax 0).Homotopic
        (((baseWhisker 0).trans (radialAccess 0 (windingRadius m 0)
          (windingRadius_pos m 0) (windingRadius_le_quarter m 0))).trans
            (diagramSmallRadialPath m δ hδ (hmax.trans (cutAccessRadiusBound_le_trace m)))) := by
      rw [cutPlaneAccess, cutPlanarPhasePath_zero, cutSmallRadialPath_zero_eq_trace]
      exact Path.Homotopic.trans_refl _
    exact (hp.symm.map (planeSpatialMap m)).pathCast
      (planeSpatialMap_base m).symm (diagramParallelMap_cut m δ hδ hmax 0).symm
  · simp only [capSpatialAccess, dite_eq_right hj]
    exact Path.Homotopic.refl _

private theorem word_basedPathTransport_symm_mapOfEq {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) {a b : X} (p : Path a b) {c d : Y}
    (hf : f a = c) (hg : f b = d) (u : FundamentalGroup X b) :
    FundamentalGroup.mapOfEq f hf
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm u) =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath
        ((p.map f.continuous).cast hf.symm hg.symm)).symm
          (FundamentalGroup.mapOfEq f hg u) := by
  apply (FundamentalGroup.fundamentalGroupMulEquivOfPath
    ((p.map f.continuous).cast hf.symm hg.symm)).injective
  rw [MulEquiv.apply_symm_apply, ← basedPathTransport_mapOfEq, MulEquiv.apply_symm_apply]

/- The signed small planar loop recovers the original global spatial meridian,
with the literal frozen cut0 access and all other original prefixes. -/
set_option backward.isDefEq.respectTransparency false in
theorem capPlanarSignedClass_spatial_meridian (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (j : Fin 4) :
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (capSpatialAccess m δ hδ hmax j)).symm
      (FundamentalGroup.mapOfEq (planeSpatialMap m) (diagramParallelMap_cut m δ hδ hmax j)
        (capPlanarSignedClass m δ hδ hmax j)) =
      DoubleTwistComplementPushout.spatialCutMeridian m j := by
  rw [word_basedTransport_homotopic (capSpatialAccess_homotopic_mapped m δ hδ hmax j)]
  rw [← word_basedPathTransport_symm_mapOfEq, capPlanarSignedClass_based_meridian]
  exact (DoubleTwistComplementPushout.spatialCutMeridian_eq_planar m j).symm

/- Literal recovery of the local raw starting point in the actual spatial complement. -/
theorem capRawLocalCoordinates_spatial_zero (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) :
    capLocalSpatialMap m j (capRawLocalCoordinates m j δ hδ hmax 0) =
      diagramParallelMap m δ hδ (hmax.trans (capGeometryRadiusBound_le_trace m j)) (cutSource m j) := by
  simpa only [Path.source] using capRawLocalCoordinates_spatial m j δ hδ hmax 0

/- Native map composition transfers the computed local signed circle to the original planar circle. -/
set_option backward.isDefEq.respectTransparency false in
theorem capSignedCutLocalClass_spatial (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) :
    FundamentalGroup.mapOfEq (capLocalSpatialMap m j)
      (capRawLocalCoordinates_spatial_zero m j δ hδ hmax)
        (capSignedCutLocalClass m j δ hδ hmax) =
      FundamentalGroup.mapOfEq (planeSpatialMap m)
        (diagramParallelMap_cut m δ hδ (hmax.trans (capGeometryRadiusBound_le_cut m j)) j)
          (capPlanarSignedClass m δ hδ (hmax.trans (capGeometryRadiusBound_le_cut m j)) j) := by
  have hm : (capLocalSpatialMap m j).comp (capSignedCutLocalCircleMap m j δ hδ hmax) =
      (planeSpatialMap m).comp
        (capPlanarSignedCircleMap m δ hδ (hmax.trans (capGeometryRadiusBound_le_cut m j)) j) := by
    apply ContinuousMap.ext
    intro z
    exact capCutLocalCircleMap_spatial m j (diagramCutRadius m δ)
      (diagramCutRadius_pos m δ hδ) (capGeometryRadiusBound_cut_radius m j δ hδ hmax).2.le
        (cutEndpointPhase j) z
  unfold capSignedCutLocalClass capPlanarSignedClass
  rw [← word_mapOfEq_comp, ← word_mapOfEq_comp]
  exact word_mapOfEq_congr hm _ _ positiveClass

/- Actual local cut generator, after the original global access, is the frozen spatial generator. -/
set_option backward.isDefEq.respectTransparency false in
theorem capSignedCutLocalClass_based_spatial_meridian (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) :
    (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (capSpatialAccess m δ hδ (hmax.trans (capGeometryRadiusBound_le_cut m j)) j)).symm
        (FundamentalGroup.mapOfEq (capLocalSpatialMap m j)
          (capRawLocalCoordinates_spatial_zero m j δ hδ hmax)
            (capSignedCutLocalClass m j δ hδ hmax)) =
      DoubleTwistComplementPushout.spatialCutMeridian m j := by
  rw [capSignedCutLocalClass_spatial]
  exact capPlanarSignedClass_spatial_meridian m δ hδ
    (hmax.trans (capGeometryRadiusBound_le_cut m j)) j

/- The actual local raw/reference difference is now compared with the ORIGINAL
spatial generator. The exponent remains measured in the positive normal convention. -/
set_option backward.isDefEq.respectTransparency false in
theorem capDifferenceLocalClass_based_spatial_power (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) :
    (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (capSpatialAccess m δ hδ (hmax.trans (capGeometryRadiusBound_le_cut m j)) j)).symm
        (FundamentalGroup.mapOfEq (capLocalSpatialMap m j)
          (capRawLocalCoordinates_spatial_zero m j δ hδ hmax)
            (capDifferenceLocalClass m j δ hδ hmax)) =
      DoubleTwistComplementPushout.spatialCutMeridian m j ^
        (cutExponent j * capNormalInteger m j δ hδ hmax) := by
  rw [capDifferenceLocalClass_eq_cut_power, map_zpow, map_zpow,
    capSignedCutLocalClass_based_spatial_meridian]

/- The original chronological cap factor, using the frozen LEFT/RIGHT types. -/
def capFactorSide (j : Fin 4) : Fin 2 := if j = 0 ∨ j = 2 then 1 else 0

def capOriginalRegion (m : ℕ) (j : Fin 4) : Set (SpatialComplement m) :=
  if j = 0 ∨ j = 2 then rightRegion m else leftRegion m

abbrev CapOriginalFactor (m : ℕ) (j : Fin 4) := ↥(capOriginalRegion m j)

private def capSourceRightCongr (m : ℕ) (j : Fin 4) (hj : j = 0 ∨ j = 2) :
    CapOriginalFactor m j ≃ₜ RightFactor m :=
  Homeomorph.setCongr (by change (if j = 0 ∨ j = 2 then rightRegion m else leftRegion m) = _; exact ite_eq_left hj)

private def capSourceLeftCongr (m : ℕ) (j : Fin 4) (hj : ¬(j = 0 ∨ j = 2)) :
    CapOriginalFactor m j ≃ₜ LeftFactor m :=
  Homeomorph.setCongr (by change (if j = 0 ∨ j = 2 then rightRegion m else leftRegion m) = _; exact ite_eq_right hj)

private def capTargetRightCongr (m : ℕ) (j : Fin 4) (hj : j = 0 ∨ j = 2) :
    DoubleTwistCapCornerStraightening.RightSharpFactor m ≃ₜ
      DoubleTwistSharpCapOpenCover.CapFactor m (capFactorSide j) :=
  Homeomorph.setCongr (by
    change DoubleTwistCapCornerStraightening.rightSharpRegion m =
      (if (if j = 0 ∨ j = 2 then (1 : Fin 2) else 0) = 0 then
        DoubleTwistCapCornerStraightening.leftSharpRegion m else DoubleTwistCapCornerStraightening.rightSharpRegion m)
    rw [ite_eq_left hj]
    rfl)

private def capTargetLeftCongr (m : ℕ) (j : Fin 4) (hj : ¬(j = 0 ∨ j = 2)) :
    DoubleTwistCapCornerStraightening.LeftSharpFactor m ≃ₜ
      DoubleTwistSharpCapOpenCover.CapFactor m (capFactorSide j) :=
  Homeomorph.setCongr (by
    change DoubleTwistCapCornerStraightening.leftSharpRegion m =
      (if (if j = 0 ∨ j = 2 then (1 : Fin 2) else 0) = 0 then
        DoubleTwistCapCornerStraightening.leftSharpRegion m else DoubleTwistCapCornerStraightening.rightSharpRegion m)
    rw [ite_eq_right hj]
    rfl)

/- No abstract factor equivalence is assumed: this is exactly the frozen actual
whole-factor untwist followed by the frozen actual eight-corner homeomorphism.
The explicit set congruences preserve ambient coordinate values. -/
def capSharpHomeomorph (m : ℕ) (j : Fin 4) :
    CapOriginalFactor m j ≃ₜ DoubleTwistSharpCapOpenCover.CapFactor m (capFactorSide j) :=
  if hj : j = 0 ∨ j = 2 then
    (capSourceRightCongr m j hj).trans
      ((DoubleTwistCapCornerStraightening.rightSharpHomeomorph m).trans (capTargetRightCongr m j hj))
  else
    (capSourceLeftCongr m j hj).trans
      ((DoubleTwistCapCornerStraightening.leftSharpHomeomorph m).trans (capTargetLeftCongr m j hj))

/- Literal ambient coordinates of the actual whole-factor homeomorphism. -/
set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
theorem capSharpHomeomorph_coordinates (m : ℕ) (j : Fin 4) (p : CapOriginalFactor m j) :
    (capSharpHomeomorph m j p).val.val =
      DoubleTwistCapCornerStraightening.allCornerStraightening m (capUntwist m j p.val.val) := by
  by_cases hj : j = 0 ∨ j = 2
  · simp only [capSharpHomeomorph, dite_eq_left hj, capUntwist, ite_eq_left hj]
    rfl
  · simp only [capSharpHomeomorph, dite_eq_right hj, capUntwist, ite_eq_right hj]
    rfl
theorem capOriginalRegion_iff_ambient (m : ℕ) (j : Fin 4) (p : SpatialComplement m) :
    p ∈ capOriginalRegion m j ↔ p.val ∈ capAmbientFactor m j := by
  by_cases hj : j = 0 ∨ j = 2
  · simpa [capOriginalRegion, hj, rightRegion] using (capAmbientFactor_right m j hj p.val).symm
  · have hl : j = 1 ∨ j = 3 := by fin_cases j <;> simp_all
    simpa [capOriginalRegion, hj, leftRegion] using (capAmbientFactor_left m j hl p.val).symm

/- Actual reference map is lifted into the ORIGINAL factor before transporting it. -/
def capReferenceFactorMap (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) : C(unitInterval, CapOriginalFactor m j) where
  toFun u := ⟨capReferenceSpatialPath m j δ hδ hmax u,
    (capOriginalRegion_iff_ambient m j _).mpr
      (capReferencePoint_mem_factor m j δ u (by
        simpa [abs_of_pos hδ] using hmax.trans (min_le_right _ _)))⟩
  continuous_toFun := (capReferenceSpatialPath m j δ hδ hmax).continuous.subtype_mk _

def capSharpReferenceMap (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) :
    C(unitInterval, DoubleTwistSharpCapOpenCover.CapFactor m (capFactorSide j)) :=
  (capSharpHomeomorph m j : C(_, _)).comp (capReferenceFactorMap m j δ hδ hmax)

/- Actual height formula survives all eight corner straightenings. -/
theorem capSharpReferenceMap_height (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) (u : unitInterval) :
    (capSharpReferenceMap m j δ hδ hmax u).val.val 2 = δ * ((u : ℝ) * (1 - (u : ℝ))) := by
  change (capSharpHomeomorph m j (capReferenceFactorMap m j δ hδ hmax u)).val.val 2 = _
  rw [capSharpHomeomorph_coordinates, DoubleTwistCapCornerStraightening.allCornerStraightening_height]
  exact capReferencePoint_untwisted_height m j δ u

/- The WHOLE reference, including its actual signed endpoints, is in the frozen
contractible upper open of the actual sharp factor. -/
theorem capSharpReferenceMap_mem_upper (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) (u : unitInterval) :
    capSharpReferenceMap m j δ hδ hmax u ∈
      DoubleTwistSharpCapOpenCover.upperSet m (capFactorSide j) := by
  apply DoubleTwistSharpCapPi1.nonnegative_mem_upper
  rw [capSharpReferenceMap_height]
  exact mul_nonneg hδ.le (mul_nonneg u.property.1 (sub_nonneg.mpr u.property.2))

/- A genuinely continuous reference in that ACTUAL upper open, ready for
endpoint-fixed comparison with the actual straight cut accesses. -/
def capUpperReferenceMap (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) :
    C(unitInterval, ↥(DoubleTwistSharpCapOpenCover.upperSet m (capFactorSide j))) where
  toFun u := ⟨capSharpReferenceMap m j δ hδ hmax u,
    capSharpReferenceMap_mem_upper m j δ hδ hmax u⟩
  continuous_toFun := (capSharpReferenceMap m j δ hδ hmax).continuous.subtype_mk _


/- Each actual signed endpoint in the ORIGINAL cut plane. Factor index and cut index
are kept separate; the closing cap keeps the proved periodic source seam. -/
def capEndpointPlane (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (k : Fin 4) : PuncturedPlane :=
  circleAtRadius k (diagramCutRadius m δ) (diagramCutRadius_pos m δ hδ)
    (cutAccessRadiusBound_cut_le_quarter m δ hδ hmax k) (cutEndpointPhase k)

set_option backward.isDefEq.respectTransparency false in
theorem capSharpReferenceMap_source (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) :
    capSharpReferenceMap m j δ hδ hmax 0 =
      DoubleTwistSharpCapPi1.cutMap m (capFactorSide j)
        (capEndpointPlane m δ hδ (hmax.trans (min_le_left _ _)) j) := by
  apply Subtype.ext
  apply Subtype.ext
  change (capSharpHomeomorph m j (capReferenceFactorMap m j δ hδ hmax 0)).val.val = _
  rw [capSharpHomeomorph_coordinates]
  change DoubleTwistCapCornerStraightening.allCornerStraightening m
    (capUntwist m j (capReferencePoint m j δ 0)) = _
  rw [capReferencePoint_source m j δ hδ (hmax.trans (min_le_left _ _)),
    capUntwist_rawParallel_cut m j j δ hδ (hmax.trans (min_le_left _ _))]
  have hx : rawParallel m δ (cutSource m j) 0 = cutAxis m := by
    rw [rawParallel_cut]
    rfl
  rw [DoubleTwistCapCornerStraightening.allCornerStraightening_cut m _ hx]
  exact (congrArg Subtype.val (diagramParallelMap_cut m δ hδ
    (hmax.trans (min_le_left _ _)) j)).symm

set_option backward.isDefEq.respectTransparency false in
theorem capSharpReferenceMap_target (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) :
    capSharpReferenceMap m j δ hδ hmax 1 =
      DoubleTwistSharpCapPi1.cutMap m (capFactorSide j)
        (capEndpointPlane m δ hδ (hmax.trans (min_le_left _ _)) (capNextCut j)) := by
  apply Subtype.ext
  apply Subtype.ext
  change (capSharpHomeomorph m j (capReferenceFactorMap m j δ hδ hmax 1)).val.val = _
  rw [capSharpHomeomorph_coordinates]
  change DoubleTwistCapCornerStraightening.allCornerStraightening m
    (capUntwist m j (capReferencePoint m j δ 1)) = _
  rw [capReferencePoint_target m j δ hδ (hmax.trans (min_le_left _ _)),
    capUntwist_rawParallel_cut m j (capNextCut j) δ hδ (hmax.trans (min_le_left _ _))]
  have hx : rawParallel m δ (cutSource m (capNextCut j)) 0 = cutAxis m := by
    rw [rawParallel_cut]
    rfl
  rw [DoubleTwistCapCornerStraightening.allCornerStraightening_cut m _ hx]
  exact (congrArg Subtype.val (diagramParallelMap_cut m δ hδ
    (hmax.trans (min_le_left _ _)) (capNextCut j))).symm

def capSharpReferencePath (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) :
    Path (DoubleTwistSharpCapPi1.cutMap m (capFactorSide j)
      (capEndpointPlane m δ hδ (hmax.trans (min_le_left _ _)) j))
      (DoubleTwistSharpCapPi1.cutMap m (capFactorSide j)
        (capEndpointPlane m δ hδ (hmax.trans (min_le_left _ _)) (capNextCut j))) where
  toFun := capSharpReferenceMap m j δ hδ hmax
  continuous_toFun := (capSharpReferenceMap m j δ hδ hmax).continuous
  source' := capSharpReferenceMap_source m j δ hδ hmax
  target' := capSharpReferenceMap_target m j δ hδ hmax

def capUpperCutPoint (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (k : Fin 4) :
    ↥(DoubleTwistSharpCapOpenCover.upperSet m (capFactorSide j)) :=
  ⟨DoubleTwistSharpCapPi1.cutMap m (capFactorSide j) (capEndpointPlane m δ hδ hmax k), by
    apply DoubleTwistSharpCapPi1.nonnegative_mem_upper
    change 0 ≤ (capEndpointPlane m δ hδ hmax k).val 1
    simp [capEndpointPlane, circleAtRadius, cutEndpointPhase_im]⟩

def capUpperBasePoint (m : ℕ) (j : Fin 4) :
    ↥(DoubleTwistSharpCapOpenCover.upperSet m (capFactorSide j)) :=
  ⟨DoubleTwistSharpCapOpenCover.basePoint m (capFactorSide j),
    DoubleTwistSharpCapOpenCover.basePoint_mem_upper m (capFactorSide j)⟩

/- The straight access has the actual OLD nonlocal prefix and actual radius/phase tails.
Its whole nonnegative height was proved pointwise before lifting it into the upper open. -/
def capUpperAccess (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (k : Fin 4) :
    Path (capUpperBasePoint m j) (capUpperCutPoint m j δ hδ hmax k) where
  toFun t := ⟨DoubleTwistSharpCapPi1.cutMap m (capFactorSide j) (cutPlaneAccess m δ hδ hmax k t),
    DoubleTwistSharpCapPi1.nonnegative_mem_upper m (capFactorSide j) _
      (cutPlaneAccess_height_nonneg m δ hδ hmax k t)⟩
  continuous_toFun := ((DoubleTwistSharpCapPi1.cutMap m (capFactorSide j)).continuous.comp
    (cutPlaneAccess m δ hδ hmax k).continuous).subtype_mk _
  source' := by
    apply Subtype.ext
    change DoubleTwistSharpCapPi1.cutMap m (capFactorSide j) (cutPlaneAccess m δ hδ hmax k 0) = _
    rw [Path.source, DoubleTwistSharpCapPi1.cutMap_base]
    rfl
  target' := by
    apply Subtype.ext
    change DoubleTwistSharpCapPi1.cutMap m (capFactorSide j) (cutPlaneAccess m δ hδ hmax k 1) = _
    rw [Path.target]
    rfl

def capUpperReferencePath (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) :
    Path (capUpperCutPoint m j δ hδ (hmax.trans (min_le_left _ _)) j)
      (capUpperCutPoint m j δ hδ (hmax.trans (min_le_left _ _)) (capNextCut j)) where
  toFun := capUpperReferenceMap m j δ hδ hmax
  continuous_toFun := (capUpperReferenceMap m j δ hδ hmax).continuous
  source' := Subtype.ext (capSharpReferenceMap_source m j δ hδ hmax)
  target' := Subtype.ext (capSharpReferenceMap_target m j δ hδ hmax)

/- Genuine endpoint-fixed reference comparison in the actual contractible upper factor.
No trace equality, local generator or gate word is an input. -/
theorem capUpperReferencePath_homotopic_access (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) :
    (capUpperReferencePath m j δ hδ hmax).Homotopic
      ((capUpperAccess m j δ hδ (hmax.trans (min_le_left _ _)) j).symm.trans
        (capUpperAccess m j δ hδ (hmax.trans (min_le_left _ _)) (capNextCut j))) :=
  SimplyConnectedSpace.paths_homotopic _ _

theorem capSharpReferencePath_homotopic_access (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) :
    (capSharpReferencePath m j δ hδ hmax).Homotopic
      (((capUpperAccess m j δ hδ (hmax.trans (min_le_left _ _)) j).symm.trans
        (capUpperAccess m j δ hδ (hmax.trans (min_le_left _ _)) (capNextCut j))).map continuous_subtype_val) := by
  have h := (capUpperReferencePath_homotopic_access m j δ hδ hmax).map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(DoubleTwistSharpCapOpenCover.upperSet m (capFactorSide j)), _))
  have hp : (capUpperReferencePath m j δ hδ hmax).map continuous_subtype_val =
      capSharpReferencePath m j δ hδ hmax := by
    apply Path.ext
    funext t
    rfl
  rw [hp] at h
  exact h



open DoubleTwistCutBoundaryAction DoubleTwistCutBoundaryWords

/- The entire original prefix occurs in the frozen meridian loop. This proves
prefix fixation from literal pointwise geometry, rather than from a group action. -/
theorem kPlaneUntwist_baseWhisker_fixed (m : ℕ) (k : Fin 4) (hk : k = 0 ∨ k = 1)
    (t : unitInterval) : kPlaneUntwist m (baseWhisker k t) = baseWhisker k t := by
  have hr : baseWhisker k t ∈ range (meridianLoop k) := by
    rw [meridianLoop, Path.trans_range]
    exact Or.inl (mem_range_self t)
  obtain ⟨u, hu⟩ := hr
  rw [← hu]
  exact kPlaneUntwist_meridianLoop m k hk u

theorem lPlaneUntwist_baseWhisker_fixed (m : ℕ) (k : Fin 4) (hk : k = 0 ∨ k = 3)
    (t : unitInterval) : lPlaneUntwist m (baseWhisker k t) = baseWhisker k t := by
  have hr : baseWhisker k t ∈ range (meridianLoop k) := by
    rw [meridianLoop, Path.trans_range]
    exact Or.inl (mem_range_self t)
  obtain ⟨u, hu⟩ := hr
  rw [← hu]
  exact lPlaneUntwist_meridianLoop m k hk u

theorem kMappedAccess_eq_original (m : ℕ) (k : Fin 4) (hk : k = 0 ∨ k = 1) :
    kMappedAccess m k = baseWhisker k := by
  apply Path.ext
  funext t
  exact kPlaneUntwist_baseWhisker_fixed m k hk t

theorem lMappedAccess_eq_original (m : ℕ) (k : Fin 4) (hk : k = 0 ∨ k = 3) :
    lMappedAccess m k = baseWhisker k := by
  apply Path.ext
  funext t
  exact lPlaneUntwist_baseWhisker_fixed m k hk t

set_option backward.isDefEq.respectTransparency false in
private theorem word_path_trans_symm_one {X : Type} [TopologicalSpace X] {a b : X}
    (p : Path a b) : FundamentalGroup.fromPath ⟦p.trans p.symm⟧ = (1 : FundamentalGroup X a) := by
  change FundamentalGroup.fromPath ⟦p.trans p.symm⟧ =
    FundamentalGroup.fromPath ⟦Path.refl a⟧
  exact congrArg FundamentalGroup.fromPath (Quotient.sound (Path.Homotopic.trans_symm p))

theorem kAccessDifferenceClass_inner_one (m : ℕ) (k : Fin 4) (hk : k = 0 ∨ k = 1) :
    kAccessDifferenceClass m k = 1 := by
  rw [kAccessDifferenceClass, kAccessDifferenceLoop, kMappedAccess_eq_original m k hk]
  exact word_path_trans_symm_one _

theorem lAccessDifferenceClass_outer_one (m : ℕ) (k : Fin 4) (hk : k = 0 ∨ k = 3) :
    lAccessDifferenceClass m k = 1 := by
  rw [lAccessDifferenceClass, lAccessDifferenceLoop, lMappedAccess_eq_original m k hk]
  exact word_path_trans_symm_one _

/- The actual nonidentity annular access values are the frozen genuine winding
computations with the exact original four-punctured-plane prefixes. -/
theorem kAccessDifferenceClass_outer_word (m : ℕ) (k : Fin 4) (hk : k = 2 ∨ k = 3) :
    kAccessDifferenceClass m k = (meridianClass 0 * meridianClass 1) ^ (-(m : ℤ)) := by
  rw [kAccessDifferenceClass_eq_actual_gatePower m k hk, kOriginalGatePositiveClass_word]

theorem lAccessDifferenceClass_inner_word (m : ℕ) (k : Fin 4) (hk : k = 1 ∨ k = 2) :
    lAccessDifferenceClass m k = (meridianClass 1 * meridianClass 2) ^ (-(m : ℤ)) := by
  rcases hk with rfl | rfl
  · have h := lAccessDifferenceClass_eq_actual_gatePower m false
    rw [lOriginalGatePositiveClass_word] at h
    exact h
  · have h := lAccessDifferenceClass_eq_actual_gatePower m true
    rw [lOriginalGatePositiveClass_word] at h
    exact h

def kOriginalAccessWord (m : ℕ) : Fin 4 → PlaneGroup :=
  ![1, 1, (meridianClass 0 * meridianClass 1) ^ (-(m : ℤ)),
    (meridianClass 0 * meridianClass 1) ^ (-(m : ℤ))]

def lOriginalAccessWord (m : ℕ) : Fin 4 → PlaneGroup :=
  ![1, (meridianClass 1 * meridianClass 2) ^ (-(m : ℤ)),
    (meridianClass 1 * meridianClass 2) ^ (-(m : ℤ)), 1]

theorem kAccessDifferenceClass_word (m : ℕ) (k : Fin 4) :
    kAccessDifferenceClass m k = kOriginalAccessWord m k := by
  fin_cases k
  · exact kAccessDifferenceClass_inner_one m 0 (Or.inl rfl)
  · exact kAccessDifferenceClass_inner_one m 1 (Or.inr rfl)
  · exact kAccessDifferenceClass_outer_word m 2 (Or.inl rfl)
  · exact kAccessDifferenceClass_outer_word m 3 (Or.inr rfl)

theorem lAccessDifferenceClass_word (m : ℕ) (k : Fin 4) :
    lAccessDifferenceClass m k = lOriginalAccessWord m k := by
  fin_cases k
  · exact lAccessDifferenceClass_outer_one m 0 (Or.inl rfl)
  · exact lAccessDifferenceClass_inner_word m 1 (Or.inl rfl)
  · exact lAccessDifferenceClass_inner_word m 2 (Or.inr rfl)
  · exact lAccessDifferenceClass_outer_one m 3 (Or.inr rfl)



private theorem word_cutSpace_injective (m : ℕ) : Injective (cutSpace m) := by
  intro p q h
  ext i
  fin_cases i
  · exact congrFun h 1
  · exact congrFun h 2
/- Actual fixed disk circles of every smaller radius, in the ORIGINAL punctured plane. -/
theorem kPlaneUntwist_circleAtRadius_fixed (m : ℕ) (k : Fin 4) (r : ℝ)
    (hr : 0 < r) (hmax : r ≤ meridianRadius) (ζ : Circle) :
    kPlaneUntwist m (circleAtRadius k r hr hmax ζ) = circleAtRadius k r hr hmax ζ := by
  have hz : ‖r • (ζ : ℂ)‖ ≤ (1 / 4 : ℝ) := by
    simpa only [norm_smul, Circle.norm_coe, Real.norm_eq_abs, abs_of_pos hr, mul_one, meridianRadius] using hmax
  have he : cutSpace m (circleAtRadius k r hr hmax ζ).val =
      cutDiskCoordinates m k ![(r • (ζ : ℂ)).re, (r • (ζ : ℂ)).im] := by
    rw [cutDiskCoordinates_literal]
    ext i
    fin_cases i <;> simp [cutSpace, circleAtRadius]
  apply Subtype.ext
  apply word_cutSpace_injective m
  rw [kPlaneUntwist_val, ← kForward_cut_formula, he]
  exact kUntwist_cutDisk_fixed m k _ hz

theorem lPlaneUntwist_circleAtRadius_fixed (m : ℕ) (k : Fin 4) (r : ℝ)
    (hr : 0 < r) (hmax : r ≤ meridianRadius) (ζ : Circle) :
    lPlaneUntwist m (circleAtRadius k r hr hmax ζ) = circleAtRadius k r hr hmax ζ := by
  have hz : ‖r • (ζ : ℂ)‖ ≤ (1 / 4 : ℝ) := by
    simpa only [norm_smul, Circle.norm_coe, Real.norm_eq_abs, abs_of_pos hr, mul_one, meridianRadius] using hmax
  have he : cutSpace m (circleAtRadius k r hr hmax ζ).val =
      cutDiskCoordinates m k ![(r • (ζ : ℂ)).re, (r • (ζ : ℂ)).im] := by
    rw [cutDiskCoordinates_literal]
    ext i
    fin_cases i <;> simp [cutSpace, circleAtRadius]
  apply Subtype.ext
  apply word_cutSpace_injective m
  rw [lPlaneUntwist_val, ← lForward_cut_formula, he]
  exact lUntwist_cutDisk_fixed m k _ hz

def capPlaneUntwist (m : ℕ) (j : Fin 4) : PuncturedPlane ≃ₜ PuncturedPlane :=
  if j = 0 ∨ j = 2 then lPlaneUntwist m else kPlaneUntwist m

theorem capPlaneUntwist_basePoint (m : ℕ) (j : Fin 4) :
    capPlaneUntwist m j DoubleTwistOverlapRetraction.planeBasePoint =
      DoubleTwistOverlapRetraction.planeBasePoint := by
  by_cases hj : j = 0 ∨ j = 2
  · simpa only [capPlaneUntwist, ite_eq_left hj] using lPlaneUntwist_basePoint m
  · simpa only [capPlaneUntwist, ite_eq_right hj] using kPlaneUntwist_basePoint m

theorem capPlaneUntwist_circleAtRadius_fixed (m : ℕ) (j k : Fin 4) (r : ℝ)
    (hr : 0 < r) (hmax : r ≤ meridianRadius) (ζ : Circle) :
    capPlaneUntwist m j (circleAtRadius k r hr hmax ζ) = circleAtRadius k r hr hmax ζ := by
  by_cases hj : j = 0 ∨ j = 2
  · simpa only [capPlaneUntwist, ite_eq_left hj] using lPlaneUntwist_circleAtRadius_fixed m k r hr hmax ζ
  · simpa only [capPlaneUntwist, ite_eq_right hj] using kPlaneUntwist_circleAtRadius_fixed m k r hr hmax ζ

theorem capPlaneUntwist_meridianPoint_fixed (m : ℕ) (j k : Fin 4) :
    capPlaneUntwist m j (meridianPoint k) = meridianPoint k := by
  have h := capPlaneUntwist_circleAtRadius_fixed m j k meridianRadius
    (by norm_num [meridianRadius]) le_rfl 1
  rw [circleAtRadius_original] at h
  exact h

theorem capPlaneUntwist_endpoint_fixed (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (k : Fin 4) :
    capPlaneUntwist m j (capEndpointPlane m δ hδ hmax k) = capEndpointPlane m δ hδ hmax k :=
  capPlaneUntwist_circleAtRadius_fixed m j k (diagramCutRadius m δ)
    (diagramCutRadius_pos m δ hδ) (cutAccessRadiusBound_cut_le_quarter m δ hδ hmax k) (cutEndpointPhase k)

private theorem word_fixed_path_trans {X : Type} [TopologicalSpace X] (f : X → X)
    {a b c : X} (p : Path a b) (q : Path b c)
    (hp : ∀ t, f (p t) = p t) (hq : ∀ t, f (q t) = q t) (t : unitInterval) :
    f (p.trans q t) = p.trans q t := by
  have ht : p.trans q t ∈ range p ∪ range q := by
    rw [← Path.trans_range]
    exact mem_range_self t
  rcases ht with ⟨u, hu⟩ | ⟨u, hu⟩
  · rw [← hu]
    exact hp u
  · rw [← hu]
    exact hq u

/- Only the radius/phase tail is fixed. The NONLOCAL original prefix remains
subject to the actual annular action computed above. -/
theorem capPlaneUntwist_originalTrace_fixed (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (k : Fin 4) (t : unitInterval) :
    capPlaneUntwist m j (capOriginalPlanarTrace m δ hδ hmax k t) =
      capOriginalPlanarTrace m δ hδ hmax k t := by
  rw [capOriginalPlanarTrace_eq_radial_phase]
  apply word_fixed_path_trans
  · intro u
    change capPlaneUntwist m j (circleAtRadius k (shrinkRadius (windingRadius m k) u)
      (shrinkRadius_pos _ (windingRadius_pos m k) u)
      (shrinkRadius_le _ (windingRadius_le_quarter m k) u) 1) = _
    exact capPlaneUntwist_circleAtRadius_fixed m j k _ _ _ 1
  · apply word_fixed_path_trans
    · intro u
      exact capPlaneUntwist_circleAtRadius_fixed m j k (cutSmallRadialRadius m δ k u)
        (cutSmallRadialRadius_pos m δ hδ k u)
        ((cutSmallRadialRadius_le_winding m δ hδ hmax k u).trans (windingRadius_le_quarter m k)) 1
    · intro u
      exact capPlaneUntwist_circleAtRadius_fixed m j k (diagramCutRadius m δ)
        (diagramCutRadius_pos m δ hδ) (cutAccessRadiusBound_cut_le_quarter m δ hδ hmax k) (cutPhasePath k u)

set_option backward.isDefEq.respectTransparency false in
private theorem word_access_tail_difference {X : Type} [TopologicalSpace X] {a b c : X}
    (p q : Path a b) (r : Path b c) :
    FundamentalGroup.fromPath ⟦(p.trans r).trans (q.trans r).symm⟧ =
      FundamentalGroup.fromPath ⟦p.trans q.symm⟧ := by
  let P := KnotHolonomy.Topology.DisconnectedVanKampen.pathArrow p
  let Q := KnotHolonomy.Topology.DisconnectedVanKampen.pathArrow q
  let R := KnotHolonomy.Topology.DisconnectedVanKampen.pathArrow r
  change (P ≫ R) ≫ Groupoid.inv (Q ≫ R) = P ≫ Groupoid.inv Q
  simp [Groupoid.inv_eq_inv, Category.assoc]



/- The actual mapped ORIGINAL prefix, with its real base and quarter-circle endpoint casts. -/
def capMappedOriginalAccess (m : ℕ) (j k : Fin 4) :
    Path DoubleTwistOverlapRetraction.planeBasePoint (meridianPoint k) :=
  ((baseWhisker k).map (capPlaneUntwist m j).continuous).cast
    (capPlaneUntwist_basePoint m j).symm (capPlaneUntwist_meridianPoint_fixed m j k).symm

def capMappedPlaneAccess (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (k : Fin 4) :
    Path DoubleTwistOverlapRetraction.planeBasePoint (capEndpointPlane m δ hδ hmax k) :=
  ((cutPlaneAccess m δ hδ hmax k).map (capPlaneUntwist m j).continuous).cast
    (capPlaneUntwist_basePoint m j).symm (capPlaneUntwist_endpoint_fixed m j δ hδ hmax k).symm

theorem capMappedOriginalAccess_right (m : ℕ) (j k : Fin 4) (hj : j = 0 ∨ j = 2) :
    capMappedOriginalAccess m j k = lMappedAccess m k := by
  apply Path.ext
  funext t
  change capPlaneUntwist m j (baseWhisker k t) = lPlaneUntwist m (baseWhisker k t)
  rw [capPlaneUntwist, ite_eq_left hj]

theorem capMappedOriginalAccess_left (m : ℕ) (j k : Fin 4) (hj : ¬(j = 0 ∨ j = 2)) :
    capMappedOriginalAccess m j k = kMappedAccess m k := by
  apply Path.ext
  funext t
  change capPlaneUntwist m j (baseWhisker k t) = kPlaneUntwist m (baseWhisker k t)
  rw [capPlaneUntwist, ite_eq_right hj]

/- This equality fixes the WHOLE actual original radial/phase trace, not an annulus. -/
theorem capMappedOriginalTrace_eq (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (k : Fin 4) :
    (((capOriginalPlanarTrace m δ hδ hmax k).map (capPlaneUntwist m j).continuous).cast
      (capPlaneUntwist_meridianPoint_fixed m j k).symm
      (capPlaneUntwist_endpoint_fixed m j δ hδ hmax k).symm) =
        capOriginalPlanarTrace m δ hδ hmax k := by
  apply Path.ext
  funext t
  exact capPlaneUntwist_originalTrace_fixed m j δ hδ hmax k t

set_option backward.isDefEq.respectTransparency false in
theorem capMappedPlaneAccess_homotopic_original_trace (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (k : Fin 4) :
    (capMappedPlaneAccess m j δ hδ hmax k).Homotopic
      ((capMappedOriginalAccess m j k).trans (capOriginalPlanarTrace m δ hδ hmax k)) := by
  have h := (cutPlaneAccess_homotopic_original_trace m δ hδ hmax k).map
    (capPlaneUntwist m j : C(PuncturedPlane, PuncturedPlane))
  have hc := h.pathCast (capPlaneUntwist_basePoint m j).symm
    (capPlaneUntwist_endpoint_fixed m j δ hδ hmax k).symm
  have hp :
      ((((baseWhisker k).trans (capOriginalPlanarTrace m δ hδ hmax k)).map
        (capPlaneUntwist m j).continuous).cast (capPlaneUntwist_basePoint m j).symm
          (capPlaneUntwist_endpoint_fixed m j δ hδ hmax k).symm) =
        (capMappedOriginalAccess m j k).trans (capOriginalPlanarTrace m δ hδ hmax k) := by
    rw [Path.map_trans, Path.cast_trans _ _ (capPlaneUntwist_basePoint m j).symm
      (capPlaneUntwist_meridianPoint_fixed m j k).symm
        (capPlaneUntwist_endpoint_fixed m j δ hδ hmax k).symm, capMappedOriginalTrace_eq]
    rfl
  rw [hp] at hc
  exact hc

def capExtendedAccessDifferenceClass (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (k : Fin 4) : PlaneGroup :=
  FundamentalGroup.fromPath ⟦(capMappedPlaneAccess m j δ hδ hmax k).trans
    (cutPlaneAccess m δ hδ hmax k).symm⟧

def capOriginalAccessWord (m : ℕ) (j k : Fin 4) : PlaneGroup :=
  if j = 0 ∨ j = 2 then lOriginalAccessWord m k else kOriginalAccessWord m k

theorem capMappedOriginalAccessDifference_word (m : ℕ) (j k : Fin 4) :
    FundamentalGroup.fromPath ⟦(capMappedOriginalAccess m j k).trans (baseWhisker k).symm⟧ =
      capOriginalAccessWord m j k := by
  by_cases hj : j = 0 ∨ j = 2
  · rw [capMappedOriginalAccess_right m j k hj, capOriginalAccessWord, ite_eq_left hj]
    exact lAccessDifferenceClass_word m k
  · rw [capMappedOriginalAccess_left m j k hj, capOriginalAccessWord, ite_eq_right hj]
    exact kAccessDifferenceClass_word m k

/- The actual full original prefix plus BOTH radii and signed phase has the
same actual access-difference word. Only identical local tails are cancelled. -/
set_option backward.isDefEq.respectTransparency false in
theorem capExtendedAccessDifferenceClass_word (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (k : Fin 4) :
    capExtendedAccessDifferenceClass m j δ hδ hmax k = capOriginalAccessWord m j k := by
  have h := (capMappedPlaneAccess_homotopic_original_trace m j δ hδ hmax k).hcomp
    (cutPlaneAccess_homotopic_original_trace m δ hδ hmax k).symm₂
  have he :
      FundamentalGroup.fromPath ⟦(capMappedPlaneAccess m j δ hδ hmax k).trans
        (cutPlaneAccess m δ hδ hmax k).symm⟧ =
      FundamentalGroup.fromPath ⟦((capMappedOriginalAccess m j k).trans
        (capOriginalPlanarTrace m δ hδ hmax k)).trans
          ((baseWhisker k).trans (capOriginalPlanarTrace m δ hδ hmax k)).symm⟧ :=
    congrArg FundamentalGroup.fromPath (Quotient.sound h)
  rw [capExtendedAccessDifferenceClass, he, word_access_tail_difference]
  exact capMappedOriginalAccessDifference_word m j k



set_option backward.isDefEq.respectTransparency false in
private theorem word_mapOfEq_loop {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a : X} {b : Y} (hb : f a = b) (p : Path a a) :
    FundamentalGroup.mapOfEq f hb (FundamentalGroup.fromPath ⟦p⟧) =
      FundamentalGroup.fromPath ⟦(p.map f.continuous).cast hb.symm hb.symm⟧ := by
  rw [FundamentalGroup.mapOfEq_apply]
  change ((Path.Homotopic.Quotient.mk p).map f).cast hb.symm hb.symm = _
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  rfl

/- Native reversed multiplication is proved through actual groupoid arrows.
The sole homotopy input here is instantiated below by the ACTUAL upper-reference
homotopy; the public geometric result has no desired trace or word hypothesis. -/
set_option backward.isDefEq.respectTransparency false in
private theorem word_reference_access_difference {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) {a x y : X} {b : Y} (hb : f a = b)
    (p P : Path a x) (q Q : Path a y) (r : Path (f x) (f y))
    (hr : r.Homotopic ((p.map f.continuous).symm.trans (q.map f.continuous))) :
    FundamentalGroup.fromPath ⟦((P.map f.continuous).cast hb.symm rfl).trans
      (r.trans ((Q.map f.continuous).cast hb.symm rfl).symm)⟧ =
      (FundamentalGroup.mapOfEq f hb (FundamentalGroup.fromPath ⟦Q.trans q.symm⟧))⁻¹ *
        FundamentalGroup.mapOfEq f hb (FundamentalGroup.fromPath ⟦P.trans p.symm⟧) := by
  subst b
  simp only [Path.cast_rfl_rfl]
  have h := (Path.Homotopic.refl (P.map f.continuous)).hcomp
    (hr.hcomp (Path.Homotopic.refl (Q.map f.continuous).symm))
  have he :
      FundamentalGroup.fromPath ⟦(P.map f.continuous).trans (r.trans (Q.map f.continuous).symm)⟧ =
      FundamentalGroup.fromPath ⟦(P.map f.continuous).trans
        (((p.map f.continuous).symm.trans (q.map f.continuous)).trans (Q.map f.continuous).symm)⟧ :=
    congrArg FundamentalGroup.fromPath (Quotient.sound h)
  rw [he, word_mapOfEq_loop, word_mapOfEq_loop]
  simp only [Path.cast_rfl_rfl, Path.map_trans, Path.map_symm]
  let PF := KnotHolonomy.Topology.DisconnectedVanKampen.pathArrow (P.map f.continuous)
  let pF := KnotHolonomy.Topology.DisconnectedVanKampen.pathArrow (p.map f.continuous)
  let QF := KnotHolonomy.Topology.DisconnectedVanKampen.pathArrow (Q.map f.continuous)
  let qF := KnotHolonomy.Topology.DisconnectedVanKampen.pathArrow (q.map f.continuous)
  change PF ≫ ((Groupoid.inv pF ≫ qF) ≫ Groupoid.inv QF) =
    (PF ≫ Groupoid.inv pF) ≫ Groupoid.inv (QF ≫ Groupoid.inv qF)
  simp [Groupoid.inv_eq_inv, Category.assoc]

/- Literal map equality connects the actual upper access with the ORIGINAL
plane access; there is no independently chosen whisker. -/
theorem capUpperAccess_map (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (k : Fin 4) :
    (capUpperAccess m j δ hδ hmax k).map continuous_subtype_val =
      (cutPlaneAccess m δ hδ hmax k).map
        (DoubleTwistSharpCapPi1.cutMap m (capFactorSide j)).continuous := by
  apply Path.ext
  funext t
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem capSharpReferencePath_homotopic_cut_access (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) :
    (capSharpReferencePath m j δ hδ hmax).Homotopic
      (((cutPlaneAccess m δ hδ (hmax.trans (min_le_left _ _)) j).map
        (DoubleTwistSharpCapPi1.cutMap m (capFactorSide j)).continuous).symm.trans
          ((cutPlaneAccess m δ hδ (hmax.trans (min_le_left _ _)) (capNextCut j)).map
            (DoubleTwistSharpCapPi1.cutMap m (capFactorSide j)).continuous)) := by
  have h := capSharpReferencePath_homotopic_access m j δ hδ hmax
  rw [Path.map_trans, ← Path.map_symm, capUpperAccess_map, capUpperAccess_map] at h
  exact h

def capSharpMappedAccess (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (k : Fin 4) :
    Path (DoubleTwistSharpCapOpenCover.basePoint m (capFactorSide j))
      (DoubleTwistSharpCapPi1.cutMap m (capFactorSide j) (capEndpointPlane m δ hδ hmax k)) :=
  ((capMappedPlaneAccess m j δ hδ hmax k).map
    (DoubleTwistSharpCapPi1.cutMap m (capFactorSide j)).continuous).cast
      (DoubleTwistSharpCapPi1.cutMap_base m (capFactorSide j)).symm rfl

/- The actual based reference loop retains the original annularly moved accesses. -/
def capSharpReferenceLoop (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) :
    Path (DoubleTwistSharpCapOpenCover.basePoint m (capFactorSide j))
      (DoubleTwistSharpCapOpenCover.basePoint m (capFactorSide j)) :=
  (capSharpMappedAccess m j δ hδ (hmax.trans (min_le_left _ _)) j).trans
    ((capSharpReferencePath m j δ hδ hmax).trans
      (capSharpMappedAccess m j δ hδ (hmax.trans (min_le_left _ _)) (capNextCut j)).symm)

def capSharpReferenceClass (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) :
    FundamentalGroup (DoubleTwistSharpCapOpenCover.CapFactor m (capFactorSide j))
      (DoubleTwistSharpCapOpenCover.basePoint m (capFactorSide j)) :=
  FundamentalGroup.fromPath ⟦capSharpReferenceLoop m j δ hδ hmax⟧

/- A computed actual reference class. The reversed endpoint/start product
comes from genuine native path multiplication and the actual upper homotopy. -/
set_option backward.isDefEq.respectTransparency false in
theorem capSharpReferenceClass_access_word (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) :
    capSharpReferenceClass m j δ hδ hmax =
      FundamentalGroup.mapOfEq (DoubleTwistSharpCapPi1.cutMap m (capFactorSide j))
        (DoubleTwistSharpCapPi1.cutMap_base m (capFactorSide j))
          ((capOriginalAccessWord m j (capNextCut j))⁻¹ * capOriginalAccessWord m j j) := by
  have h := word_reference_access_difference
    (DoubleTwistSharpCapPi1.cutMap m (capFactorSide j))
    (DoubleTwistSharpCapPi1.cutMap_base m (capFactorSide j))
    (cutPlaneAccess m δ hδ (hmax.trans (min_le_left _ _)) j)
    (capMappedPlaneAccess m j δ hδ (hmax.trans (min_le_left _ _)) j)
    (cutPlaneAccess m δ hδ (hmax.trans (min_le_left _ _)) (capNextCut j))
    (capMappedPlaneAccess m j δ hδ (hmax.trans (min_le_left _ _)) (capNextCut j))
    (capSharpReferencePath m j δ hδ hmax)
    (capSharpReferencePath_homotopic_cut_access m j δ hδ hmax)
  change capSharpReferenceClass m j δ hδ hmax =
    (FundamentalGroup.mapOfEq (DoubleTwistSharpCapPi1.cutMap m (capFactorSide j))
      (DoubleTwistSharpCapPi1.cutMap_base m (capFactorSide j))
        (capExtendedAccessDifferenceClass m j δ hδ (hmax.trans (min_le_left _ _)) (capNextCut j)))⁻¹ *
    FundamentalGroup.mapOfEq (DoubleTwistSharpCapPi1.cutMap m (capFactorSide j))
      (DoubleTwistSharpCapPi1.cutMap_base m (capFactorSide j))
        (capExtendedAccessDifferenceClass m j δ hδ (hmax.trans (min_le_left _ _)) j) at h
  rw [capExtendedAccessDifferenceClass_word, capExtendedAccessDifferenceClass_word] at h
  simpa only [map_mul, map_inv] using h

/- These four gate words are geometric access-difference outputs in the exact
chronological source order. They are not supplied as certificate fields. -/
def capPlanarReferenceWord (m : ℕ) : Fin 4 → PlaneGroup :=
  ![(meridianClass 1 * meridianClass 2) ^ (m : ℤ),
    (meridianClass 0 * meridianClass 1) ^ (m : ℤ),
    (meridianClass 1 * meridianClass 2) ^ (-(m : ℤ)),
    (meridianClass 0 * meridianClass 1) ^ (-(m : ℤ))]

theorem capOriginalAccessWord_endpoint_product (m : ℕ) (j : Fin 4) :
    (capOriginalAccessWord m j (capNextCut j))⁻¹ * capOriginalAccessWord m j j =
      capPlanarReferenceWord m j := by
  fin_cases j
  · change (((meridianClass 1 * meridianClass 2) ^ (-(m : ℤ)))⁻¹ * (1 : PlaneGroup)) =
      (meridianClass 1 * meridianClass 2) ^ (m : ℤ)
    rw [zpow_neg, inv_inv, mul_one]
  · change (((meridianClass 0 * meridianClass 1) ^ (-(m : ℤ)))⁻¹ * (1 : PlaneGroup)) =
      (meridianClass 0 * meridianClass 1) ^ (m : ℤ)
    rw [zpow_neg, inv_inv, mul_one]
  · change ((1 : PlaneGroup)⁻¹ * (meridianClass 1 * meridianClass 2) ^ (-(m : ℤ))) =
      (meridianClass 1 * meridianClass 2) ^ (-(m : ℤ))
    rw [inv_one, one_mul]
  · change ((1 : PlaneGroup)⁻¹ * (meridianClass 0 * meridianClass 1) ^ (-(m : ℤ))) =
      (meridianClass 0 * meridianClass 1) ^ (-(m : ℤ))
    rw [inv_one, one_mul]

theorem capSharpReferenceClass_word (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) :
    capSharpReferenceClass m j δ hδ hmax =
      FundamentalGroup.mapOfEq (DoubleTwistSharpCapPi1.cutMap m (capFactorSide j))
        (DoubleTwistSharpCapPi1.cutMap_base m (capFactorSide j)) (capPlanarReferenceWord m j) := by
  rw [capSharpReferenceClass_access_word, capOriginalAccessWord_endpoint_product]



/- Literal original cover basepoint in the chronological factor. -/
def capOriginalBasePoint (m : ℕ) (j : Fin 4) : CapOriginalFactor m j :=
  ⟨coverBasePoint m, by
    by_cases hj : j = 0 ∨ j = 2
    · rw [capOriginalRegion, ite_eq_left hj]
      exact (coverBasePoint_mem_intersection m).2
    · rw [capOriginalRegion, ite_eq_right hj]
      exact (coverBasePoint_mem_intersection m).1⟩

/- Actual ORIGINAL plane inclusion into the chronological factor. -/
def capOriginalCutMap (m : ℕ) (j : Fin 4) : C(PuncturedPlane, CapOriginalFactor m j) where
  toFun p := ⟨planeSpatialMap m p, by
    by_cases hj : j = 0 ∨ j = 2
    · rw [capOriginalRegion, ite_eq_left hj]
      change cutAxis m - 1 < cutAxis m
      linarith
    · rw [capOriginalRegion, ite_eq_right hj]
      change cutAxis m < cutAxis m + 1
      linarith⟩
  continuous_toFun := (planeSpatialMap m).continuous.subtype_mk _

theorem capOriginalCutMap_base (m : ℕ) (j : Fin 4) :
    capOriginalCutMap m j DoubleTwistOverlapRetraction.planeBasePoint = capOriginalBasePoint m j := by
  apply Subtype.ext
  exact planeSpatialMap_base m

/- Genuine ORIGINAL cut naturality: the actual annular action is retained before
the actual sharp cut inclusion. This is equality of literal continuous maps. -/
set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
theorem capSharpOriginalCutMap_eq_annular (m : ℕ) (j : Fin 4) :
    (capSharpHomeomorph m j : C(CapOriginalFactor m j, DoubleTwistSharpCapOpenCover.CapFactor m (capFactorSide j))).comp (capOriginalCutMap m j) =
      (DoubleTwistSharpCapPi1.cutMap m (capFactorSide j)).comp
        (capPlaneUntwist m j : C(PuncturedPlane, PuncturedPlane)) := by
  apply ContinuousMap.ext
  intro p
  apply Subtype.ext
  apply Subtype.ext
  change (capSharpHomeomorph m j (capOriginalCutMap m j p)).val.val = _
  rw [capSharpHomeomorph_coordinates]
  by_cases hj : j = 0 ∨ j = 2
  · simp only [capUntwist, ite_eq_left hj, capPlaneUntwist]
    change DoubleTwistCapCornerStraightening.allCornerStraightening m
      (lForward m (cutSpace m p.val)) = cutSpace m (lBoundary m p.val)
    rw [lForward_cut_formula]
    exact DoubleTwistCapCornerStraightening.allCornerStraightening_cut m _ rfl
  · simp only [capUntwist, ite_eq_right hj, capPlaneUntwist]
    change DoubleTwistCapCornerStraightening.allCornerStraightening m
      (kForward m (cutSpace m p.val)) = cutSpace m (kBoundary m p.val)
    rw [kForward_cut_formula]
    exact DoubleTwistCapCornerStraightening.allCornerStraightening_cut m _ rfl

theorem capSharpHomeomorph_basePoint (m : ℕ) (j : Fin 4) :
    capSharpHomeomorph m j (capOriginalBasePoint m j) =
      DoubleTwistSharpCapOpenCover.basePoint m (capFactorSide j) := by
  have h := DFunLike.congr_fun (capSharpOriginalCutMap_eq_annular m j)
    DoubleTwistOverlapRetraction.planeBasePoint
  change capSharpHomeomorph m j (capOriginalCutMap m j DoubleTwistOverlapRetraction.planeBasePoint) =
    DoubleTwistSharpCapPi1.cutMap m (capFactorSide j)
      (capPlaneUntwist m j DoubleTwistOverlapRetraction.planeBasePoint) at h
  rw [capOriginalCutMap_base, capPlaneUntwist_basePoint, DoubleTwistSharpCapPi1.cutMap_base] at h
  exact h

/- Frozen actual F2 normalization, with precisely the frozen original quarter meridians. -/
theorem capSharpCutFree_meridian (m : ℕ) (s : Fin 2) (k : Fin 4) :
    DoubleTwistSharpCapPi1.cutPi1EquivFree m s
      (FundamentalGroup.mapOfEq (DoubleTwistSharpCapPi1.cutMap m s)
        (DoubleTwistSharpCapPi1.cutMap_base m s) (meridianClass k)) =
      DoubleTwistSharpCapPi1.normalizedCutWord s k :=
  DoubleTwistSharpCapPi1.cutPi1EquivFree_cutMeridian m s k

def capFreeReferenceWord (m : ℕ) : Fin 4 → FreeGroup (Fin 2) :=
  ![((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) ^ (m : ℤ),
    (FreeGroup.of 0 * FreeGroup.of 1) ^ (m : ℤ),
    ((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) ^ (-(m : ℤ)),
    (FreeGroup.of 0 * FreeGroup.of 1) ^ (-(m : ℤ))]

set_option backward.isDefEq.respectTransparency false in
theorem capSharpReferenceClass_free_word (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) :
    DoubleTwistSharpCapPi1.cutPi1EquivFree m (capFactorSide j)
      (capSharpReferenceClass m j δ hδ hmax) = capFreeReferenceWord m j := by
  rw [capSharpReferenceClass_word]
  fin_cases j
  · change DoubleTwistSharpCapPi1.cutPi1EquivFree m 1
      (FundamentalGroup.mapOfEq (DoubleTwistSharpCapPi1.cutMap m 1)
        (DoubleTwistSharpCapPi1.cutMap_base m 1) ((meridianClass 1 * meridianClass 2) ^ (m : ℤ))) = _
    rw [map_zpow, map_zpow, map_mul, map_mul, capSharpCutFree_meridian, capSharpCutFree_meridian]
    rfl
  · change DoubleTwistSharpCapPi1.cutPi1EquivFree m 0
      (FundamentalGroup.mapOfEq (DoubleTwistSharpCapPi1.cutMap m 0)
        (DoubleTwistSharpCapPi1.cutMap_base m 0) ((meridianClass 0 * meridianClass 1) ^ (m : ℤ))) = _
    rw [map_zpow, map_zpow, map_mul, map_mul, capSharpCutFree_meridian, capSharpCutFree_meridian]
    rfl
  · change DoubleTwistSharpCapPi1.cutPi1EquivFree m 1
      (FundamentalGroup.mapOfEq (DoubleTwistSharpCapPi1.cutMap m 1)
        (DoubleTwistSharpCapPi1.cutMap_base m 1) ((meridianClass 1 * meridianClass 2) ^ (-(m : ℤ)))) = _
    rw [map_zpow, map_zpow, map_mul, map_mul, capSharpCutFree_meridian, capSharpCutFree_meridian]
    rfl
  · change DoubleTwistSharpCapPi1.cutPi1EquivFree m 0
      (FundamentalGroup.mapOfEq (DoubleTwistSharpCapPi1.cutMap m 0)
        (DoubleTwistSharpCapPi1.cutMap_base m 0) ((meridianClass 0 * meridianClass 1) ^ (-(m : ℤ)))) = _
    rw [map_zpow, map_zpow, map_mul, map_mul, capSharpCutFree_meridian, capSharpCutFree_meridian]
    rfl



/- The literal ORIGINAL access is lifted to the actual original factor. -/
def capOriginalFactorAccess (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (k : Fin 4) :
    Path (capOriginalBasePoint m j)
      (capOriginalCutMap m j (capEndpointPlane m δ hδ hmax k)) :=
  ((cutPlaneAccess m δ hδ hmax k).map (capOriginalCutMap m j).continuous).cast
    (capOriginalCutMap_base m j).symm rfl

/- Genuine factor path; source and target are the original signed endpoints. -/
def capOriginalFactorReferencePath (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) :
    Path (capOriginalCutMap m j (capEndpointPlane m δ hδ (hmax.trans (min_le_left _ _)) j))
      (capOriginalCutMap m j
        (capEndpointPlane m δ hδ (hmax.trans (min_le_left _ _)) (capNextCut j))) where
  toFun := capReferenceFactorMap m j δ hδ hmax
  continuous_toFun := (capReferenceFactorMap m j δ hδ hmax).continuous
  source' := by
    apply Subtype.ext
    change capReferenceSpatialPath m j δ hδ hmax 0 = _
    rw [Path.source]
    exact (diagramParallelMap_cut m δ hδ (hmax.trans (min_le_left _ _)) j).symm
  target' := by
    apply Subtype.ext
    change capReferenceSpatialPath m j δ hδ hmax 1 = _
    rw [Path.target]
    exact (diagramParallelMap_cut m δ hδ (hmax.trans (min_le_left _ _)) (capNextCut j)).symm

def capOriginalFactorReferenceLoop (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) :
    Path (capOriginalBasePoint m j) (capOriginalBasePoint m j) :=
  (capOriginalFactorAccess m j δ hδ (hmax.trans (min_le_left _ _)) j).trans
    ((capOriginalFactorReferencePath m j δ hδ hmax).trans
      (capOriginalFactorAccess m j δ hδ (hmax.trans (min_le_left _ _)) (capNextCut j)).symm)

def capOriginalFactorReferenceClass (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) :
    FundamentalGroup (CapOriginalFactor m j) (capOriginalBasePoint m j) :=
  FundamentalGroup.fromPath ⟦capOriginalFactorReferenceLoop m j δ hδ hmax⟧

theorem capSharpOriginalCutMap_endpoint (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (k : Fin 4) :
    capSharpHomeomorph m j (capOriginalCutMap m j (capEndpointPlane m δ hδ hmax k)) =
      DoubleTwistSharpCapPi1.cutMap m (capFactorSide j) (capEndpointPlane m δ hδ hmax k) := by
  have h := DFunLike.congr_fun (capSharpOriginalCutMap_eq_annular m j)
    (capEndpointPlane m δ hδ hmax k)
  change capSharpHomeomorph m j (capOriginalCutMap m j (capEndpointPlane m δ hδ hmax k)) =
    DoubleTwistSharpCapPi1.cutMap m (capFactorSide j)
      (capPlaneUntwist m j (capEndpointPlane m δ hδ hmax k)) at h
  rw [capPlaneUntwist_endpoint_fixed] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
theorem capOriginalFactorAccess_sharp (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (k : Fin 4) :
    (((capOriginalFactorAccess m j δ hδ hmax k).map (capSharpHomeomorph m j).continuous).cast
      (capSharpHomeomorph_basePoint m j).symm
      (capSharpOriginalCutMap_endpoint m j δ hδ hmax k).symm) =
        capSharpMappedAccess m j δ hδ hmax k := by
  apply Path.ext
  funext t
  exact DFunLike.congr_fun (capSharpOriginalCutMap_eq_annular m j)
    (cutPlaneAccess m δ hδ hmax k t)

theorem capOriginalFactorReferencePath_sharp (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) :
    (((capOriginalFactorReferencePath m j δ hδ hmax).map (capSharpHomeomorph m j).continuous).cast
      (capSharpOriginalCutMap_endpoint m j δ hδ (hmax.trans (min_le_left _ _)) j).symm
      (capSharpOriginalCutMap_endpoint m j δ hδ (hmax.trans (min_le_left _ _)) (capNextCut j)).symm) =
        capSharpReferencePath m j δ hδ hmax := by
  apply Path.ext
  funext t
  rfl

/- The WHOLE original factor loop maps to the already-computed actual sharp loop.
All basedpoint and signed endpoint casts are literal and explicit. -/
set_option backward.isDefEq.respectTransparency false in
theorem capOriginalFactorReferenceLoop_sharp (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) :
    (((capOriginalFactorReferenceLoop m j δ hδ hmax).map (capSharpHomeomorph m j).continuous).cast
      (capSharpHomeomorph_basePoint m j).symm (capSharpHomeomorph_basePoint m j).symm) =
        capSharpReferenceLoop m j δ hδ hmax := by
  unfold capOriginalFactorReferenceLoop capSharpReferenceLoop
  rw [Path.map_trans, Path.map_trans]
  rw [Path.cast_trans _ _ (capSharpHomeomorph_basePoint m j).symm
    (capSharpOriginalCutMap_endpoint m j δ hδ (hmax.trans (min_le_left _ _)) j).symm
    (capSharpHomeomorph_basePoint m j).symm]
  rw [Path.cast_trans _ _
    (capSharpOriginalCutMap_endpoint m j δ hδ (hmax.trans (min_le_left _ _)) j).symm
    (capSharpOriginalCutMap_endpoint m j δ hδ (hmax.trans (min_le_left _ _)) (capNextCut j)).symm
    (capSharpHomeomorph_basePoint m j).symm]
  rw [← Path.map_symm, Path.cast_symm, capOriginalFactorAccess_sharp,
    capOriginalFactorReferencePath_sharp, capOriginalFactorAccess_sharp]

set_option backward.isDefEq.respectTransparency false in
theorem capOriginalFactorReferenceClass_sharp (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) :
    FundamentalGroup.mapOfEq
      (capSharpHomeomorph m j :
        C(CapOriginalFactor m j, DoubleTwistSharpCapOpenCover.CapFactor m (capFactorSide j)))
      (capSharpHomeomorph_basePoint m j) (capOriginalFactorReferenceClass m j δ hδ hmax) =
        capSharpReferenceClass m j δ hδ hmax := by
  rw [capOriginalFactorReferenceClass, word_mapOfEq_loop, capOriginalFactorReferenceLoop_sharp]
  rfl

/- Actual original factor reference loop, in the actual sharp F2 coordinates. -/
theorem capOriginalFactorReferenceClass_free_word (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) :
    DoubleTwistSharpCapPi1.cutPi1EquivFree m (capFactorSide j)
      (FundamentalGroup.mapOfEq
        (capSharpHomeomorph m j :
          C(CapOriginalFactor m j, DoubleTwistSharpCapOpenCover.CapFactor m (capFactorSide j)))
        (capSharpHomeomorph_basePoint m j) (capOriginalFactorReferenceClass m j δ hδ hmax)) =
      capFreeReferenceWord m j := by
  rw [capOriginalFactorReferenceClass_sharp]
  exact capSharpReferenceClass_free_word m j δ hδ hmax



/- Native basepoint equality transport; used only at the actual frozen sharp
basepoints, with their proved equality. No geometric equivalence is an input. -/
private def word_basedEquivOfEq {Y G : Type} [TopologicalSpace Y] [Group G]
    {b b' : Y} (h : b = b') (E : FundamentalGroup Y b ≃* G) :
    FundamentalGroup Y b' ≃* G := by
  rw [← h]
  exact E

private theorem word_transportedEquiv_mapOfEq {X Y G : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [Group G] {a : X} {b b' : Y} (h : b = b')
    (E : FundamentalGroup Y b ≃* G) (f : C(X, Y)) (hf : f a = b)
    (r : FundamentalGroup X a) :
    word_basedEquivOfEq h E (FundamentalGroup.mapOfEq f (hf.trans h) r) =
      E (FundamentalGroup.mapOfEq f hf r) := by
  cases h
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem word_leftSharpFrozen_map {X : Type} [TopologicalSpace X] (m : ℕ) {a : X}
    (f : C(X, DoubleTwistCapCornerStraightening.LeftSharpFactor m))
    (hf : f a = DoubleTwistSharpCapOpenCover.basePoint m 0) (g : FundamentalGroup X a) :
    DoubleTwistSharpCapPi1.leftSharpFrozenBasePi1EquivFree m
      (FundamentalGroup.mapOfEq f (hf.trans (DoubleTwistSharpCapOpenCover.basePoint_left m)) g) =
      DoubleTwistSharpCapPi1.cutPi1EquivFree m 0 (FundamentalGroup.mapOfEq f hf g) := by
  change word_basedEquivOfEq (DoubleTwistSharpCapOpenCover.basePoint_left m)
    (DoubleTwistSharpCapPi1.cutPi1EquivFree m 0)
    (FundamentalGroup.mapOfEq f (hf.trans (DoubleTwistSharpCapOpenCover.basePoint_left m)) g) = _
  exact word_transportedEquiv_mapOfEq _ _ _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem word_rightSharpFrozen_map {X : Type} [TopologicalSpace X] (m : ℕ) {a : X}
    (f : C(X, DoubleTwistCapCornerStraightening.RightSharpFactor m))
    (hf : f a = DoubleTwistSharpCapOpenCover.basePoint m 1) (g : FundamentalGroup X a) :
    DoubleTwistSharpCapPi1.rightSharpFrozenBasePi1EquivFree m
      (FundamentalGroup.mapOfEq f (hf.trans (DoubleTwistSharpCapOpenCover.basePoint_right m)) g) =
      DoubleTwistSharpCapPi1.cutPi1EquivFree m 1 (FundamentalGroup.mapOfEq f hf g) := by
  change word_basedEquivOfEq (DoubleTwistSharpCapOpenCover.basePoint_right m)
    (DoubleTwistSharpCapPi1.cutPi1EquivFree m 1)
    (FundamentalGroup.mapOfEq f (hf.trans (DoubleTwistSharpCapOpenCover.basePoint_right m)) g) = _
  exact word_transportedEquiv_mapOfEq _ _ _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem word_originalLeft_free_open (m : ℕ)
    (g : FundamentalGroup (LeftFactor m) (leftBasePoint m)) :
    DoubleTwistSharpCapPi1.originalLeftPi1EquivFree m g =
      DoubleTwistSharpCapPi1.cutPi1EquivFree m 0
        (FundamentalGroup.mapOfEq
          (DoubleTwistCapCornerStraightening.leftSharpHomeomorph m :
            C(LeftFactor m, DoubleTwistCapCornerStraightening.LeftSharpFactor m))
          ((DoubleTwistCapCornerStraightening.leftSharpHomeomorph_basePoint m).trans
            (DoubleTwistSharpCapOpenCover.basePoint_left m).symm) g) := by
  change DoubleTwistSharpCapPi1.leftSharpFrozenBasePi1EquivFree m
    (DoubleTwistCapCornerStraightening.leftSharpGroupEquiv m g) = _
  rw [DoubleTwistCapCornerStraightening.leftSharpGroupEquiv_apply]
  exact word_leftSharpFrozen_map m _ _ g

set_option backward.isDefEq.respectTransparency false in
private theorem word_originalRight_free_open (m : ℕ)
    (g : FundamentalGroup (RightFactor m) (rightBasePoint m)) :
    DoubleTwistSharpCapPi1.originalRightPi1EquivFree m g =
      DoubleTwistSharpCapPi1.cutPi1EquivFree m 1
        (FundamentalGroup.mapOfEq
          (DoubleTwistCapCornerStraightening.rightSharpHomeomorph m :
            C(RightFactor m, DoubleTwistCapCornerStraightening.RightSharpFactor m))
          ((DoubleTwistCapCornerStraightening.rightSharpHomeomorph_basePoint m).trans
            (DoubleTwistSharpCapOpenCover.basePoint_right m).symm) g) := by
  change DoubleTwistSharpCapPi1.rightSharpFrozenBasePi1EquivFree m
    (DoubleTwistCapCornerStraightening.rightSharpGroupEquiv m g) = _
  rw [DoubleTwistCapCornerStraightening.rightSharpGroupEquiv_apply]
  exact word_rightSharpFrozen_map m _ _ g

set_option maxRecDepth 2048 in
private theorem capSharpHomeomorph_zero (m : ℕ) :
    capSharpHomeomorph m 0 = DoubleTwistCapCornerStraightening.rightSharpHomeomorph m := by
  apply Homeomorph.ext
  intro p
  apply Subtype.ext
  apply Subtype.ext
  rw [capSharpHomeomorph_coordinates]
  rfl

set_option maxRecDepth 2048 in
private theorem capSharpHomeomorph_one (m : ℕ) :
    capSharpHomeomorph m 1 = DoubleTwistCapCornerStraightening.leftSharpHomeomorph m := by
  apply Homeomorph.ext
  intro p
  apply Subtype.ext
  apply Subtype.ext
  rw [capSharpHomeomorph_coordinates]
  rfl

set_option maxRecDepth 2048 in
private theorem capSharpHomeomorph_two (m : ℕ) :
    capSharpHomeomorph m 2 = DoubleTwistCapCornerStraightening.rightSharpHomeomorph m := by
  apply Homeomorph.ext
  intro p
  apply Subtype.ext
  apply Subtype.ext
  rw [capSharpHomeomorph_coordinates]
  rfl

set_option maxRecDepth 2048 in
private theorem capSharpHomeomorph_three (m : ℕ) :
    capSharpHomeomorph m 3 = DoubleTwistCapCornerStraightening.leftSharpHomeomorph m := by
  apply Homeomorph.ext
  intro p
  apply Subtype.ext
  apply Subtype.ext
  rw [capSharpHomeomorph_coordinates]
  rfl

/- Actual original-frozen F2 coordinates, not an independent presentation alias. -/
set_option backward.isDefEq.respectTransparency false in
theorem capOriginalReference_free_zero (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m 0) :
    DoubleTwistSharpCapPi1.originalRightPi1EquivFree m
      (capOriginalFactorReferenceClass m 0 δ hδ hmax) = capFreeReferenceWord m 0 := by
  rw [word_originalRight_free_open]
  have h := capOriginalFactorReferenceClass_free_word m 0 δ hδ hmax
  have hc := congrArg
    (fun E : RightFactor m ≃ₜ DoubleTwistCapCornerStraightening.RightSharpFactor m =>
      (E : C(RightFactor m, DoubleTwistCapCornerStraightening.RightSharpFactor m)))
    (capSharpHomeomorph_zero m)
  have hg := word_mapOfEq_congr hc (capSharpHomeomorph_basePoint m 0)
    ((DoubleTwistCapCornerStraightening.rightSharpHomeomorph_basePoint m).trans
      (DoubleTwistSharpCapOpenCover.basePoint_right m).symm)
    (capOriginalFactorReferenceClass m 0 δ hδ hmax)
  exact (congrArg (DoubleTwistSharpCapPi1.cutPi1EquivFree m 1) hg).symm.trans h

set_option backward.isDefEq.respectTransparency false in
theorem capOriginalReference_free_one (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m 1) :
    DoubleTwistSharpCapPi1.originalLeftPi1EquivFree m
      (capOriginalFactorReferenceClass m 1 δ hδ hmax) = capFreeReferenceWord m 1 := by
  rw [word_originalLeft_free_open]
  have h := capOriginalFactorReferenceClass_free_word m 1 δ hδ hmax
  have hc := congrArg
    (fun E : LeftFactor m ≃ₜ DoubleTwistCapCornerStraightening.LeftSharpFactor m =>
      (E : C(LeftFactor m, DoubleTwistCapCornerStraightening.LeftSharpFactor m)))
    (capSharpHomeomorph_one m)
  have hg := word_mapOfEq_congr hc (capSharpHomeomorph_basePoint m 1)
    ((DoubleTwistCapCornerStraightening.leftSharpHomeomorph_basePoint m).trans
      (DoubleTwistSharpCapOpenCover.basePoint_left m).symm)
    (capOriginalFactorReferenceClass m 1 δ hδ hmax)
  exact (congrArg (DoubleTwistSharpCapPi1.cutPi1EquivFree m 0) hg).symm.trans h

set_option backward.isDefEq.respectTransparency false in
theorem capOriginalReference_free_two (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m 2) :
    DoubleTwistSharpCapPi1.originalRightPi1EquivFree m
      (capOriginalFactorReferenceClass m 2 δ hδ hmax) = capFreeReferenceWord m 2 := by
  rw [word_originalRight_free_open]
  have h := capOriginalFactorReferenceClass_free_word m 2 δ hδ hmax
  have hc := congrArg
    (fun E : RightFactor m ≃ₜ DoubleTwistCapCornerStraightening.RightSharpFactor m =>
      (E : C(RightFactor m, DoubleTwistCapCornerStraightening.RightSharpFactor m)))
    (capSharpHomeomorph_two m)
  have hg := word_mapOfEq_congr hc (capSharpHomeomorph_basePoint m 2)
    ((DoubleTwistCapCornerStraightening.rightSharpHomeomorph_basePoint m).trans
      (DoubleTwistSharpCapOpenCover.basePoint_right m).symm)
    (capOriginalFactorReferenceClass m 2 δ hδ hmax)
  exact (congrArg (DoubleTwistSharpCapPi1.cutPi1EquivFree m 1) hg).symm.trans h

set_option backward.isDefEq.respectTransparency false in
theorem capOriginalReference_free_three (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m 3) :
    DoubleTwistSharpCapPi1.originalLeftPi1EquivFree m
      (capOriginalFactorReferenceClass m 3 δ hδ hmax) = capFreeReferenceWord m 3 := by
  rw [word_originalLeft_free_open]
  have h := capOriginalFactorReferenceClass_free_word m 3 δ hδ hmax
  have hc := congrArg
    (fun E : LeftFactor m ≃ₜ DoubleTwistCapCornerStraightening.LeftSharpFactor m =>
      (E : C(LeftFactor m, DoubleTwistCapCornerStraightening.LeftSharpFactor m)))
    (capSharpHomeomorph_three m)
  have hg := word_mapOfEq_congr hc (capSharpHomeomorph_basePoint m 3)
    ((DoubleTwistCapCornerStraightening.leftSharpHomeomorph_basePoint m).trans
      (DoubleTwistSharpCapOpenCover.basePoint_left m).symm)
    (capOriginalFactorReferenceClass m 3 δ hδ hmax)
  exact (congrArg (DoubleTwistSharpCapPi1.cutPi1EquivFree m 0) hg).symm.trans h



private theorem word_presented_of_map (m : ℕ)
    (f : Fin 2 → DoubleTwistComplementPushout.CutGenerator) (i : Fin 2) :
    PresentedGroup.mk (DoubleTwistComplementPushout.cutRelations m)
      (FreeGroup.map f (FreeGroup.of i)) = PresentedGroup.of (f i) := by
  rw [FreeGroup.map.of]
  rfl

private theorem word_presented_positive_gate (m : ℕ)
    (f : Fin 2 → DoubleTwistComplementPushout.CutGenerator) (n : ℤ) :
    PresentedGroup.mk (DoubleTwistComplementPushout.cutRelations m)
      (FreeGroup.map f ((FreeGroup.of 0 * FreeGroup.of 1) ^ n)) =
        ((PresentedGroup.of (f 0) : DoubleTwistComplementPushout.CutPresented m) *
          PresentedGroup.of (f 1)) ^ n := by
  rw [map_zpow, map_zpow, map_mul, map_mul, word_presented_of_map, word_presented_of_map]

private theorem word_presented_negative_gate (m : ℕ)
    (f : Fin 2 → DoubleTwistComplementPushout.CutGenerator) (n : ℤ) :
    PresentedGroup.mk (DoubleTwistComplementPushout.cutRelations m)
      (FreeGroup.map f (((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) ^ n)) =
        ((PresentedGroup.of (f 0) : DoubleTwistComplementPushout.CutPresented m)⁻¹ *
          (PresentedGroup.of (f 1))⁻¹) ^ n := by
  rw [map_zpow, map_zpow, map_mul, map_mul, map_inv, map_inv, map_inv, map_inv,
    word_presented_of_map, word_presented_of_map]

def capPresentedReferenceWord (m : ℕ) : Fin 4 → DoubleTwistComplementPushout.CutPresented m :=
  ![(DoubleTwistPresentationComparison.cutQ m) ^ (m : ℤ),
    (DoubleTwistPresentationComparison.cutP m) ^ (m : ℤ),
    (DoubleTwistPresentationComparison.cutQ m) ^ (-(m : ℤ)),
    (DoubleTwistPresentationComparison.cutP m) ^ (-(m : ℤ))]

/- The genuine original-factor classes now have their actual quotient images.
Spatial inclusion/naturality is the next step, not silently identified here. -/
theorem capOriginalReference_cut_zero (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m 0) :
    DoubleTwistComplementPushout.rightToPresented m
      (capOriginalFactorReferenceClass m 0 δ hδ hmax) = capPresentedReferenceWord m 0 := by
  change PresentedGroup.mk (DoubleTwistComplementPushout.cutRelations m)
    (FreeGroup.map Sum.inr (DoubleTwistSharpCapPi1.originalRightPi1EquivFree m
      (capOriginalFactorReferenceClass m 0 δ hδ hmax))) = _
  rw [capOriginalReference_free_zero]
  change PresentedGroup.mk (DoubleTwistComplementPushout.cutRelations m)
    (FreeGroup.map Sum.inr (((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) ^ (m : ℤ))) = _
  exact word_presented_negative_gate m Sum.inr (m : ℤ)

theorem capOriginalReference_cut_one (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m 1) :
    DoubleTwistComplementPushout.leftToPresented m
      (capOriginalFactorReferenceClass m 1 δ hδ hmax) = capPresentedReferenceWord m 1 := by
  change PresentedGroup.mk (DoubleTwistComplementPushout.cutRelations m)
    (FreeGroup.map Sum.inl (DoubleTwistSharpCapPi1.originalLeftPi1EquivFree m
      (capOriginalFactorReferenceClass m 1 δ hδ hmax))) = _
  rw [capOriginalReference_free_one]
  change PresentedGroup.mk (DoubleTwistComplementPushout.cutRelations m)
    (FreeGroup.map Sum.inl ((FreeGroup.of 0 * FreeGroup.of 1) ^ (m : ℤ))) = _
  exact word_presented_positive_gate m Sum.inl (m : ℤ)

theorem capOriginalReference_cut_two (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m 2) :
    DoubleTwistComplementPushout.rightToPresented m
      (capOriginalFactorReferenceClass m 2 δ hδ hmax) = capPresentedReferenceWord m 2 := by
  change PresentedGroup.mk (DoubleTwistComplementPushout.cutRelations m)
    (FreeGroup.map Sum.inr (DoubleTwistSharpCapPi1.originalRightPi1EquivFree m
      (capOriginalFactorReferenceClass m 2 δ hδ hmax))) = _
  rw [capOriginalReference_free_two]
  change PresentedGroup.mk (DoubleTwistComplementPushout.cutRelations m)
    (FreeGroup.map Sum.inr (((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) ^ (-(m : ℤ)))) = _
  exact word_presented_negative_gate m Sum.inr (-(m : ℤ))

theorem capOriginalReference_cut_three (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m 3) :
    DoubleTwistComplementPushout.leftToPresented m
      (capOriginalFactorReferenceClass m 3 δ hδ hmax) = capPresentedReferenceWord m 3 := by
  change PresentedGroup.mk (DoubleTwistComplementPushout.cutRelations m)
    (FreeGroup.map Sum.inl (DoubleTwistSharpCapPi1.originalLeftPi1EquivFree m
      (capOriginalFactorReferenceClass m 3 δ hδ hmax))) = _
  rw [capOriginalReference_free_three]
  change PresentedGroup.mk (DoubleTwistComplementPushout.cutRelations m)
    (FreeGroup.map Sum.inl ((FreeGroup.of 0 * FreeGroup.of 1) ^ (-(m : ℤ)))) = _
  exact word_presented_positive_gate m Sum.inl (-(m : ℤ))



def capFactorToSpatialMap (m : ℕ) (j : Fin 4) : C(CapOriginalFactor m j, SpatialComplement m) :=
  ⟨Subtype.val, continuous_subtype_val⟩

theorem capFactorToSpatialMap_base (m : ℕ) (j : Fin 4) :
    capFactorToSpatialMap m j (capOriginalBasePoint m j) = coverBasePoint m := rfl

theorem capOriginalCutMap_spatial (m : ℕ) (j : Fin 4) :
    (capFactorToSpatialMap m j).comp (capOriginalCutMap m j) = planeSpatialMap m := rfl

set_option backward.isDefEq.respectTransparency false in
theorem capOriginalFactorAccess_spatial (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ cutAccessRadiusBound m) (k : Fin 4) :
    (((capOriginalFactorAccess m j δ hδ hmax k).map (capFactorToSpatialMap m j).continuous).cast
      (capFactorToSpatialMap_base m j).symm (diagramParallelMap_cut m δ hδ hmax k).symm) =
      (((cutPlaneAccess m δ hδ hmax k).map (planeSpatialMap m).continuous).cast
        (planeSpatialMap_base m).symm (diagramParallelMap_cut m δ hδ hmax k).symm) := by
  apply Path.ext
  funext t
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem capOriginalFactorReferencePath_spatial (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) :
    (((capOriginalFactorReferencePath m j δ hδ hmax).map (capFactorToSpatialMap m j).continuous).cast
      (diagramParallelMap_cut m δ hδ (hmax.trans (min_le_left _ _)) j).symm
      (diagramParallelMap_cut m δ hδ (hmax.trans (min_le_left _ _)) (capNextCut j)).symm) =
      capReferenceSpatialPath m j δ hδ hmax := by
  apply Path.ext
  funext t
  rfl

/- The actual spatial reference loop uses the LITERAL j0 Trace access, even on
the final closing cap. All other cuts keep the original index-dependent prefix. -/
def capReferenceSpatialLoop (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) : Path (coverBasePoint m) (coverBasePoint m) :=
  (capSpatialAccess m δ hδ (hmax.trans (min_le_left _ _)) j).trans
    ((capReferenceSpatialPath m j δ hδ hmax).trans
      (capSpatialAccess m δ hδ (hmax.trans (min_le_left _ _)) (capNextCut j)).symm)

def capReferenceSpatialClass (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) :
    FundamentalGroup (SpatialComplement m) (coverBasePoint m) :=
  FundamentalGroup.fromPath ⟦capReferenceSpatialLoop m j δ hδ hmax⟧

private def capMappedReferenceSpatialLoop (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) : Path (coverBasePoint m) (coverBasePoint m) :=
  let a := ((cutPlaneAccess m δ hδ (hmax.trans (min_le_left _ _)) j).map
    (planeSpatialMap m).continuous).cast (planeSpatialMap_base m).symm
      (diagramParallelMap_cut m δ hδ (hmax.trans (min_le_left _ _)) j).symm
  let b := ((cutPlaneAccess m δ hδ (hmax.trans (min_le_left _ _)) (capNextCut j)).map
    (planeSpatialMap m).continuous).cast (planeSpatialMap_base m).symm
      (diagramParallelMap_cut m δ hδ (hmax.trans (min_le_left _ _)) (capNextCut j)).symm
  a.trans ((capReferenceSpatialPath m j δ hδ hmax).trans b.symm)

set_option backward.isDefEq.respectTransparency false in
private theorem capOriginalFactorReferenceLoop_spatial_mapped (m : ℕ) (j : Fin 4) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ capReferenceRadiusBound m j) :
    (((capOriginalFactorReferenceLoop m j δ hδ hmax).map (capFactorToSpatialMap m j).continuous).cast
      (capFactorToSpatialMap_base m j).symm (capFactorToSpatialMap_base m j).symm) =
      capMappedReferenceSpatialLoop m j δ hδ hmax := by
  unfold capOriginalFactorReferenceLoop capMappedReferenceSpatialLoop
  rw [Path.map_trans, Path.map_trans]
  rw [Path.cast_trans _ _ (capFactorToSpatialMap_base m j).symm
    (diagramParallelMap_cut m δ hδ (hmax.trans (min_le_left _ _)) j).symm
    (capFactorToSpatialMap_base m j).symm]
  rw [Path.cast_trans _ _
    (diagramParallelMap_cut m δ hδ (hmax.trans (min_le_left _ _)) j).symm
    (diagramParallelMap_cut m δ hδ (hmax.trans (min_le_left _ _)) (capNextCut j)).symm
    (capFactorToSpatialMap_base m j).symm]
  rw [← Path.map_symm, Path.cast_symm, capOriginalFactorAccess_spatial,
    capOriginalFactorReferencePath_spatial, capOriginalFactorAccess_spatial]

private theorem capMappedReferenceSpatialLoop_homotopic_literal (m : ℕ) (j : Fin 4) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ capReferenceRadiusBound m j) :
    (capMappedReferenceSpatialLoop m j δ hδ hmax).Homotopic
      (capReferenceSpatialLoop m j δ hδ hmax) :=
  (capSpatialAccess_homotopic_mapped m δ hδ (hmax.trans (min_le_left _ _)) j).symm.hcomp
    ((Path.Homotopic.refl (capReferenceSpatialPath m j δ hδ hmax)).hcomp
      (capSpatialAccess_homotopic_mapped m δ hδ (hmax.trans (min_le_left _ _)) (capNextCut j)).symm.symm₂)

set_option backward.isDefEq.respectTransparency false in
theorem capOriginalFactorReferenceClass_spatial (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) :
    FundamentalGroup.mapOfEq (capFactorToSpatialMap m j) (capFactorToSpatialMap_base m j)
      (capOriginalFactorReferenceClass m j δ hδ hmax) =
      capReferenceSpatialClass m j δ hδ hmax := by
  rw [capOriginalFactorReferenceClass, word_mapOfEq_loop, capOriginalFactorReferenceLoop_spatial_mapped]
  exact congrArg FundamentalGroup.fromPath
    (Quotient.sound (capMappedReferenceSpatialLoop_homotopic_literal m j δ hδ hmax))



set_option backward.isDefEq.respectTransparency false in
private theorem capReferenceSpatialClass_zero_right (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m 0) :
    capReferenceSpatialClass m 0 δ hδ hmax =
      DoubleTwistComplementPushout.rightToSpatial m (capOriginalFactorReferenceClass m 0 δ hδ hmax) := by
  have h := capOriginalFactorReferenceClass_spatial m 0 δ hδ hmax
  change FundamentalGroup.mapOfEq
    (KnotHolonomy.Topology.BasedVanKampen.ambientMap (rightRegion m)) rfl
    (capOriginalFactorReferenceClass m 0 δ hδ hmax) = _ at h
  rw [word_mapOfEq_rfl_apply] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
private theorem capReferenceSpatialClass_one_left (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m 1) :
    capReferenceSpatialClass m 1 δ hδ hmax =
      DoubleTwistComplementPushout.leftToSpatial m (capOriginalFactorReferenceClass m 1 δ hδ hmax) := by
  have h := capOriginalFactorReferenceClass_spatial m 1 δ hδ hmax
  change FundamentalGroup.mapOfEq
    (KnotHolonomy.Topology.BasedVanKampen.ambientMap (leftRegion m)) rfl
    (capOriginalFactorReferenceClass m 1 δ hδ hmax) = _ at h
  rw [word_mapOfEq_rfl_apply] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
private theorem capReferenceSpatialClass_two_right (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m 2) :
    capReferenceSpatialClass m 2 δ hδ hmax =
      DoubleTwistComplementPushout.rightToSpatial m (capOriginalFactorReferenceClass m 2 δ hδ hmax) := by
  have h := capOriginalFactorReferenceClass_spatial m 2 δ hδ hmax
  change FundamentalGroup.mapOfEq
    (KnotHolonomy.Topology.BasedVanKampen.ambientMap (rightRegion m)) rfl
    (capOriginalFactorReferenceClass m 2 δ hδ hmax) = _ at h
  rw [word_mapOfEq_rfl_apply] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
private theorem capReferenceSpatialClass_three_left (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m 3) :
    capReferenceSpatialClass m 3 δ hδ hmax =
      DoubleTwistComplementPushout.leftToSpatial m (capOriginalFactorReferenceClass m 3 δ hδ hmax) := by
  have h := capOriginalFactorReferenceClass_spatial m 3 δ hδ hmax
  change FundamentalGroup.mapOfEq
    (KnotHolonomy.Topology.BasedVanKampen.ambientMap (leftRegion m)) rfl
    (capOriginalFactorReferenceClass m 3 δ hδ hmax) = _ at h
  rw [word_mapOfEq_rfl_apply] at h
  exact h.symm

/- The actual SPATIAL reference gates, with the exact original accesses and
the genuine existing whole-complement quotient equivalence. -/
theorem capReferenceSpatialClass_cut_zero (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m 0) :
    DoubleTwistComplementPushout.spatialPi1EquivCutPresented m
      (capReferenceSpatialClass m 0 δ hδ hmax) = capPresentedReferenceWord m 0 := by
  change DoubleTwistComplementPushout.spatialToPresented m _ = _
  rw [capReferenceSpatialClass_zero_right]
  exact (DFunLike.congr_fun (DoubleTwistComplementPushout.spatialToPresented_right m)
    (capOriginalFactorReferenceClass m 0 δ hδ hmax)).trans
      (capOriginalReference_cut_zero m δ hδ hmax)

theorem capReferenceSpatialClass_cut_one (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m 1) :
    DoubleTwistComplementPushout.spatialPi1EquivCutPresented m
      (capReferenceSpatialClass m 1 δ hδ hmax) = capPresentedReferenceWord m 1 := by
  change DoubleTwistComplementPushout.spatialToPresented m _ = _
  rw [capReferenceSpatialClass_one_left]
  exact (DFunLike.congr_fun (DoubleTwistComplementPushout.spatialToPresented_left m)
    (capOriginalFactorReferenceClass m 1 δ hδ hmax)).trans
      (capOriginalReference_cut_one m δ hδ hmax)

theorem capReferenceSpatialClass_cut_two (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m 2) :
    DoubleTwistComplementPushout.spatialPi1EquivCutPresented m
      (capReferenceSpatialClass m 2 δ hδ hmax) = capPresentedReferenceWord m 2 := by
  change DoubleTwistComplementPushout.spatialToPresented m _ = _
  rw [capReferenceSpatialClass_two_right]
  exact (DFunLike.congr_fun (DoubleTwistComplementPushout.spatialToPresented_right m)
    (capOriginalFactorReferenceClass m 2 δ hδ hmax)).trans
      (capOriginalReference_cut_two m δ hδ hmax)

theorem capReferenceSpatialClass_cut_three (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m 3) :
    DoubleTwistComplementPushout.spatialPi1EquivCutPresented m
      (capReferenceSpatialClass m 3 δ hδ hmax) = capPresentedReferenceWord m 3 := by
  change DoubleTwistComplementPushout.spatialToPresented m _ = _
  rw [capReferenceSpatialClass_three_left]
  exact (DFunLike.congr_fun (DoubleTwistComplementPushout.spatialToPresented_left m)
    (capOriginalFactorReferenceClass m 3 δ hδ hmax)).trans
      (capOriginalReference_cut_three m δ hδ hmax)

theorem capReferenceSpatialClass_cut_word (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capReferenceRadiusBound m j) :
    DoubleTwistComplementPushout.spatialPi1EquivCutPresented m
      (capReferenceSpatialClass m j δ hδ hmax) = capPresentedReferenceWord m j := by
  fin_cases j
  · exact capReferenceSpatialClass_cut_zero m δ hδ hmax
  · exact capReferenceSpatialClass_cut_one m δ hδ hmax
  · exact capReferenceSpatialClass_cut_two m δ hδ hmax
  · exact capReferenceSpatialClass_cut_three m δ hδ hmax



theorem capRawLocalCoordinates_spatial_one (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) :
    capLocalSpatialMap m j (capRawLocalCoordinates m j δ hδ hmax 1) =
      diagramParallelMap m δ hδ (hmax.trans (capGeometryRadiusBound_le_trace m j))
        (cutSource m (capNextCut j)) := by
  simpa only [Path.target] using capRawLocalCoordinates_spatial m j δ hδ hmax 1

set_option backward.isDefEq.respectTransparency false in
theorem capRawLocalPath_spatial (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) :
    (((capRawLocalPath m j δ hδ hmax).map (capLocalSpatialMap m j).continuous).cast
      (capRawLocalCoordinates_spatial_zero m j δ hδ hmax).symm
      (capRawLocalCoordinates_spatial_one m j δ hδ hmax).symm) =
        rawCapSpatialPath m δ hδ (hmax.trans (capGeometryRadiusBound_le_trace m j)) j := by
  apply Path.ext
  funext t
  exact capRawLocalCoordinates_spatial m j δ hδ hmax t

set_option backward.isDefEq.respectTransparency false in
theorem capReferenceLocalPath_spatial (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) :
    (((capReferenceLocalPath m j δ hδ hmax).map (capLocalSpatialMap m j).continuous).cast
      (capRawLocalCoordinates_spatial_zero m j δ hδ hmax).symm
      (capRawLocalCoordinates_spatial_one m j δ hδ hmax).symm) =
        capReferenceSpatialPath m j δ hδ (hmax.trans (capGeometryRadiusBound_le_reference m j)) := by
  apply Path.ext
  funext t
  apply Subtype.ext
  exact capReferenceLocalCoordinates_spatial m j δ hδ hmax t

def capDifferenceSpatialLoop (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) :
    Path (diagramParallelMap m δ hδ (hmax.trans (capGeometryRadiusBound_le_trace m j)) (cutSource m j))
      (diagramParallelMap m δ hδ (hmax.trans (capGeometryRadiusBound_le_trace m j)) (cutSource m j)) :=
  (rawCapSpatialPath m δ hδ (hmax.trans (capGeometryRadiusBound_le_trace m j)) j).trans
    (capReferenceSpatialPath m j δ hδ (hmax.trans (capGeometryRadiusBound_le_reference m j))).symm

def capDifferenceSpatialClass (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) :
    FundamentalGroup (SpatialComplement m)
      (diagramParallelMap m δ hδ (hmax.trans (capGeometryRadiusBound_le_trace m j)) (cutSource m j)) :=
  FundamentalGroup.fromPath ⟦capDifferenceSpatialLoop m j δ hδ hmax⟧

set_option backward.isDefEq.respectTransparency false in
theorem capDifferenceLocalLoop_spatial (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) :
    (((capDifferenceLocalLoop m j δ hδ hmax).map (capLocalSpatialMap m j).continuous).cast
      (capRawLocalCoordinates_spatial_zero m j δ hδ hmax).symm
      (capRawLocalCoordinates_spatial_zero m j δ hδ hmax).symm) =
        capDifferenceSpatialLoop m j δ hδ hmax := by
  unfold capDifferenceLocalLoop capDifferenceSpatialLoop
  rw [Path.map_trans, Path.cast_trans _ _
    (capRawLocalCoordinates_spatial_zero m j δ hδ hmax).symm
    (capRawLocalCoordinates_spatial_one m j δ hδ hmax).symm
    (capRawLocalCoordinates_spatial_zero m j δ hδ hmax).symm]
  rw [← Path.map_symm, Path.cast_symm, capRawLocalPath_spatial, capReferenceLocalPath_spatial]

set_option backward.isDefEq.respectTransparency false in
theorem capDifferenceLocalClass_spatial (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) :
    FundamentalGroup.mapOfEq (capLocalSpatialMap m j)
      (capRawLocalCoordinates_spatial_zero m j δ hδ hmax)
      (capDifferenceLocalClass m j δ hδ hmax) =
        capDifferenceSpatialClass m j δ hδ hmax := by
  rw [capDifferenceLocalClass, word_mapOfEq_loop, capDifferenceLocalLoop_spatial]
  rfl

/-- The original CCW cut classes, corrected by the ACTUAL normal orientation signs. -/
def capPositiveSpatialMeridian (m : ℕ) (j : Fin 4) :
    FundamentalGroup (SpatialComplement m) (coverBasePoint m) :=
  DoubleTwistComplementPushout.spatialCutMeridian m j ^ cutExponent j

/-- This global access keeps the ORIGINAL nonlocal prefix and then the literal
fixed-nonzero-normal clock/radial/phase trace inside the same actual factor tube. -/
def capPositiveNormalAccess (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) :
    Path (coverBasePoint m) (capLocalSpatialMap m j (capLocalNormalPoint m j)) :=
  (capSpatialAccess m δ hδ (hmax.trans (capGeometryRadiusBound_le_cut m j)) j).trans
    (((capLocalAccessToNormal m j (capRawLocalCoordinates m j δ hδ hmax 0)).map
      (capLocalSpatialMap m j).continuous).cast
        (capRawLocalCoordinates_spatial_zero m j δ hδ hmax).symm rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem capSignedCutLocalClass_positive_normal (m : ℕ) (j : Fin 4) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ capGeometryRadiusBound m j) :
    (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (capLocalAccessToNormal m j (capRawLocalCoordinates m j δ hδ hmax 0))).symm
        (capLocalNormalClass m j) = capSignedCutLocalClass m j δ hδ hmax ^ cutExponent j := by
  let p := capLocalAccessToNormal m j (capRawLocalCoordinates m j δ hδ hmax 0)
  let q := capSignedCutLocalTrace m j δ hδ hmax
  have hk := capSignedCutLocalTrace_normalization m j δ hδ hmax
  have hback : capSignedCutLocalClass m j δ hδ hmax =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm
        (capLocalNormalClass m j ^ cutExponent j) := by
    apply (FundamentalGroup.fundamentalGroupMulEquivOfPath q).injective
    rw [MulEquiv.apply_symm_apply]
    exact hk
  have hkp : FundamentalGroup.fundamentalGroupMulEquivOfPath p
      (capSignedCutLocalClass m j δ hδ hmax) = capLocalNormalClass m j ^ cutExponent j := by
    rw [hback, ← cap_two_trace_normal_power_transport m j p q (cutExponent j),
      MulEquiv.apply_symm_apply]
  apply (FundamentalGroup.fundamentalGroupMulEquivOfPath p).injective
  rw [MulEquiv.apply_symm_apply, map_zpow, hkp, ← zpow_mul, cutExponent_sq, zpow_one]

set_option backward.isDefEq.respectTransparency false in
/-- Actual positive local normal circle, via its literal global access, is
[mu0, mu1^-1, mu2, mu3^-1]. There is no orientation-to-pi1 assertion input. -/
theorem capPositiveNormalAccess_transports (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) :
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (capPositiveNormalAccess m j δ hδ hmax)).symm
      (FundamentalGroup.mapOfEq (capLocalSpatialMap m j) rfl (capLocalNormalClass m j)) =
        capPositiveSpatialMeridian m j := by
  unfold capPositiveNormalAccess
  rw [word_basedTransport_trans_equiv]
  change (FundamentalGroup.fundamentalGroupMulEquivOfPath
    (capSpatialAccess m δ hδ (hmax.trans (capGeometryRadiusBound_le_cut m j)) j)).symm
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath
        (((capLocalAccessToNormal m j (capRawLocalCoordinates m j δ hδ hmax 0)).map
          (capLocalSpatialMap m j).continuous).cast
            (capRawLocalCoordinates_spatial_zero m j δ hδ hmax).symm rfl)).symm
          (FundamentalGroup.mapOfEq (capLocalSpatialMap m j) rfl (capLocalNormalClass m j))) = _
  have hn := word_basedPathTransport_symm_mapOfEq (capLocalSpatialMap m j)
    (capLocalAccessToNormal m j (capRawLocalCoordinates m j δ hδ hmax 0))
    (capRawLocalCoordinates_spatial_zero m j δ hδ hmax) rfl (capLocalNormalClass m j)
  rw [← hn, capSignedCutLocalClass_positive_normal,
    map_zpow, map_zpow, capSignedCutLocalClass_based_spatial_meridian]
  rfl

theorem capDifferenceSpatialClass_based_positive_power (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) :
    (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (capSpatialAccess m δ hδ (hmax.trans (capGeometryRadiusBound_le_cut m j)) j)).symm
        (capDifferenceSpatialClass m j δ hδ hmax) =
      capPositiveSpatialMeridian m j ^ capNormalInteger m j δ hδ hmax := by
  rw [← capDifferenceLocalClass_spatial, capDifferenceLocalClass_based_spatial_power]
  exact zpow_mul (DoubleTwistComplementPushout.spatialCutMeridian m j)
    (cutExponent j) (capNormalInteger m j δ hδ hmax)

def capRawSpatialLoop (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) : Path (coverBasePoint m) (coverBasePoint m) :=
  (capSpatialAccess m δ hδ (hmax.trans (capGeometryRadiusBound_le_cut m j)) j).trans
    ((rawCapSpatialPath m δ hδ (hmax.trans (capGeometryRadiusBound_le_trace m j)) j).trans
      (capSpatialAccess m δ hδ (hmax.trans (capGeometryRadiusBound_le_cut m j)) (capNextCut j)).symm)

def capRawSpatialClass (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) :
    FundamentalGroup (SpatialComplement m) (coverBasePoint m) :=
  FundamentalGroup.fromPath ⟦capRawSpatialLoop m j δ hδ hmax⟧

set_option backward.isDefEq.respectTransparency false in
private theorem word_raw_reference_difference {X : Type} [TopologicalSpace X]
    {a x y : X} (α : Path a x) (β : Path a y) (raw ref : Path x y) :
    FundamentalGroup.fromPath ⟦α.trans (raw.trans β.symm)⟧ =
      FundamentalGroup.fromPath ⟦α.trans (ref.trans β.symm)⟧ *
        (FundamentalGroup.fundamentalGroupMulEquivOfPath α).symm
          (FundamentalGroup.fromPath ⟦raw.trans ref.symm⟧) := by
  rw [word_pathTransport_symm_loop]
  let A := KnotHolonomy.Topology.DisconnectedVanKampen.pathArrow α
  let B := KnotHolonomy.Topology.DisconnectedVanKampen.pathArrow β
  let R := KnotHolonomy.Topology.DisconnectedVanKampen.pathArrow raw
  let F := KnotHolonomy.Topology.DisconnectedVanKampen.pathArrow ref
  change A ≫ (R ≫ Groupoid.inv B) =
    (A ≫ ((R ≫ Groupoid.inv F) ≫ Groupoid.inv A)) ≫ (A ≫ (F ≫ Groupoid.inv B))
  simp [Groupoid.inv_eq_inv, Category.assoc]

/-- The ACTUAL cap identity with the actual normal-loop exponent.
Native multiplication is reversed path concatenation. -/
theorem capRawSpatialClass_reference_normal_power (m : ℕ) (j : Fin 4) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ capGeometryRadiusBound m j) :
    capRawSpatialClass m j δ hδ hmax =
      capReferenceSpatialClass m j δ hδ (hmax.trans (capGeometryRadiusBound_le_reference m j)) *
        capPositiveSpatialMeridian m j ^ capNormalInteger m j δ hδ hmax := by
  rw [← capDifferenceSpatialClass_based_positive_power]
  exact word_raw_reference_difference _ _ _ _



open DoubleTwistPresentationComparison

/-- Computed ORIGINAL CCW generators, before correcting the negative cut tangents. -/
def capPresentedCCWMeridian (m : ℕ) : Fin 4 → DoubleTwistComplementPushout.CutPresented m :=
  ![cutA m, cutB m,
    (cutP m) ^ (m : ℤ) * (cutB m)⁻¹ * (cutP m) ^ (-(m : ℤ)),
    (cutP m) ^ (m : ℤ) * (cutA m)⁻¹ * (cutP m) ^ (-(m : ℤ))]

theorem spatialCutMeridian_cut_word (m : ℕ) (j : Fin 4) :
    DoubleTwistComplementPushout.spatialPi1EquivCutPresented m
      (DoubleTwistComplementPushout.spatialCutMeridian m j) = capPresentedCCWMeridian m j := by
  rw [DoubleTwistComplementPushout.spatialPi1EquivCutPresented_cut, actualLeftWord_eq_word]
  fin_cases j <;>
    simp only [DoubleTwistCutBoundaryWords.originalLeftCutWord, capPresentedCCWMeridian,
      Matrix.cons_val_zero', Matrix.cons_val_succ', map_mul, map_zpow, map_inv,
      word_presented_of_map, cutA, cutB, cutP]

/-- The four actual POSITIVE normal meridians in the actual quotient. -/
def capPresentedPositiveMeridian (m : ℕ) : Fin 4 → DoubleTwistComplementPushout.CutPresented m :=
  ![cutA m, (cutB m)⁻¹,
    (cutP m) ^ (m : ℤ) * (cutB m)⁻¹ * (cutP m) ^ (-(m : ℤ)), (cutD m)⁻¹]

theorem capPositiveSpatialMeridian_cut_word (m : ℕ) (j : Fin 4) :
    DoubleTwistComplementPushout.spatialPi1EquivCutPresented m (capPositiveSpatialMeridian m j) =
      capPresentedPositiveMeridian m j := by
  rw [capPositiveSpatialMeridian, map_zpow, spatialCutMeridian_cut_word]
  fin_cases j
  · simp [capPresentedCCWMeridian, capPresentedPositiveMeridian, cutExponent]
  · simp [capPresentedCCWMeridian, capPresentedPositiveMeridian, cutExponent]
  · simp [capPresentedCCWMeridian, capPresentedPositiveMeridian, cutExponent]
  · change ((cutP m) ^ (m : ℤ) * (cutA m)⁻¹ * (cutP m) ^ (-(m : ℤ))) ^ (-1 : ℤ) = (cutD m)⁻¹
    simp only [zpow_neg, zpow_natCast]
    rw [cut_relation3, zpow_one]

/-- Exact original cap word with its actual locally computed integer.
Neither the exponent nor the meridian transport is supplied as an assumption. -/
theorem capRawSpatialClass_cut_word (m : ℕ) (j : Fin 4) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ capGeometryRadiusBound m j) :
    DoubleTwistComplementPushout.spatialPi1EquivCutPresented m (capRawSpatialClass m j δ hδ hmax) =
      capPresentedReferenceWord m j *
        capPresentedPositiveMeridian m j ^ capNormalInteger m j δ hδ hmax := by
  rw [capRawSpatialClass_reference_normal_power, map_mul, map_zpow,
    capReferenceSpatialClass_cut_word, capPositiveSpatialMeridian_cut_word]

/-- Actual quotient relations identify successive positive normal meridians
under the ACTUAL gate words; there is no free-group centralizer argument. -/
theorem capPresentedPositiveMeridian_next_zero (m : ℕ) :
    capPresentedPositiveMeridian m 1 =
      capPresentedReferenceWord m 0 * capPresentedPositiveMeridian m 0 *
        (capPresentedReferenceWord m 0)⁻¹ := by
  change (cutB m)⁻¹ = (cutQ m) ^ (m : ℤ) * cutA m * ((cutQ m) ^ (m : ℤ))⁻¹
  rw [cut_relation1, ← cut_relation0]
  simp only [zpow_natCast]
  group

theorem capPresentedPositiveMeridian_next_one (m : ℕ) :
    capPresentedPositiveMeridian m 2 =
      capPresentedReferenceWord m 1 * capPresentedPositiveMeridian m 1 *
        (capPresentedReferenceWord m 1)⁻¹ := by
  change (cutP m) ^ (m : ℤ) * (cutB m)⁻¹ * (cutP m) ^ (-(m : ℤ)) =
    (cutP m) ^ (m : ℤ) * (cutB m)⁻¹ * ((cutP m) ^ (m : ℤ))⁻¹
  rw [zpow_neg]

theorem capPresentedPositiveMeridian_next_two (m : ℕ) :
    capPresentedPositiveMeridian m 3 =
      capPresentedReferenceWord m 2 * capPresentedPositiveMeridian m 2 *
        (capPresentedReferenceWord m 2)⁻¹ := by
  change (cutD m)⁻¹ = (cutQ m) ^ (-(m : ℤ)) *
    ((cutP m) ^ (m : ℤ) * (cutB m)⁻¹ * (cutP m) ^ (-(m : ℤ))) *
      ((cutQ m) ^ (-(m : ℤ)))⁻¹
  simp only [zpow_neg, zpow_natCast]
  rw [cut_relation2]
  group

private theorem word_conjugate_zpow {G : Type*} [Group G] (g x : G) (e : ℤ) :
    (g * x * g⁻¹) ^ e = g * x ^ e * g⁻¹ := by
  simpa only [MulAut.conj_apply] using (map_zpow (MulAut.conj g) x e).symm

private theorem word_normal_move {G : Type*} [Group G] (g x y : G) (e : ℤ)
    (h : y = g * x * g⁻¹) : y ^ e * g = g * x ^ e := by
  rw [h, word_conjugate_zpow]
  group

private theorem word_two_normal_blocks {G : Type*} [Group G] (g h x y : G) (a b : ℤ)
    (hy : y = h * x * h⁻¹) :
    (g * y ^ a) * (h * x ^ b) = (g * h) * x ^ (a + b) := by
  calc
    (g * y ^ a) * (h * x ^ b) = g * (y ^ a * h) * x ^ b := by group
    _ = g * (h * x ^ a) * x ^ b := by rw [word_normal_move h x y a hy]
    _ = (g * h) * x ^ (a + b) := by rw [zpow_add]; group

/-- The literal native H3 H2 H1 H0 product. All exponents use POSITIVE
normal winding, so the actual cut CCW signs have already been discharged. -/
theorem capFourNormalBlocks_word (m : ℕ) (e0 e1 e2 e3 : ℤ) :
    ((capPresentedReferenceWord m 3 * capPresentedPositiveMeridian m 3 ^ e3) *
      (capPresentedReferenceWord m 2 * capPresentedPositiveMeridian m 2 ^ e2) *
      (capPresentedReferenceWord m 1 * capPresentedPositiveMeridian m 1 ^ e1) *
      (capPresentedReferenceWord m 0 * capPresentedPositiveMeridian m 0 ^ e0)) =
    DoubleTwistParallelFraming.modelCutWord m * (cutA m) ^ (e0 + e1 + e2 + e3) := by
  rw [word_two_normal_blocks _ _ _ _ e3 e2 (capPresentedPositiveMeridian_next_two m),
    word_two_normal_blocks _ _ _ _ (e3 + e2) e1 (capPresentedPositiveMeridian_next_one m),
    word_two_normal_blocks _ _ _ _ (e3 + e2 + e1) e0 (capPresentedPositiveMeridian_next_zero m)]
  have hg : capPresentedReferenceWord m 3 * capPresentedReferenceWord m 2 *
      capPresentedReferenceWord m 1 * capPresentedReferenceWord m 0 =
        DoubleTwistParallelFraming.modelCutWord m := by
    change (cutP m) ^ (-(m : ℤ)) * (cutQ m) ^ (-(m : ℤ)) *
      (cutP m) ^ (m : ℤ) * (cutQ m) ^ (m : ℤ) = _
    simpa only [zpow_neg, zpow_natCast] using DoubleTwistParallelFraming.reversed_gate_product m
  rw [hg]
  change DoubleTwistParallelFraming.modelCutWord m * (cutA m) ^ (e3 + e2 + e1 + e0) = _
  congr 2
  omega



/-- A positive common radius for the four ACTUAL factor-tube windows. -/
def wordRadiusBound (m : ℕ) : ℝ :=
  min (capGeometryRadiusBound m 0) (min (capGeometryRadiusBound m 1)
    (min (capGeometryRadiusBound m 2) (capGeometryRadiusBound m 3)))

theorem wordRadiusBound_pos (m : ℕ) : 0 < wordRadiusBound m :=
  lt_min (capGeometryRadiusBound_pos m 0) (lt_min (capGeometryRadiusBound_pos m 1)
    (lt_min (capGeometryRadiusBound_pos m 2) (capGeometryRadiusBound_pos m 3)))

theorem wordRadiusBound_le_cap (m : ℕ) (j : Fin 4) :
    wordRadiusBound m ≤ capGeometryRadiusBound m j := by
  fin_cases j
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

theorem wordRadiusBound_le_trace (m : ℕ) : wordRadiusBound m ≤ parallelRadiusBound m :=
  (wordRadiusBound_le_cap m 0).trans (capGeometryRadiusBound_le_trace m 0)

/-- The chronological source loop j0 -> j1 -> j2 -> j3 -> j0. -/
def capFullSourceLoop (m : ℕ) : Path (cutSource m 0) (cutSource m 0) :=
  (((capSourcePath m 0).trans (capSourcePath m 1)).trans (capSourcePath m 2)).trans
    (capSourcePath m 3)

private def capClockExpMap (m : ℕ) : C(ℝ, Circle) :=
  ⟨fun t => Circle.exp (2 * Real.pi / period m * t), by fun_prop⟩

/-- A real lift of the four original clock pieces, ending one FULL period later. -/
private def capFullClockPath (m : ℕ) : Path (cutClock m 0) (period m + cutClock m 0) :=
  (((Path.segment (cutClock m 0) (cutClock m 1)).trans
    (Path.segment (cutClock m 1) (cutClock m 2))).trans
      (Path.segment (cutClock m 2) (cutClock m 3))).trans
        (Path.segment (cutClock m 3) (period m + cutClock m 0))

private theorem capClockExpMap_period (m : ℕ) :
    capClockExpMap m (period m + cutClock m 0) = cutSource m 0 := by
  change Circle.exp (2 * Real.pi / period m * (period m + cutClock m 0)) =
    Circle.exp (2 * Real.pi / period m * cutClock m 0)
  simpa only [add_comm] using
    (AddCircle.scaled_exp_map_periodic (T := period m) (cutClock m 0))

private theorem capClockSegment_zero (m : ℕ) :
    (Path.segment (cutClock m 0) (cutClock m 1)).map (capClockExpMap m).continuous =
      capSourcePath m 0 := by
  apply Path.ext
  funext t
  change Circle.exp (2 * Real.pi / period m * (Path.segment (cutClock m 0) (cutClock m 1) t)) =
    Circle.exp (2 * Real.pi / period m * capClockAt m 0 t)
  rw [Path.segment_apply, AffineMap.lineMap_apply_ring]
  rfl

private theorem capClockSegment_one (m : ℕ) :
    (Path.segment (cutClock m 1) (cutClock m 2)).map (capClockExpMap m).continuous =
      capSourcePath m 1 := by
  apply Path.ext
  funext t
  change Circle.exp (2 * Real.pi / period m * (Path.segment (cutClock m 1) (cutClock m 2) t)) =
    Circle.exp (2 * Real.pi / period m * capClockAt m 1 t)
  rw [Path.segment_apply, AffineMap.lineMap_apply_ring]
  rfl

private theorem capClockSegment_two (m : ℕ) :
    (Path.segment (cutClock m 2) (cutClock m 3)).map (capClockExpMap m).continuous =
      capSourcePath m 2 := by
  apply Path.ext
  funext t
  change Circle.exp (2 * Real.pi / period m * (Path.segment (cutClock m 2) (cutClock m 3) t)) =
    Circle.exp (2 * Real.pi / period m * capClockAt m 2 t)
  rw [Path.segment_apply, AffineMap.lineMap_apply_ring]
  rfl

private theorem capClockSegment_three (m : ℕ) :
    (((Path.segment (cutClock m 3) (period m + cutClock m 0)).map
      (capClockExpMap m).continuous).cast rfl (capClockExpMap_period m).symm) =
        capSourcePath m 3 := by
  apply Path.ext
  funext t
  change Circle.exp (2 * Real.pi / period m * (Path.segment (cutClock m 3) (period m + cutClock m 0) t)) =
    Circle.exp (2 * Real.pi / period m * capClockAt m 3 t)
  rw [Path.segment_apply, AffineMap.lineMap_apply_ring]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem capFullClockPath_source (m : ℕ) :
    (((capFullClockPath m).map (capClockExpMap m).continuous).cast
      rfl (capClockExpMap_period m).symm) = capFullSourceLoop m := by
  unfold capFullClockPath capFullSourceLoop
  rw [Path.map_trans, Path.map_trans, Path.map_trans,
    Path.cast_trans _ _ rfl rfl (capClockExpMap_period m).symm]
  simp only [Path.cast_rfl_rfl]
  rw [capClockSegment_zero, capClockSegment_one, capClockSegment_two, capClockSegment_three]

private def capOneTurnSourceLoop (m : ℕ) : Path (cutSource m 0) (cutSource m 0) :=
  ((positiveLoop.map (diagramSourceRotation m).continuous).cast
    (diagramSourceRotation_base m).symm (diagramSourceRotation_base m).symm)

private theorem capStraightClockPath_source (m : ℕ) :
    (((Path.segment (cutClock m 0) (period m + cutClock m 0)).map
      (capClockExpMap m).continuous).cast rfl (capClockExpMap_period m).symm) =
        capOneTurnSourceLoop m := by
  apply Path.ext
  funext t
  change Circle.exp (2 * Real.pi / period m *
      (Path.segment (cutClock m 0) (period m + cutClock m 0) t)) =
    cutSource m 0 * positiveLoop t
  rw [positiveLoop_apply]
  change Circle.exp _ = Circle.exp (2 * Real.pi / period m * cutClock m 0) *
    Circle.exp (2 * Real.pi * (t : ℝ))
  rw [← Circle.exp_add]
  congr 1
  rw [Path.segment_apply, AffineMap.lineMap_apply_ring]
  field_simp [(period_pos m).ne']
  ring

/-- Actual endpoint-fixed reparametrization, through a real lift; no source-order assumption. -/
theorem capFullSourceLoop_homotopic_oneTurn (m : ℕ) :
    (capFullSourceLoop m).Homotopic (capOneTurnSourceLoop m) := by
  have h := SimplyConnectedSpace.paths_homotopic
    (capFullClockPath m) (Path.segment (cutClock m 0) (period m + cutClock m 0))
  have hs := (h.map (capClockExpMap m)).pathCast rfl (capClockExpMap_period m).symm
  rw [capFullClockPath_source, capStraightClockPath_source] at hs
  exact hs

theorem capFullSourceLoop_class (m : ℕ) :
    FundamentalGroup.fromPath ⟦capFullSourceLoop m⟧ = diagramSourceClass m := by
  rw [diagramSourceClass, positiveClass, word_mapOfEq_loop]
  exact congrArg FundamentalGroup.fromPath (Quotient.sound (capFullSourceLoop_homotopic_oneTurn m))

set_option backward.isDefEq.respectTransparency false in
private theorem word_four_based_caps {X : Type} [TopologicalSpace X]
    {a x0 x1 x2 x3 : X} (α0 : Path a x0) (α1 : Path a x1) (α2 : Path a x2) (α3 : Path a x3)
    (r0 : Path x0 x1) (r1 : Path x1 x2) (r2 : Path x2 x3) (r3 : Path x3 x0) :
    (FundamentalGroup.fundamentalGroupMulEquivOfPath α0).symm
      (FundamentalGroup.fromPath ⟦((r0.trans r1).trans r2).trans r3⟧) =
      FundamentalGroup.fromPath ⟦α3.trans (r3.trans α0.symm)⟧ *
        FundamentalGroup.fromPath ⟦α2.trans (r2.trans α3.symm)⟧ *
        FundamentalGroup.fromPath ⟦α1.trans (r1.trans α2.symm)⟧ *
        FundamentalGroup.fromPath ⟦α0.trans (r0.trans α1.symm)⟧ := by
  rw [word_pathTransport_symm_loop]
  let A0 := KnotHolonomy.Topology.DisconnectedVanKampen.pathArrow α0
  let A1 := KnotHolonomy.Topology.DisconnectedVanKampen.pathArrow α1
  let A2 := KnotHolonomy.Topology.DisconnectedVanKampen.pathArrow α2
  let A3 := KnotHolonomy.Topology.DisconnectedVanKampen.pathArrow α3
  let R0 := KnotHolonomy.Topology.DisconnectedVanKampen.pathArrow r0
  let R1 := KnotHolonomy.Topology.DisconnectedVanKampen.pathArrow r1
  let R2 := KnotHolonomy.Topology.DisconnectedVanKampen.pathArrow r2
  let R3 := KnotHolonomy.Topology.DisconnectedVanKampen.pathArrow r3
  change A0 ≫ ((((R0 ≫ R1) ≫ R2) ≫ R3) ≫ Groupoid.inv A0) =
    (A0 ≫ (R0 ≫ Groupoid.inv A1)) ≫
      ((A1 ≫ (R1 ≫ Groupoid.inv A2)) ≫
        ((A2 ≫ (R2 ≫ Groupoid.inv A3)) ≫ (A3 ≫ (R3 ≫ Groupoid.inv A0))))
  simp [Groupoid.inv_eq_inv, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The ORIGINAL diagram parallel class is the literal native H3 H2 H1 H0. -/
theorem diagramSpatialClass_four_caps (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ wordRadiusBound m) :
    diagramSpatialClass m δ hδ (hmax.trans (wordRadiusBound_le_trace m)) =
      capRawSpatialClass m 3 δ hδ (hmax.trans (wordRadiusBound_le_cap m 3)) *
      capRawSpatialClass m 2 δ hδ (hmax.trans (wordRadiusBound_le_cap m 2)) *
      capRawSpatialClass m 1 δ hδ (hmax.trans (wordRadiusBound_le_cap m 1)) *
      capRawSpatialClass m 0 δ hδ (hmax.trans (wordRadiusBound_le_cap m 0)) := by
  have hc := congrArg
    (fun g => FundamentalGroup.mapOfEq (diagramParallelMap m δ hδ
      (hmax.trans (wordRadiusBound_le_trace m))) rfl g) (capFullSourceLoop_class m)
  rw [word_mapOfEq_loop, word_mapOfEq_rfl_apply] at hc
  simp only [Path.cast_rfl_rfl] at hc
  unfold capFullSourceLoop at hc
  rw [Path.map_trans, Path.map_trans, Path.map_trans] at hc
  unfold diagramSpatialClass
  rw [← hc]
  exact word_four_based_caps
    (capSpatialAccess m δ hδ ((hmax.trans (wordRadiusBound_le_cap m 0)).trans
      (capGeometryRadiusBound_le_cut m 0)) 0)
    (capSpatialAccess m δ hδ ((hmax.trans (wordRadiusBound_le_cap m 0)).trans
      (capGeometryRadiusBound_le_cut m 0)) 1)
    (capSpatialAccess m δ hδ ((hmax.trans (wordRadiusBound_le_cap m 0)).trans
      (capGeometryRadiusBound_le_cut m 0)) 2)
    (capSpatialAccess m δ hδ ((hmax.trans (wordRadiusBound_le_cap m 0)).trans
      (capGeometryRadiusBound_le_cut m 0)) 3)
    (rawCapSpatialPath m δ hδ (hmax.trans (wordRadiusBound_le_trace m)) 0)
    (rawCapSpatialPath m δ hδ (hmax.trans (wordRadiusBound_le_trace m)) 1)
    (rawCapSpatialPath m δ hδ (hmax.trans (wordRadiusBound_le_trace m)) 2)
    (rawCapSpatialPath m δ hδ (hmax.trans (wordRadiusBound_le_trace m)) 3)



/-- Integer of the ACTUAL raw/reference normal-loop difference in each source cap. -/
def capNormalWinding (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ wordRadiusBound m) (j : Fin 4) : ℤ :=
  capNormalInteger m j δ hδ (hmax.trans (wordRadiusBound_le_cap m j))

/-- Sum in the POSITIVE normal convention, after the literal CCW [+,-,+,-]
transport has been proved. No numerical writhe-zero claim is made. -/
def rawFramingSum (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ wordRadiusBound m) : ℤ :=
  capNormalWinding m δ hδ hmax 0 + capNormalWinding m δ hδ hmax 1 +
    capNormalWinding m δ hδ hmax 2 + capNormalWinding m δ hδ hmax 3

theorem rawFramingSum_eq_sum (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ wordRadiusBound m) :
    rawFramingSum m δ hδ hmax = ∑ j : Fin 4, capNormalWinding m δ hδ hmax j := by
  simp [rawFramingSum, Fin.sum_univ_succ, add_assoc]

/-- The actual whole original parallel word, for EVERY sufficiently small delta.
All factor-radius, two-trace, gate, source-clock and native-order obligations
are discharged by the actual constructions above. -/
theorem raw_parallel_cut_word (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ wordRadiusBound m) :
    DoubleTwistComplementPushout.spatialPi1EquivCutPresented m
      (diagramSpatialClass m δ hδ (hmax.trans (wordRadiusBound_le_trace m))) =
      DoubleTwistParallelFraming.modelCutWord m * (cutA m) ^ rawFramingSum m δ hδ hmax := by
  rw [diagramSpatialClass_four_caps m δ hδ hmax, map_mul, map_mul, map_mul,
    capRawSpatialClass_cut_word, capRawSpatialClass_cut_word,
    capRawSpatialClass_cut_word, capRawSpatialClass_cut_word]
  exact capFourNormalBlocks_word m
    (capNormalWinding m δ hδ hmax 0) (capNormalWinding m δ hδ hmax 1)
    (capNormalWinding m δ hδ hmax 2) (capNormalWinding m δ hδ hmax 3)

/-- One actually positive radius used only to construct a word witness.
The public raw producer above remains available for every smaller radius. -/
def wordWitnessRadius (m : ℕ) : ℝ := wordRadiusBound m / 2

theorem wordWitnessRadius_pos (m : ℕ) : 0 < wordWitnessRadius m := by
  exact div_pos (wordRadiusBound_pos m) (by norm_num)

theorem wordWitnessRadius_le (m : ℕ) : wordWitnessRadius m ≤ wordRadiusBound m := by
  have h := wordRadiusBound_pos m
  dsimp [wordWitnessRadius]
  linarith

/-- The actual radius-independent integer is supplied by a genuinely computed local sum. -/
def wordWitnessInteger (m : ℕ) : ℤ :=
  rawFramingSum m (wordWitnessRadius m) (wordWitnessRadius_pos m) (wordWitnessRadius_le m)

/-- Frozen Trace's actual radius independence extends the geometrically computed
word to its ENTIRE admissible radius interval, preserving the literal original access. -/
theorem raw_parallel_cut_word_all_trace (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmax : δ ≤ parallelRadiusBound m) :
    DoubleTwistComplementPushout.spatialPi1EquivCutPresented m
      (diagramSpatialClass m δ hδ hmax) =
      DoubleTwistParallelFraming.modelCutWord m * (cutA m) ^ wordWitnessInteger m := by
  rw [diagramSpatialClass_radius_independent m δ (wordWitnessRadius m) hδ hmax
    (wordWitnessRadius_pos m) ((wordWitnessRadius_le m).trans (wordRadiusBound_le_trace m))]
  exact raw_parallel_cut_word m (wordWitnessRadius m) (wordWitnessRadius_pos m) (wordWitnessRadius_le m)

/-- Unconditional ACTUAL boundary-word witness, with the existing Trace torus
class of core degree +1 and the existing whole-complement quotient. -/
theorem raw_boundary_cut_word_exists (m : ℕ) :
    ∃ e : ℤ, DoubleTwistComplementPushout.positiveComplementPi1EquivCutPresented m
      (boundaryComplementHom (positiveRepresentative m) (diagramTorusClass m)) =
      DoubleTwistParallelFraming.modelCutWord m * (cutA m) ^ e := by
  refine ⟨wordWitnessInteger m, ?_⟩
  rw [← diagramSpatialClass_cutPresented m (wordWitnessRadius m)
    (wordWitnessRadius_pos m) ((wordWitnessRadius_le m).trans (wordRadiusBound_le_trace m))]
  exact raw_parallel_cut_word_all_trace m (wordWitnessRadius m) (wordWitnessRadius_pos m)
    ((wordWitnessRadius_le m).trans (wordRadiusBound_le_trace m))

/-- The actual preferred longitude has the frozen model word. The geometric
raw word is produced here, rather than passed to the caller as a desired field. -/
theorem preferredLongitude_presentation (m : ℕ) :
    DoubleTwistPresentationComparison.positiveComplementPi1EquivCPresentation m
      (DoubleTwistCanonicalPeripheral.preferredLongitude m) = CPresentation.longitude m :=
  DoubleTwistParallelFraming.presentation_preferred_of_spatial_word m
    (wordWitnessRadius m) (wordWitnessRadius_pos m)
    ((wordWitnessRadius_le m).trans (wordRadiusBound_le_trace m)) (wordWitnessInteger m)
    (raw_parallel_cut_word_all_trace m (wordWitnessRadius m) (wordWitnessRadius_pos m)
      ((wordWitnessRadius_le m).trans (wordRadiusBound_le_trace m)))

open KnotHolonomy.Dots.Interface KnotHolonomy.Dots.V2

/-- The SAME frozen actual representation/vector has the actual preferred
longitude eigenphase, with unchanged holonomy parameters. -/
theorem same_vector_preferred_eigenvalues
    (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) (hx : x ∈ spectralParameters m) :
    RepresentationInput.eigenvector m hm x hx ≠ 0 ∧
      (RepresentationInput.representation m hm x hx (complementMeridian (positiveRepresentative m)) :
        SU2Characters.CMatrix).mulVec (RepresentationInput.eigenvector m hm x hx) =
          RepresentationInput.meridianPhase m hm x • RepresentationInput.eigenvector m hm x hx ∧
      (RepresentationInput.representation m hm x hx (DoubleTwistCanonicalPeripheral.preferredLongitude m) :
        SU2Characters.CMatrix).mulVec (RepresentationInput.eigenvector m hm x hx) =
          RepresentationInput.modelLongitudePhase m hm x • RepresentationInput.eigenvector m hm x hx :=
  DoubleTwistParallelFraming.same_vector_preferred_eigenvalues_of_spatial_word m hm x hx
    (wordWitnessRadius m) (wordWitnessRadius_pos m)
    ((wordWitnessRadius_le m).trans (wordRadiusBound_le_trace m)) (wordWitnessInteger m)
    (raw_parallel_cut_word_all_trace m (wordWitnessRadius m) (wordWitnessRadius_pos m)
      ((wordWitnessRadius_le m).trans (wordRadiusBound_le_trace m)))

end KnotHolonomy.Family.DoubleTwistBoundaryLongitudeWord
