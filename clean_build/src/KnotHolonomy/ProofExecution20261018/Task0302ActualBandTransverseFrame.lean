import KnotHolonomy.ProofExecution20261018.Task0302ReferenceParallelLoops
import KnotHolonomy.ProofExecution20261018.Task0302ActualPhaseWinding
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Actual physical-width derivatives and the original relative phase

An explicit real-y extension agrees with the verified actual band strip on
its complete chosen width.  Its original cap-ratio and cap-inverse functions
provide actual derivatives and a positive width speed.  The original
supported inverse is applied to the actual points before differentiation.
No equality between the off-center actual and reference bands is used.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Matrix
open scoped ContDiff

namespace KnotHolonomy.ProofExecution20261018.Task0302.ActualBandTransverseFrame

open KnotHolonomy.Geometry KnotHolonomy.Family
open OrientedCrossingSmoothing SeifertPositiveSurfaceSpine
open DoubleTwistSeifertOuterPlanarCarrier DoubleTwistSeifertCarrierEndTrimming
open DoubleTwistSeifertNegativeBowl DoubleTwistSeifertPositiveBandSurface
open DoubleTwistSeifertPositivePortMotion DoubleTwistSeifertPositiveBandPreparation
open DoubleTwistSeifertBandLocalGeometry SmoothTwistBox DoubleTwistCrossingIndex
open DoubleTwistSeifertGlobalPortSources (portGraph portX portY)
open ActualFoldStraightening ActualBandParallelStrip ActualParallelLoops
open ReferenceGraphRibbon ReferenceParallelLoops ActualPhaseWinding

local notation "R3" => Fin 3 → ℝ

variable (m : ℕ) (hm : 0 < m)

/-- The actual cap ratio has strictly positive derivative at the true cap axis. -/
theorem capRatio_hasDerivAt_zero (R : ℝ) (hR : 0 < R) :
    HasDerivAt (capRatio R) (1 / (R / 2)) 0 := by
  have hh : 0 < R / 2 := half_pos hR
  have hg := ((capGap_smooth R (R / 2) hh).differentiable (by simp) 0).hasDerivAt
  have hd := (hasDerivAt_id (0 : ℝ)).div hg (capGap_pos R (R / 2) hh 0).ne'
  simp only [id_eq] at hd
  have he : ((1 : ℝ) * capGap R (R / 2) 0 - 0 * deriv (capGap R (R / 2)) 0) /
      capGap R (R / 2) 0 ^ 2 = 1 / (R / 2) := by
    rw [capGap_zero R (R / 2) hh]
    simp only [one_mul, zero_mul, sub_zero]
    field_simp [hh.ne']
  rw [he] at hd
  exact hd

private theorem capGap_hasDerivAt_zero (R : ℝ) (hR : 0 < R) :
    HasDerivAt (capGap R (R / 2)) 0 0 := by
  have hd := ((capGap_smooth R (R / 2) (half_pos hR)).differentiable (by simp) 0).hasDerivAt
  have hdneg : HasDerivAt (capGap R (R / 2)) (deriv (capGap R (R / 2)) 0)
      ((-id : ℝ → ℝ) 0) := by simpa only [Pi.neg_apply, id_eq, neg_zero] using! hd
  have hn := hdneg.comp 0 (hasDerivAt_id (0 : ℝ)).neg
  have hn' : HasDerivAt (capGap R (R / 2)) (-deriv (capGap R (R / 2)) 0) 0 := by
    simpa only [Function.comp_def, Pi.neg_apply, id_eq, capGap_even, mul_neg_one] using! hn
  have he := hd.unique hn'
  have hz : deriv (capGap R (R / 2)) 0 = 0 := by linarith
  simpa only [hz] using hd

/-- The original physical end-clock is even in physical y and has zero
transverse derivative at its actual axis. -/
theorem endClock_hasDerivAt_zero (a : Fin 4) : HasDerivAt (endClock m hm a) 0 0 := by
  have hg := capGap_hasDerivAt_zero (endRadius m hm a) (endRadius_pos m hm a)
  have hi := ((actualInverse_smooth m (endRoot m hm a)).differentiable (by simp)
    (capGap (endRadius m hm a) (endRadius m hm a / 2) 0)).hasDerivAt
  have hd := hi.comp 0 hg
  have he : endClock m hm a = fun y => actualInverse m (endRoot m hm a)
      (capGap (endRadius m hm a) (endRadius m hm a / 2) y) :=
    funext (endClock_formula m hm a)
  rw [he]
  simpa only [Function.comp_def, mul_zero] using! hd

private theorem capY_comp_hasDerivAt_zero (R : ℝ) (hR : 0 < R)
    (u : C(ℝ, Width)) (hu0 : u 0 = zeroWidth) (η : ℝ)
    (hu : HasDerivAt (fun y => (u y : ℝ)) η 0) :
    HasDerivAt (fun y => capY R hR (u y)) (η / (1 / (R / 2))) 0 := by
  have hg0 : capY R hR (u 0) = 0 := by
    rw [hu0]
    exact capY_zero R hR
  have hg : ContinuousAt (fun y => capY R hR (u y)) 0 :=
    ((capY_continuous R hR).comp u.continuous).continuousAt
  have hf : HasDerivAt (capRatio R) (1 / (R / 2)) (capY R hR (u 0)) := by
    rw [hg0]
    exact capRatio_hasDerivAt_zero R hR
  have he : capRatio R ∘ (fun y => capY R hR (u y)) =ᶠ[𝓝 (0 : ℝ)]
      (fun y => (u y : ℝ)) := by
    exact Filter.Eventually.of_forall (fun y => capY_ratio R hR (u y))
  exact HasDerivAt.of_comp_left hg hf hu (one_div_ne_zero (half_pos hR).ne') he

private def capRadius (e : Fin 2) : ℝ :=
  endRadius m hm (physicalEnd (Fin.rev (0 : Fin 2)) e)

private theorem capRadius_pos (e : Fin 2) : 0 < capRadius m hm e :=
  endRadius_pos m hm _

private theorem expandedWidth_mem (t : unitInterval) (y : ℝ) :
    (1 - (t : ℝ)) * capRatio (capRadius m hm 0) y +
      (t : ℝ) * capRatio (capRadius m hm 1) y ∈ Icc (-1 : ℝ) 1 := by
  have hF := capRatio_mem_Icc _ (capRadius_pos m hm 0) y
  have hL := capRatio_mem_Icc _ (capRadius_pos m hm 1) y
  have h0 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
  have hFl := mul_le_mul_of_nonneg_left hF.1 h0
  have hFu := mul_le_mul_of_nonneg_left hF.2 h0
  have hLl := mul_le_mul_of_nonneg_left hL.1 t.property.1
  have hLu := mul_le_mul_of_nonneg_left hL.2 t.property.1
  constructor <;> nlinarith

/-- An actual real-y extension of the original physical-width parameter.
The original capRatio bound makes this a valid Width for EVERY real y. -/
def expandedWidth (t : unitInterval) : C(ℝ, Width) where
  toFun y := ⟨(1 - (t : ℝ)) * capRatio (capRadius m hm 0) y +
    (t : ℝ) * capRatio (capRadius m hm 1) y, expandedWidth_mem m hm t y⟩
  continuous_toFun := (((continuous_const.mul
    (capRatio_continuous _ (capRadius_pos m hm 0))).add
      (continuous_const.mul (capRatio_continuous _ (capRadius_pos m hm 1))))).subtype_mk _

theorem expandedWidth_eq_actual (t : unitInterval) (y : PhysicalWidth m hm) :
    expandedWidth m hm t (y : ℝ) = interpolatedWidth m hm (t, y) := rfl

theorem expandedWidth_zero (t : unitInterval) : expandedWidth m hm t 0 = zeroWidth := by
  apply Subtype.ext
  simp [expandedWidth, zeroWidth]

def widthSpeed (t : unitInterval) : ℝ :=
  (1 - (t : ℝ)) * (1 / (capRadius m hm 0 / 2)) +
    (t : ℝ) * (1 / (capRadius m hm 1 / 2))

theorem widthSpeed_pos (t : unitInterval) : 0 < widthSpeed m hm t := by
  have hF : 0 < 1 / (capRadius m hm 0 / 2) := one_div_pos.mpr (half_pos (capRadius_pos m hm 0))
  have hL : 0 < 1 / (capRadius m hm 1 / 2) := one_div_pos.mpr (half_pos (capRadius_pos m hm 1))
  by_cases ht : (t : ℝ) = 1
  · simpa only [widthSpeed, ht, sub_self, zero_mul, one_mul, zero_add] using hL
  · have h0 : 0 < 1 - (t : ℝ) := sub_pos.mpr (lt_of_le_of_ne t.property.2 ht)
    exact add_pos_of_pos_of_nonneg (mul_pos h0 hF) (mul_nonneg t.property.1 hL.le)

theorem expandedWidth_hasDerivAt_zero (t : unitInterval) :
    HasDerivAt (fun y => (expandedWidth m hm t y : ℝ)) (widthSpeed m hm t) 0 :=
  ((capRatio_hasDerivAt_zero _ (capRadius_pos m hm 0)).const_mul (1 - (t : ℝ))).add
    ((capRatio_hasDerivAt_zero _ (capRadius_pos m hm 1)).const_mul (t : ℝ))

private theorem firstWidthClock_hasDerivAt_zero (t : unitInterval) :
    HasDerivAt (fun y => firstWidthClock m hm (expandedWidth m hm t y)) 0 0 := by
  have hy := capY_comp_hasDerivAt_zero (firstRadius m hm) (firstRadius_pos m hm)
    (expandedWidth m hm t) (expandedWidth_zero m hm t) (widthSpeed m hm t)
    (expandedWidth_hasDerivAt_zero m hm t)
  have hz : capY (firstRadius m hm) (firstRadius_pos m hm) (expandedWidth m hm t 0) = 0 := by
    rw [expandedWidth_zero]
    exact capY_zero _ _
  have hc : HasDerivAt (endClock m hm (firstCapIndex (0 : Fin 2))) 0
      (capY (firstRadius m hm) (firstRadius_pos m hm) (expandedWidth m hm t 0)) := by
    rw [hz]
    exact endClock_hasDerivAt_zero m hm _
  have hd := hc.comp 0 hy
  have he : (fun y => firstWidthClock m hm (expandedWidth m hm t y)) =
      fun y => endClock m hm (firstCapIndex (0 : Fin 2))
        (capY (firstRadius m hm) (firstRadius_pos m hm) (expandedWidth m hm t y)) := by
    funext y
    rw [endClock_formula, firstEndRadius_eq]
    rfl
  rw [he]
  simpa only [Function.comp_def, zero_mul] using! hd

private theorem lastWidthClock_hasDerivAt_zero (t : unitInterval) :
    HasDerivAt (fun y => lastWidthClock m hm (expandedWidth m hm t y)) 0 0 := by
  have hy := capY_comp_hasDerivAt_zero (lastRadius m hm) (lastRadius_pos m hm)
    (expandedWidth m hm t) (expandedWidth_zero m hm t) (widthSpeed m hm t)
    (expandedWidth_hasDerivAt_zero m hm t)
  have hz : capY (lastRadius m hm) (lastRadius_pos m hm) (expandedWidth m hm t 0) = 0 := by
    rw [expandedWidth_zero]
    exact capY_zero _ _
  have hc : HasDerivAt (endClock m hm (lastCapIndex (0 : Fin 2))) 0
      (capY (lastRadius m hm) (lastRadius_pos m hm) (expandedWidth m hm t 0)) := by
    rw [hz]
    exact endClock_hasDerivAt_zero m hm _
  have hd := hc.comp 0 hy
  have he : (fun y => lastWidthClock m hm (expandedWidth m hm t y)) =
      fun y => endClock m hm (lastCapIndex (0 : Fin 2))
        (capY (lastRadius m hm) (lastRadius_pos m hm) (expandedWidth m hm t y)) := by
    funext y
    rw [endClock_formula, lastEndRadius_eq]
    rfl
  rw [he]
  simpa only [Function.comp_def, zero_mul] using! hd

def expandedClock (t : unitInterval) : C(ℝ, ℝ) where
  toFun y := firstWidthClock m hm (expandedWidth m hm t y) +
    (lastWidthClock m hm (expandedWidth m hm t y) -
      firstWidthClock m hm (expandedWidth m hm t y)) * (t : ℝ)
  continuous_toFun := ((firstWidthClock m hm).continuous.comp (expandedWidth m hm t).continuous).add
    ((((lastWidthClock m hm).continuous.comp (expandedWidth m hm t).continuous).sub
      ((firstWidthClock m hm).continuous.comp (expandedWidth m hm t).continuous)).mul continuous_const)

theorem expandedClock_zero (t : unitInterval) : expandedClock m hm t 0 = trimmedClock m hm t := by
  change firstWidthClock m hm (expandedWidth m hm t 0) +
    (lastWidthClock m hm (expandedWidth m hm t 0) -
      firstWidthClock m hm (expandedWidth m hm t 0)) * (t : ℝ) = _
  rw [expandedWidth_zero]
  rfl

theorem expandedClock_hasDerivAt_zero (t : unitInterval) :
    HasDerivAt (expandedClock m hm t) 0 0 := by
  have hF := firstWidthClock_hasDerivAt_zero m hm t
  have hL := lastWidthClock_hasDerivAt_zero m hm t
  simpa only [sub_zero, zero_mul, add_zero] using! hF.add ((hL.sub hF).mul_const (t : ℝ))

/-- The original actual band curve at every real physical-y parameter,
followed by the SAME-TIME original supported inverse. -/
def inverseBandCurve (t : unitInterval) (y : ℝ) : R3 :=
  positivePortInverse m hm (1,
    (bandSquare m hm (Fin.rev (0 : Fin 2)) (t, expandedWidth m hm t y) : R3))

theorem inverseBandCurve_eq_actual (t : unitInterval) (y : PhysicalWidth m hm) :
    inverseBandCurve m hm t (y : ℝ) =
      positivePortInverse m hm (1, (actualBandStrip m hm (t, y) : R3)) := rfl

theorem inverseBandCurve_zero (t : unitInterval) :
    inverseBandCurve m hm t 0 = positivePortInverse m hm (1,
      (physicalCorePath m hm (Fin.rev (0 : Fin 2)) t : R3)) := by
  change positivePortInverse m hm (1,
    (bandSquare m hm (Fin.rev (0 : Fin 2)) (t, expandedWidth m hm t 0) : R3)) = _
  rw [expandedWidth_zero]
  rfl

/-- A literal formula obtained by cancelling the original final port map;
the actual trimmed rectangle and all of its clocks are retained. -/
theorem inverseBandCurve_formula (t : unitInterval) (y : ℝ) :
    inverseBandCurve m hm t y =
      ![physicalTranslation m (Fin.rev (0 : Fin 2)) 0 + expandedClock m hm t y,
        physicalTranslation m (Fin.rev (0 : Fin 2)) 1 +
          (expandedWidth m hm t y : ℝ) * Real.cos (fullPhase m (expandedClock m hm t y)),
        positiveHeight m hm (expandedClock m hm t y) +
          (expandedWidth m hm t y : ℝ) *
            (splitBeta m hm (expandedClock m hm t y) *
              Real.sin (fullPhase m (expandedClock m hm t y)))] := by
  change positivePortInverse m hm (1,
    finalBand m hm (Fin.rev (0 : Fin 2))
      (bandRectangleHomeomorph m hm (t, expandedWidth m hm t y))) = _
  rw [finalBand, positivePort_inverse_left]
  have hx0 : (bandRectangleHomeomorph m hm (t, expandedWidth m hm t y) :
      EuclideanSpace ℝ (Fin 2)) 0 = expandedClock m hm t y :=
    bandRectanglePoint_clock m hm (t, expandedWidth m hm t y)
  have hx1 : (bandRectangleHomeomorph m hm (t, expandedWidth m hm t y) :
      EuclideanSpace ℝ (Fin 2)) 1 = (expandedWidth m hm t y : ℝ) :=
    bandRectanglePoint_width m hm (t, expandedWidth m hm t y)
  ext i
  fin_cases i
  · change familyRibbon m hm (Fin.rev (0 : Fin 2)) (positiveHeight m hm)
      (bandRectangleHomeomorph m hm (t, expandedWidth m hm t y)) 0 =
        physicalTranslation m (Fin.rev (0 : Fin 2)) 0 + expandedClock m hm t y
    rw [familyRibbon_coordinate_zero, hx0]
  · change familyRibbon m hm (Fin.rev (0 : Fin 2)) (positiveHeight m hm)
      (bandRectangleHomeomorph m hm (t, expandedWidth m hm t y)) 1 = _
    rw [familyRibbon_coordinate_one, hx0, hx1]
    rfl
  · change familyRibbon m hm (Fin.rev (0 : Fin 2)) (positiveHeight m hm)
      (bandRectangleHomeomorph m hm (t, expandedWidth m hm t y)) 2 =
        positiveHeight m hm (expandedClock m hm t y) +
          (expandedWidth m hm t y : ℝ) *
            (splitBeta m hm (expandedClock m hm t y) *
              Real.sin (fullPhase m (expandedClock m hm t y)))
    rw [familyRibbon_coordinate_two, hx0, hx1]

private theorem smooth_comp_expandedClock_hasDerivAt_zero (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (t : unitInterval) :
    HasDerivAt (fun y => f (expandedClock m hm t y)) 0 0 := by
  have hd := (hf.differentiable (by simp) (expandedClock m hm t 0)).hasDerivAt.comp 0
    (expandedClock_hasDerivAt_zero m hm t)
  simpa only [Function.comp_def, mul_zero] using! hd

def inverseBandWidthVelocity (t : unitInterval) : R3 :=
  ![0, widthSpeed m hm t * Real.cos (fullPhase m (trimmedClock m hm t)),
    widthSpeed m hm t * (splitBeta m hm (trimmedClock m hm t) *
      Real.sin (fullPhase m (trimmedClock m hm t)))]

/-- The actual physical-width derivative, with no supplied chart derivative
or positive-speed premise. The tangent-clock term vanishes by the actual
even cap functions, as proved above. -/
theorem inverseBandCurve_hasDerivAt_zero (t : unitInterval) :
    HasDerivAt (inverseBandCurve m hm t) (inverseBandWidthVelocity m hm t) 0 := by
  have hc := expandedClock_hasDerivAt_zero m hm t
  have hu := expandedWidth_hasDerivAt_zero m hm t
  have hcos := smooth_comp_expandedClock_hasDerivAt_zero m hm
    (fun s => Real.cos (fullPhase m s)) (actualPhase_smooth m).cos t
  have hb := smooth_comp_expandedClock_hasDerivAt_zero m hm
    (positiveHeight m hm) (positiveHeight_smooth m hm) t
  have hsplit := smooth_comp_expandedClock_hasDerivAt_zero m hm
    (SplitTwistRibbon.splitCoefficient (fullPhase m) (splitBeta m hm))
    (SplitTwistRibbon.splitCoefficient_smooth _ _ (actualPhase_smooth m) (splitBeta_smooth m hm)) t
  have he : inverseBandCurve m hm t = fun y =>
      ![physicalTranslation m (Fin.rev (0 : Fin 2)) 0 + expandedClock m hm t y,
        physicalTranslation m (Fin.rev (0 : Fin 2)) 1 +
          (expandedWidth m hm t y : ℝ) * Real.cos (fullPhase m (expandedClock m hm t y)),
        positiveHeight m hm (expandedClock m hm t y) +
          (expandedWidth m hm t y : ℝ) *
            (splitBeta m hm (expandedClock m hm t y) *
              Real.sin (fullPhase m (expandedClock m hm t y)))] :=
    funext (inverseBandCurve_formula m hm t)
  rw [he]
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hc.const_add (physicalTranslation m (Fin.rev (0 : Fin 2)) 0)
  · have hd := (hu.mul hcos).const_add (physicalTranslation m (Fin.rev (0 : Fin 2)) 1)
    simpa only [expandedClock_zero, expandedWidth_zero, zeroWidth, mul_zero, zero_add,
      add_zero] using! hd
  · have hd := hb.add (hu.mul hsplit)
    simpa only [expandedClock_zero, expandedWidth_zero, zeroWidth, mul_zero, zero_add,
      add_zero] using! hd

theorem inverseBandCurve_deriv_zero (t : unitInterval) :
    deriv (inverseBandCurve m hm t) 0 = inverseBandWidthVelocity m hm t :=
  (inverseBandCurve_hasDerivAt_zero m hm t).deriv

def referenceWidthDirection : R3 := ![0, 1, 0]

/-- The actual port-axis physical-y derivative, with no axis-jet fixedness
inferred from pointwise fixedness. -/
theorem portGraph_hasDerivAt_zero (a : Fin 4) :
    HasDerivAt (portGraph m hm a) referenceWidthDirection 0 := by
  have hx : HasDerivAt (portX m hm a) 0 0 := by
    simpa only [endClock, sub_add_cancel] using!
      (endClock_hasDerivAt_zero m hm a).add_const (physicalTranslation m (endBox m hm a) 0)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hx
  · exact (hasDerivAt_id (0 : ℝ)).const_add (portY m hm a)
  · exact hasDerivAt_const 0 0

theorem originalZeroSlitStrip_hasDerivAt_y_zero (t : ℝ) :
    HasDerivAt (fun y => BowlSlitBinding.originalZeroSlitStrip m hm (t, y))
      referenceWidthDirection 0 := by
  have hF := portGraph_hasDerivAt_zero m hm (firstCapIndex (Fin.rev (0 : Fin 2)))
  have hL := portGraph_hasDerivAt_zero m hm (lastCapIndex (Fin.rev (0 : Fin 2)))
  have hd := (hF.const_smul (1 - t)).add (hL.const_smul t)
  have he : (1 - t) • referenceWidthDirection + t • referenceWidthDirection =
      referenceWidthDirection := by rw [← add_smul, sub_add_cancel, one_smul]
  rw [he] at hd
  exact hd

/-- The reference graph's actual physical-width derivative is exactly e_y.
The zero x-speed follows from the original cap clocks, not from a flat-model
replacement of the whole graph. -/
theorem graphRibbon_hasDerivAt_y_zero (t : ℝ) :
    HasDerivAt (fun y => graphRibbon m hm 1 (t, y)) referenceWidthDirection 0 := by
  have hS := originalZeroSlitStrip_hasDerivAt_y_zero m hm t
  have hx : HasDerivAt (fun y => BowlSlitBinding.originalZeroSlitStrip m hm (t, y) 0) 0 0 :=
    (hasDerivAt_pi.mp hS) 0
  have hy : HasDerivAt (fun y => BowlSlitBinding.originalZeroSlitStrip m hm (t, y) 1) 1 0 :=
    (hasDerivAt_pi.mp hS) 1
  have hc := hx.sub_const (physicalTranslation m (Fin.rev (0 : Fin 2)) 0)
  have hb := ((positiveHeight_smooth m hm).differentiable (by simp)
    (graphClock m hm (t, 0))).hasDerivAt.comp 0 hc
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · change HasDerivAt (fun y => 1 * positiveHeight m hm (graphClock m hm (t, y))) 0 0
    simpa only [Function.comp_def, graphClock, mul_zero, one_mul] using! hb

def unitCoreTangent (s : ℝ) : R3 :=
  ![1 / tangentLength m hm s, 0, deriv (positiveHeight m hm) s / tangentLength m hm s]

/-- R=T cross e_y, with the positive orientation determined by the actual
increasing core clock. -/
def transverseSecond (s : ℝ) : R3 :=
  ![-deriv (positiveHeight m hm) s / tangentLength m hm s, 0, 1 / tangentLength m hm s]

theorem unitCoreTangent_cross_reference (s : ℝ) :
    crossProduct (unitCoreTangent m hm s) referenceWidthDirection = transverseSecond m hm s := by
  rw [cross_apply]
  ext i
  fin_cases i <;> simp [unitCoreTangent, referenceWidthDirection, transverseSecond, neg_div]

theorem transverseFrame_orthonormal (s : ℝ) :
    dotProduct (unitCoreTangent m hm s) (unitCoreTangent m hm s) = 1 ∧
    dotProduct referenceWidthDirection referenceWidthDirection = 1 ∧
    dotProduct (transverseSecond m hm s) (transverseSecond m hm s) = 1 ∧
    dotProduct (unitCoreTangent m hm s) referenceWidthDirection = 0 ∧
    dotProduct (unitCoreTangent m hm s) (transverseSecond m hm s) = 0 ∧
    dotProduct referenceWidthDirection (transverseSecond m hm s) = 0 := by
  have hL := tangentLength_pos m hm s
  have hs : tangentLength m hm s ^ 2 = 1 + deriv (positiveHeight m hm) s ^ 2 :=
    Real.sq_sqrt (by linarith [sq_nonneg (deriv (positiveHeight m hm) s)])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [dotProduct, Fin.sum_univ_three, unitCoreTangent, referenceWidthDirection, transverseSecond]
  all_goals (field_simp [hL.ne']; nlinarith [hs])

/-- Euclidean normal-plane coordinates in the actual ordered (e_y,T cross
e_y) frame; tangent components have zero coordinates. -/
def transverseCoordinates (s : ℝ) (v : R3) : ℂ :=
  ⟨dotProduct v referenceWidthDirection, dotProduct v (transverseSecond m hm s)⟩

theorem transverseCoordinates_reference (s : ℝ) :
    transverseCoordinates m hm s referenceWidthDirection = 1 := by
  apply Complex.ext <;>
    simp [transverseCoordinates, referenceWidthDirection, transverseSecond, dotProduct, Fin.sum_univ_three]

theorem transverseCoordinates_tangent (s : ℝ) :
    transverseCoordinates m hm s (unitCoreTangent m hm s) = 0 := by
  apply Complex.ext
  · exact (transverseFrame_orthonormal m hm s).2.2.2.1
  · exact (transverseFrame_orthonormal m hm s).2.2.2.2.1

/-- The actual inverse-band physical-width derivative has exactly the
original phase coefficients up to an internally proved POSITIVE scalar. -/
theorem inverseBand_derivative_transverseCoordinates (t : unitInterval) :
    transverseCoordinates m hm (trimmedClock m hm t) (deriv (inverseBandCurve m hm t) 0) =
      (widthSpeed m hm t / tangentLength m hm (trimmedClock m hm t)) •
        relativeCoefficients m hm (trimmedClock m hm t) := by
  rw [inverseBandCurve_deriv_zero]
  have hL := (tangentLength_pos m hm (trimmedClock m hm t)).ne'
  apply Complex.ext <;>
    simp [transverseCoordinates, referenceWidthDirection, transverseSecond, inverseBandWidthVelocity,
      relativeCoefficients, dotProduct, Fin.sum_univ_three]
  all_goals field_simp [hL]

theorem actual_transverse_scale_pos (t : unitInterval) :
    0 < widthSpeed m hm t / tangentLength m hm (trimmedClock m hm t) :=
  div_pos (widthSpeed_pos m hm t) (tangentLength_pos m hm _)

/-- The clock speed in the original increasing interval parameter. -/
def coreClockSpeed : ℝ :=
  lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth

theorem coreClockSpeed_pos : 0 < coreClockSpeed m hm := by
  have h := graphClock_center_strictMono m hm (show (0 : ℝ) < 1 by norm_num)
  change graphClock m hm (0, 0) < graphClock m hm (1, 0) at h
  rw [graphClock_center_actual, graphClock_center_actual] at h
  simpa only [mul_zero, add_zero, mul_one, lt_add_iff_pos_right, coreClockSpeed] using h

/-- A literal real-clock extension of the actual inverse core, used only
to make its derivative in the original t parameter explicit. -/
def inverseCoreTimeCurve (t : ℝ) : R3 :=
  ![physicalTranslation m (Fin.rev (0 : Fin 2)) 0 + graphClock m hm (t, 0),
    physicalTranslation m (Fin.rev (0 : Fin 2)) 1,
    positiveHeight m hm (graphClock m hm (t, 0))]

theorem inverseCoreTimeCurve_eq_actual (t : unitInterval) :
    inverseCoreTimeCurve m hm t = inverseBandCurve m hm t 0 := by
  rw [inverseBandCurve_formula, expandedWidth_zero, expandedClock_zero]
  have hc : graphClock m hm ((t : ℝ), 0) = trimmedClock m hm t :=
    graphClock_center_actual m hm t
  ext i
  fin_cases i <;> simp [inverseCoreTimeCurve, hc, zeroWidth]

/-- The actual core runs in the positive T direction.  This binds the frame
orientation to the original t parameter, not to a chosen reorientation. -/
theorem inverseCoreTimeCurve_hasDerivAt (t : ℝ) :
    HasDerivAt (inverseCoreTimeCurve m hm)
      ((coreClockSpeed m hm * tangentLength m hm (graphClock m hm (t, 0))) •
        unitCoreTangent m hm (graphClock m hm (t, 0))) t := by
  have hc : HasDerivAt (fun r => graphClock m hm (r, 0)) (coreClockSpeed m hm) t := by
    simpa only [graphClock_center_actual, coreClockSpeed, mul_one] using!
      ((hasDerivAt_id t).const_mul (coreClockSpeed m hm)).const_add
        (firstWidthClock m hm zeroWidth)
  have hb := ((positiveHeight_smooth m hm).differentiable (by simp)
    (graphClock m hm (t, 0))).hasDerivAt.comp t hc
  have hL := (tangentLength_pos m hm (graphClock m hm (t, 0))).ne'
  have he : (coreClockSpeed m hm * tangentLength m hm (graphClock m hm (t, 0))) •
      unitCoreTangent m hm (graphClock m hm (t, 0)) =
        ![coreClockSpeed m hm, 0,
          deriv (positiveHeight m hm) (graphClock m hm (t, 0)) * coreClockSpeed m hm] := by
    ext i
    fin_cases i <;> simp [unitCoreTangent]
    all_goals field_simp [hL]
  rw [he]
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hc.const_add _
  · exact hasDerivAt_const t _
  · exact hb

theorem actual_core_frame_speed_pos (t : ℝ) :
    0 < coreClockSpeed m hm * tangentLength m hm (graphClock m hm (t, 0)) :=
  mul_pos (coreClockSpeed_pos m hm) (tangentLength_pos m hm _)

/-- On the complete chosen physical width, either actual inverse-band
endpoint is the original slit endpoint with exactly the same y. -/
theorem inverseBandCurve_endpoint_eq_slit (e : Fin 2) (y : ℝ)
    (hy : |y| ≤ collarHalfWidth m hm) :
    inverseBandCurve m hm (endpointClock e) y =
      BowlSlitBinding.originalZeroSlitStrip m hm ((endpointClock e : ℝ), y) := by
  let Y : PhysicalWidth m hm := ⟨y, abs_le.mp hy⟩
  have hA := actualBandStrip_end m hm e Y
  rw [show inverseBandCurve m hm (endpointClock e) y =
    positivePortInverse m hm (1, (actualBandStrip m hm (endpointClock e, Y) : R3)) from
      inverseBandCurve_eq_actual m hm (endpointClock e) Y, hA]
  fin_cases e
  · change positivePortInverse m hm (1,
      portGraph m hm (firstCapIndex (Fin.rev (0 : Fin 2))) y) =
        BowlSlitBinding.originalZeroSlitStrip m hm (0, y)
    rw [← (BowlSlitBinding.originalZeroSlitStrip_endpoints m hm y).1]
    exact ReferenceCarrierDeformation.inverse_slit_edge_fixed m hm 1 0 y (Or.inl rfl) hy
  · change positivePortInverse m hm (1,
      portGraph m hm (lastCapIndex (Fin.rev (0 : Fin 2))) y) =
        BowlSlitBinding.originalZeroSlitStrip m hm (1, y)
    rw [← (BowlSlitBinding.originalZeroSlitStrip_endpoints m hm y).2]
    exact ReferenceCarrierDeformation.inverse_slit_edge_fixed m hm 1 1 y (Or.inr rfl) hy

theorem inverseBandCurve_endpoint_germ (e : Fin 2) :
    inverseBandCurve m hm (endpointClock e) =ᶠ[𝓝 (0 : ℝ)]
      (fun y => BowlSlitBinding.originalZeroSlitStrip m hm ((endpointClock e : ℝ), y)) := by
  filter_upwards [isOpen_Ioo.mem_nhds
    (show (0 : ℝ) ∈ Ioo (-(collarHalfWidth m hm)) (collarHalfWidth m hm) from
      ⟨neg_neg_of_pos (collarHalfWidth_pos m hm), collarHalfWidth_pos m hm⟩)] with y hy
  exact inverseBandCurve_endpoint_eq_slit m hm e y (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)

/-- Both TRUE cap directions equal e_y.  This follows from an equality on
a neighborhood, rather than from an unsupported axis-fixes-jets inference. -/
theorem inverseBandWidthVelocity_endpoint (e : Fin 2) :
    inverseBandWidthVelocity m hm (endpointClock e) = referenceWidthDirection := by
  exact (inverseBandCurve_hasDerivAt_zero m hm (endpointClock e)).unique
    ((originalZeroSlitStrip_hasDerivAt_y_zero m hm (endpointClock e)).congr_of_eventuallyEq
      (inverseBandCurve_endpoint_germ m hm e))

/-- The actual Bowl return uses the same seam y-germ at either end.  Reversing
its path parameter in the closed loop does not reverse this physical width. -/
theorem inverseBowlConnector_endpoint_hasDerivAt_zero (e : Fin 2) :
    HasDerivAt (fun y => positivePortInverse m hm (1,
      PlanarBowlConnectors.bowlConnector m hm ((endpointClock e : ℝ), y)))
      referenceWidthDirection 0 := by
  apply (originalZeroSlitStrip_hasDerivAt_y_zero m hm (endpointClock e)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds
    (show (0 : ℝ) ∈ Ioo (-(collarHalfWidth m hm)) (collarHalfWidth m hm) from
      ⟨neg_neg_of_pos (collarHalfWidth_pos m hm), collarHalfWidth_pos m hm⟩)] with y hy
  have hY : |y| ≤ collarHalfWidth m hm := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
  have hB := PlanarBowlConnectors.bowlConnector_endpoints m hm y
    (hY.trans (collarHalfWidth_le_slit m hm))
  fin_cases e
  · change positivePortInverse m hm (1, PlanarBowlConnectors.bowlConnector m hm (0, y)) = _
    rw [hB.1]
    exact ReferenceCarrierDeformation.inverse_slit_edge_fixed m hm 1 0 y (Or.inl rfl) hY
  · change positivePortInverse m hm (1, PlanarBowlConnectors.bowlConnector m hm (1, y)) = _
    rw [hB.2]
    exact ReferenceCarrierDeformation.inverse_slit_edge_fixed m hm 1 1 y (Or.inr rfl) hY

/-- These coefficients are computed from the derivative of the ACTUAL
inverse-band curve, in the actual positively oriented transverse frame. -/
def actualWidthCoefficients (t : unitInterval) : ℂ :=
  transverseCoordinates m hm (trimmedClock m hm t) (deriv (inverseBandCurve m hm t) 0)

theorem actualWidthCoefficients_eq (t : unitInterval) :
    actualWidthCoefficients m hm t =
      (widthSpeed m hm t / tangentLength m hm (trimmedClock m hm t)) •
        relativeCoefficients m hm (trimmedClock m hm t) :=
  inverseBand_derivative_transverseCoordinates m hm t

theorem actualWidthCoefficients_ne_zero (t : unitInterval) :
    actualWidthCoefficients m hm t ≠ 0 := by
  rw [actualWidthCoefficients_eq]
  exact smul_ne_zero (actual_transverse_scale_pos m hm t).ne'
    (relativeCoefficients_ne_zero m hm _)

theorem actualWidthCoefficients_endpoint (e : Fin 2) :
    actualWidthCoefficients m hm (endpointClock e) = 1 := by
  rw [actualWidthCoefficients, inverseBandCurve_deriv_zero, inverseBandWidthVelocity_endpoint,
    transverseCoordinates_reference]

/-- Direct normalization of the actual derivative coefficients. -/
def actualWidthPhase (t : unitInterval) : Circle :=
  ⟨‖actualWidthCoefficients m hm t‖⁻¹ • actualWidthCoefficients m hm t, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (actualWidthCoefficients_ne_zero m hm t))]⟩

/-- A positive scalar cancels under normalization, so the actual band width
phase is exactly the original coefficient phase, not its conjugate. -/
theorem actualWidthPhase_eq_relativePhase (t : unitInterval) :
    actualWidthPhase m hm t = relativePhase m hm (trimmedClock m hm t) := by
  apply Circle.ext
  change ‖actualWidthCoefficients m hm t‖⁻¹ • actualWidthCoefficients m hm t = _
  rw [relativePhase_coe, actualWidthCoefficients_eq]
  have ha := actual_transverse_scale_pos m hm t
  have hz := norm_ne_zero_iff.mpr (relativeCoefficients_ne_zero m hm (trimmedClock m hm t))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, smul_smul]
  congr 1
  field_simp [ha.ne', hz, (widthSpeed_pos m hm t).ne',
    (tangentLength_pos m hm (trimmedClock m hm t)).ne']

theorem actualWidthPhase_endpoint (e : Fin 2) :
    actualWidthPhase m hm (endpointClock e) = 1 := by
  apply Circle.ext
  change ‖actualWidthCoefficients m hm (endpointClock e)‖⁻¹ •
    actualWidthCoefficients m hm (endpointClock e) = 1
  rw [actualWidthCoefficients_endpoint, norm_one, inv_one, one_smul]

/-- The actual width phase closes at the two true cap directions.  This is
a phase loop of the band, not an asserted smooth frame on the whole Bowl. -/
def actualWidthPhaseLoop : Path (1 : Circle) 1 where
  toFun t := actualWidthPhase m hm t
  continuous_toFun := (trimmedRelativeLoop m hm).continuous.congr
    (fun t => (actualWidthPhase_eq_relativePhase m hm t).symm)
  source' := actualWidthPhase_endpoint m hm 0
  target' := actualWidthPhase_endpoint m hm 1

theorem actualWidthPhaseLoop_eq_trimmed :
    actualWidthPhaseLoop m hm = trimmedRelativeLoop m hm := by
  apply Path.ext
  funext t
  exact actualWidthPhase_eq_relativePhase m hm t

open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralHurewiczCircle

/-- The native H₁ coordinate of the actual derivative-based width-phase
loop.  This does not assert a Gauss H₂/linking value or discharge the tube
and winding-to-Gauss comparison. -/
theorem actualWidthPhaseLoop_H1_coordinate :
    circleH1CoordinatesZ (loopClassZ (actualWidthPhaseLoop m hm)) = -(m : ℤ) := by
  rw [actualWidthPhaseLoop_eq_trimmed]
  exact trimmedRelativeLoop_H1_coordinate m hm

theorem actualWidthPhaseLoop_H1_class :
    loopClassZ (actualWidthPhaseLoop m hm) = -(m : ℤ) •
      loopClassZ KnotHolonomy.Topology.CircleFundamentalGroup.positiveLoop := by
  rw [actualWidthPhaseLoop_eq_trimmed]
  exact trimmedRelativeLoop_H1_class m hm

end KnotHolonomy.ProofExecution20261018.Task0302.ActualBandTransverseFrame
