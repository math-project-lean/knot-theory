import KnotHolonomy.ProofExecution20261018.Task0302

/-! Actual global y preservation through the original port movie and the whole
physical core. The original raw push time is -epsilon. A produced small size
is admissible for the original Gauss factory and has its original canonical class.
Only opposite-core e3 fibres are excluded; mixed/diagonal/global values are separate. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.PortCoordinate
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap TargetSeifertPairing IntegralTorusGaussCycle IntegralHurewiczSphere2
open KnotHolonomy.Geometry KnotHolonomy.Family
open SmoothTwistBox DoubleTwistCrossingIndex DoubleTwistSeifertBandLocalGeometry
open DoubleTwistSeifertPositiveBandPreparation DoubleTwistSeifertPositiveBandSurface
open DoubleTwistSeifertPositivePortMotion
  (rawPort rawShear rawRotation swapNormals portMap independentPortMap positivePortMap)
open SeifertPositiveSurfaceSpine
open DoubleTwistSeifertBandDomain (bandCoordinates)
variable (m : ℕ) (hm : 0 < m)

private theorem rawPort_coordinate_zero (a : Fin 4) (tau : ℝ) (v : Fin 3 → ℝ) :
    rawPort m hm a tau v 0 = v 0 := by
  simp [rawPort, rawShear, rawRotation]

private theorem portMap_coordinate_one (a : Fin 4) (tau : ℝ) (v : Fin 3 → ℝ) :
    portMap m hm a tau v 1 = v 1 := by
  simp [portMap, DoubleTwistSeifertGlobalPortSources.frame,
    DoubleTwistSeifertGlobalPortSources.frameInverse, rawPort_coordinate_zero]

/-- Every actual movie time and global point keeps the original global y coordinate. -/
theorem positivePortMap_coordinate_one (tau : ℝ) (v : Fin 3 → ℝ) :
    positivePortMap m hm (tau, v) 1 = v 1 := by
  simp only [positivePortMap, independentPortMap, portMap_coordinate_one]

private theorem finalBand_coordinate_one (p : Fin 2)
    (x : DoubleTwistSeifertPositiveBandSurface.E2) :
    finalBand m hm p x 1 = physicalTranslation m p 1 + x 1 * KnotHolonomy.Geometry.OrientedCrossingSmoothing.cosineCoordinate m (x 0) := by
  rw [finalBand, positivePortMap_coordinate_one]
  exact familyRibbon_coordinate_one m hm p (positiveHeight m hm) x

/-- No high-middle restriction: this is the actual final band at every real width-zero clock. -/
theorem finalBand_width_zero_coordinate_one (p : Fin 2) (s : ℝ) :
    finalBand m hm p (WithLp.toLp 2 ![s, 0]) 1 = physicalTranslation m p 1 := by
  rw [finalBand_coordinate_one]
  simp

/-- The entire original physical core, including both port ends and the original normalized clock. -/
theorem physicalCorePath_coordinate_one (p : Fin 2) (t : unitInterval) :
    (physicalCorePath m hm p t : DoubleTwistSeifertPositiveBandSurface.Space) 1 =
      physicalTranslation m p 1 := by
  have hw : (bandRectangleHomeomorph m hm (t, zeroWidth) :
      DoubleTwistSeifertPositiveBandSurface.E2) 1 = 0 := by
    have hrect : (bandRectangleHomeomorph m hm (t, zeroWidth) :
        DoubleTwistSeifertPositiveBandSurface.E2) = bandRectanglePoint m hm (t, zeroWidth) := by
      exact bandRectangleHomeomorph_formula m hm (t, zeroWidth)
    rw [hrect]
    exact bandRectanglePoint_width m hm (t, zeroWidth)
  change finalBand m hm p (bandRectangleHomeomorph m hm (t, zeroWidth)) 1 = _
  rw [finalBand_coordinate_one, hw]
  simp

/-- Literal second base minus first raw(-epsilon) point, retaining the actual first-point normal. -/
theorem carrierPairDifference_physicalCore_coordinate_one
    (ε : ℝ) (p q : Fin 2) (s t : unitInterval) :
    carrierPairDifference m hm ε (physicalCorePath m hm p s, physicalCorePath m hm q t) 1 =
      physicalTranslation m q 1 - physicalTranslation m p 1 +
        ε * positiveUnitNormal m hm (physicalCorePath m hm p s) 1 := by
  change (physicalCorePath m hm q t : DoubleTwistSeifertPositiveBandSurface.Space) 1 -
    ((physicalCorePath m hm p s : DoubleTwistSeifertPositiveBandSurface.Space) 1 +
      (-ε) * positiveUnitNormal m hm (physicalCorePath m hm p s) 1) = _
  rw [physicalCorePath_coordinate_one, physicalCorePath_coordinate_one]
  ring

/-- The original generated normal is unit; its y component is bounded, never assumed zero. -/
theorem positiveUnitNormal_coordinate_one_abs_le_one (w : PositiveCarrier m hm) :
    |positiveUnitNormal m hm w 1| ≤ 1 := by
  apply (sq_le_one_iff_abs_le_one _).mp
  have hu := positiveUnitNormal_dotProduct_unit m hm w
  simp only [dotProduct, Fin.sum_univ_three] at hu
  nlinarith [sq_nonneg (positiveUnitNormal m hm w 0),
    sq_nonneg (positiveUnitNormal m hm w 2)]

/-- The explicit small-size hypothesis is a geometry lemma, not an extra original Contract input. -/
theorem carrierPairDifference_opposite_physicalCore_coordinate_one_ne_zero
    (ε : ℝ) (hsmall : |ε| < 2) (p q : Fin 2) (hpq : p ≠ q) (s t : unitInterval) :
    carrierPairDifference m hm ε (physicalCorePath m hm p s, physicalCorePath m hm q t) 1 ≠ 0 := by
  rw [carrierPairDifference_physicalCore_coordinate_one]
  have hn := positiveUnitNormal_coordinate_one_abs_le_one m hm (physicalCorePath m hm p s)
  have hb : |ε * positiveUnitNormal m hm (physicalCorePath m hm p s) 1| < 2 := by
    calc
      _ = |ε| * |positiveUnitNormal m hm (physicalCorePath m hm p s) 1| := abs_mul _ _
      _ ≤ |ε| * 1 := mul_le_mul_of_nonneg_left hn (abs_nonneg ε)
      _ < 2 := by simpa only [mul_one] using hsmall
  have hbounds := abs_lt.mp hb
  fin_cases p <;> fin_cases q
  · exact (hpq rfl).elim
  · norm_num [physicalTranslation] at ⊢
    intro hz
    nlinarith [hbounds.2]
  · norm_num [physicalTranslation] at ⊢
    intro hz
    nlinarith [hbounds.1]
  · exact (hpq rfl).elim

/-- A produced actual admissible size, using only the original positive separation width. -/
def smallGaussSize : ℝ := min 1 (TargetPushOffSeparation.separationWidth m hm / 2)

/-- This is an actual witness, not an assumed upper bound on the original separationWidth. -/
theorem smallGaussSize_admissible_and_le_one :
    smallGaussSize m hm ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm) ∧
      smallGaussSize m hm ≤ 1 := by
  have hw := TargetPushOffSeparation.separationWidth_pos m hm
  constructor
  · constructor
    · exact lt_min (by norm_num) (by linarith)
    · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  · exact min_le_left _ _

/-- At the produced admissible size the actual opposite-core Gauss map never reaches literal e3. -/
theorem carrierPairGaussMap_small_opposite_physicalCore_ne_e3
    (p q : Fin 2) (hpq : p ≠ q) (s t : unitInterval) :
    (carrierPairGaussMap m hm (smallGaussSize m hm)
      (smallGaussSize_admissible_and_le_one m hm).1
      (physicalCorePath m hm p s, physicalCorePath m hm q t) : TargetLinkingGaussMap.E3) ≠
      r3ToE3 ![0, 0, 1] := by
  let δ := smallGaussSize m hm
  have hδ := smallGaussSize_admissible_and_le_one m hm
  have hsmall : |δ| < 2 := by rw [abs_of_pos hδ.1.1]; linarith [hδ.2]
  let a := physicalCorePath m hm p s
  let b := physicalCorePath m hm q t
  let d := carrierPairDifference m hm δ (a, b)
  have hd : d ≠ 0 := carrierPairDifference_ne_zero m hm δ hδ.1 (a, b)
  have hscale : ‖d‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hd)
  intro he3
  have hy := congrArg (fun v : TargetLinkingGaussMap.E3 => v 1) he3
  change (‖d‖⁻¹ • d) 1 = 0 at hy
  have hdy : d 1 = 0 := (mul_eq_zero.mp (by simpa using hy)).resolve_left hscale
  exact carrierPairDifference_opposite_physicalCore_coordinate_one_ne_zero m hm δ hsmall p q hpq s t hdy

/-- The actual original Gauss factory at the produced size has the original canonical integral class. -/
theorem actualTargetGaussMap_small_class_eq_canonical (i j : Fin 2) :
    mappedTorus2ClassZ (actualTargetGaussMap m hm (smallGaussSize m hm)
      (smallGaussSize_admissible_and_le_one m hm).1 i j) = actualGauss2ClassZ m hm i j :=
  IntegralHurewiczGaussParameter.actualTargetGaussMap_class_eq_canonical m hm
    (smallGaussSize m hm) (smallGaussSize_admissible_and_le_one m hm).1 i j

#check positivePortMap_coordinate_one
#check finalBand_width_zero_coordinate_one
#check physicalCorePath_coordinate_one
#check carrierPairDifference_physicalCore_coordinate_one
#check positiveUnitNormal_coordinate_one_abs_le_one
#check carrierPairDifference_opposite_physicalCore_coordinate_one_ne_zero
#check smallGaussSize
#check smallGaussSize_admissible_and_le_one
#check carrierPairGaussMap_small_opposite_physicalCore_ne_e3
#check actualTargetGaussMap_small_class_eq_canonical
#print axioms positivePortMap_coordinate_one
#print axioms finalBand_width_zero_coordinate_one
#print axioms physicalCorePath_coordinate_one
#print axioms carrierPairDifference_physicalCore_coordinate_one
#print axioms positiveUnitNormal_coordinate_one_abs_le_one
#print axioms carrierPairDifference_opposite_physicalCore_coordinate_one_ne_zero
#print axioms smallGaussSize
#print axioms smallGaussSize_admissible_and_le_one
#print axioms carrierPairGaussMap_small_opposite_physicalCore_ne_e3
#print axioms actualTargetGaussMap_small_class_eq_canonical

#print physicalCorePath_coordinate_one
#print carrierPairGaussMap_small_opposite_physicalCore_ne_e3

end KnotHolonomy.ProofExecution20261018.Task0302.PortCoordinate
