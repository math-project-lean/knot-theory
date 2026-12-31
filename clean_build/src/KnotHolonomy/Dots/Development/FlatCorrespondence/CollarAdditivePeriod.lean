import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarAdditiveLift

/-! Exact additive period comparison for the actual positive normal circle.
The comparison uses native correction-cover lift uniqueness and retains the
explicit based whisker; no exponential or integer-residue inference is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotBoundaryTorus
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

/-- The positive normal deck vector, with longitude and radial coordinate fixed. -/
def collarMeridianDeck : CollarLogCoordinates := (0, (0, 2 * Real.pi))

/-- The actual projected positive normal loop, at an explicit positive inner radius. -/
def collarPositiveMeridian (K : Representative) :
    Path (collarComplementCover K 0) (collarComplementCover K 0) :=
  ((Path.segment 0 collarMeridianDeck).map (collarComplementCover_contMDiff K).continuous).cast
    rfl (by simpa only [zero_add, collarMeridianDeck] using
      (collarComplementCover_meridian_period K 0).symm)

@[simp] theorem collarPositiveMeridian_apply (K : Representative) (t : unitInterval) :
    collarPositiveMeridian K t = collarComplementCover K (Path.segment 0 collarMeridianDeck t) := rfl

/-- Literal geometric orientation and radius, on the existing tube map. -/
theorem collarPositiveMeridian_actual (K : Representative) (t : unitInterval) :
    (collarPositiveMeridian K t : S3) =
      tubeMap K (1, Real.exp (collarRadialCoordinate (innerRadius K) 0) •
        circleCoordinates (Circle.exp (2 * Real.pi * (t : ℝ)))) := by
  simp [collarPositiveMeridian_apply, collarComplementCover_coe, Path.segment_apply,
    AffineMap.lineMap_apply, collarMeridianDeck, vsub_eq_sub, vadd_eq_add,
    collarInnerPolar, collarLogPolar, collarRadialReparam, polarPoint, smul_eq_mul,
    mul_comm (t : ℝ) (2 * Real.pi)]

/-- The actual based normal class includes the supplied genuine reference path. -/
def collarBasedPositiveMeridian (K : Representative) (b : Complement K)
    (p : (x : Complement K) → Path.Homotopic.Quotient b x) : FundamentalGroup (Complement K) b :=
  ((p (collarComplementCover K 0)).trans (Path.Homotopic.Quotient.mk (collarPositiveMeridian K))).trans
    (p (collarComplementCover K 0)).symm

@[simp] theorem diagonalProjection_diagonalInjection (a : ℝ) :
    SU2Coordinates.diagonalProjection (SU2Coordinates.diagonalInjection a) = a := by
  change (SU2Coordinates.coordinateIsometry.symm (SU2Coordinates.coordinateIsometry (a, 0))).1 = a
  rw [LinearIsometryEquiv.symm_apply_apply]

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (B : complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K))
local instance collarPeriodComplement_locallyPathConnected : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K
local notation "R₀" => complementFlatHolonomy K (zeroComplementForm K) (zeroComplementForm_su2 K)
  (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K) b

/-- The actual native additive cocycle is exactly the constructed cover
primitive increment around the true positive normal loop. -/
theorem collarOriginalCocycle_eq_increment
    (hB : ∀ x v, SU2Coordinates.rootProjection (B.val x v) = 0) (q : ℝ) :
    zeroOriginalClosedFormCocycle K b p B (collarBasedPositiveMeridian K b p) =
      collarOriginalLiePrimitive K B q collarMeridianDeck - collarOriginalLiePrimitive K B q 0 := by
  rw [zeroOriginalClosedFormCocycle_apply]
  change primitiveMonodromyCocycle (complementSimplyConnectedOpenCover K) p R₀
    (zeroClosedPrimitive K b p B) (zeroClosedPrimitive_shift K b p B)
    (collarBasedPositiveMeridian K b p) = _
  rw [trivialPrimitiveMonodromyCocycle_apply _ _ _ _ _ (complementFlatHolonomy_zero K b)]
  rw [collarBasedPositiveMeridian,
    trivialPrimitiveMonodromy_whisker _ _ _ _ _ (complementFlatHolonomy_zero K b)]
  exact trivialPrimitiveCoverPullback_loop_increment (complementSimplyConnectedOpenCover K) p R₀
    (zeroClosedPrimitive K b p B) (zeroClosedPrimitive_shift K b p B)
    (collarComplementCover K) (collarOriginalLiePrimitive K B q) (complementFlatHolonomy_zero K b)
    (collarAdditiveLift_continuous K b p B hB q) (Path.segment 0 collarMeridianDeck)
    (collarPositiveMeridian K) (fun _ => rfl)

/-- Exact scalar period formula, retaining the actual connection sign. -/
theorem collarCoverPrimitive_period_formula
    (hB : ∀ x v, SU2Coordinates.rootProjection (B.val x v) = 0) (q : ℝ) :
    collarCoverPrimitive K B q collarMeridianDeck =
      SU2Coordinates.diagonalProjection
        (zeroOriginalClosedFormCocycle K b p B (collarBasedPositiveMeridian K b p)) +
        q * (2 * Real.pi) := by
  have he := congrArg SU2Coordinates.diagonalProjection (collarOriginalCocycle_eq_increment K b p B hB q)
  simp only [map_sub, collarOriginalLiePrimitive, diagonalProjection_diagonalInjection,
    collarOriginalScalarPrimitive, collarMeridianDeck, Prod.snd_zero, mul_zero,
    collarCoverPrimitive, segmentPrimitive_base, sub_zero] at he
  dsimp only [collarCoverPrimitive, collarMeridianDeck]
  linarith

/-- The genuine prescribed additive normal period kills the actual residual
segment integral, without passing to a phase modulo integers. -/
theorem collarCoverPrimitive_period_zero
    (hB : ∀ x v, SU2Coordinates.rootProjection (B.val x v) = 0) (q : ℝ)
    (hperiod : SU2Coordinates.diagonalProjection
      (zeroOriginalClosedFormCocycle K b p B (collarBasedPositiveMeridian K b p)) = -(q * (2 * Real.pi))) :
    collarCoverPrimitive K B q collarMeridianDeck = 0 := by
  rw [collarCoverPrimitive_period_formula K b p B hB q, hperiod, neg_add_cancel]

/-- The existing exact integer-cocycle realization supplies the required
additive period as soon as its actual normal-circle character value is one. -/
theorem collarCoverPrimitive_period_zero_of_integer
    (hB : ∀ x v, SU2Coordinates.rootProjection (B.val x v) = 0) (q : ℝ)
    (φ : FundamentalGroup (Complement K) b →* Multiplicative ℤ)
    (hc : zeroOriginalClosedFormCocycle K b p B = integerDiagonalPeriodCocycle φ (-(q * (2 * Real.pi))))
    (hμ : (φ (collarBasedPositiveMeridian K b p)).toAdd = 1) :
    collarCoverPrimitive K B q collarMeridianDeck = 0 := by
  apply collarCoverPrimitive_period_zero K b p B hB q
  rw [hc, integerDiagonalPeriodCocycle_apply, map_smul]
  have hH : SU2Coordinates.diagonalProjection diagonalLie = 1 := by rfl
  simp only [integerCharacterReal, hμ, Int.cast_one, mul_one, hH, smul_eq_mul]

include p in
/-- The existing actual de Rham realization supplies a diagonal closed form
whose constructed residual primitive has zero normal increment. The remaining
topological input is precisely the actual positive normal character value. -/
theorem exists_diagonal_zeroForm_with_zero_collar_period (q : ℝ)
    (φ : FundamentalGroup (Complement K) b →* Multiplicative ℤ)
    (hμ : (φ (collarBasedPositiveMeridian K b p)).toAdd = 1) :
    ∃ B : complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K),
      zeroOriginalClosedFormCocycle K b p B = integerDiagonalPeriodCocycle φ (-(q * (2 * Real.pi))) ∧
      (∀ x v, SU2Coordinates.rootProjection (B.val x v) = 0) ∧
      collarCoverPrimitive K B q collarMeridianDeck = 0 := by
  obtain ⟨B, hc, hB⟩ := exists_diagonal_zeroForm_with_integer_periods K b p φ (-(q * (2 * Real.pi)))
  exact ⟨B, hc, hB, collarCoverPrimitive_period_zero_of_integer K b p B hB q φ hc hμ⟩

end KnotHolonomy.Dots.Development.FlatCorrespondence
