import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementFamilyDeck
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarMeridianIdentification
import KnotHolonomy.Dots.Development.FlatCorrespondence.PeripheralTorusLoops

/-! Literal generator classes of the actual log-polar collar deck action.
The normal orientation and chosen geometric longitude are explicit; no
preferred-longitude or MAIN presentation identification is inferred. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff
open Set Topology Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Topology.CircleFundamentalGroup
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

/-- The positive original knot-clock deck vector, with normal coordinates fixed. -/
def collarLongitudeDeck : CollarLogCoordinates := (2 * Real.pi, (0, 0))

/-- The actual projected positive geometric longitude loop at the same
explicit positive normal radius as the existing meridian loop. -/
def collarPositiveLongitude (K : Representative) :
    Path (collarComplementCover K 0) (collarComplementCover K 0) :=
  ((Path.segment 0 collarLongitudeDeck).map (collarComplementCover_contMDiff K).continuous).cast
    rfl (by simpa only [zero_add, collarLongitudeDeck] using (collarComplementCover_longitude_period K 0).symm)

/-- Literal geometric points of the positive base-circle loop. -/
theorem collarPositiveLongitude_actual (K : Representative) (t : unitInterval) :
    (collarPositiveLongitude K t : S3) =
      tubeMap K (Circle.exp (2 * Real.pi * (t : ℝ)), collarBaseRadius K • circleCoordinates 1) := by
  change (collarComplementCover K (Path.segment 0 collarLongitudeDeck t) : S3) = _
  simp [collarComplementCover_coe, Path.segment_apply, AffineMap.lineMap_apply,
    collarLongitudeDeck, vsub_eq_sub, vadd_eq_add, collarInnerPolar, collarLogPolar,
    collarRadialReparam, polarPoint, smul_eq_mul, mul_comm (t : ℝ) (2 * Real.pi), collarBaseRadius]

/-- The genuine path equality to the actual fixed-radius first-factor loop,
including the true basepoint casts. -/
theorem collarPositiveLongitude_eq_radial (K : Representative) :
    collarPositiveLongitude K =
      (((positiveLoop.prod (Path.refl (1 : Circle))).map
        (radialTubePoint_contMDiff K (collarBaseRadius K) (collarBaseRadius_pos K)
          (collarBaseRadius_lt_tube K)).continuous).cast
        (collarRadialBase_eq K).symm (collarRadialBase_eq K).symm) := by
  apply Path.ext
  funext t
  apply Subtype.ext
  rw [collarPositiveLongitude_actual]
  simp [Path.cast, positiveLoop_apply, radialTubePoint, radialSource]

variable (K : Representative) (b : Complement K)
  (η : Path.Homotopic.Quotient b (collarComplementCover K 0))

/-- The normal deck class is exactly the old basedRadialMeridian, with its
positive orientation and actual access-whisker cast. -/
theorem collarBasedDeckClass_meridian :
    collarBasedDeckClass K b η collarMeridianDeck
      (by simpa only [zero_add, collarMeridianDeck] using collarComplementCover_meridian_period K 0) =
      basedRadialMeridian K b (collarBaseRadius K) (collarBaseRadius_pos K)
        (collarBaseRadius_lt_tube K) 1 (η.cast rfl (collarRadialBase_eq K)) := by
  change (η.trans (Path.Homotopic.Quotient.mk (collarPositiveMeridian K))).trans η.symm = _
  rw [collarPositiveMeridian_eq_radial, Path.Homotopic.Quotient.mk_cast]
  exact basedWhisker_cast (collarRadialBase_eq K) η _

/-- The other deck class is exactly the actual geometric first-factor radial
torus class already used to construct the unrestricted longitude phase. -/
theorem collarBasedDeckClass_longitude :
    collarBasedDeckClass K b η collarLongitudeDeck
      (by simpa only [zero_add, collarLongitudeDeck] using collarComplementCover_longitude_period K 0) =
      radialPeripheralHom K b (collarBaseRadius K) (collarBaseRadius_pos K)
        (collarBaseRadius_lt_tube K) (η.cast rfl (collarRadialBase_eq K)) peripheralLongitudeTorusClass := by
  change (η.trans (Path.Homotopic.Quotient.mk (collarPositiveLongitude K))).trans η.symm = _
  rw [collarPositiveLongitude_eq_radial, Path.Homotopic.Quotient.mk_cast]
  exact basedWhisker_cast (collarRadialBase_eq K) η _

end KnotHolonomy.Dots.Development.FlatCorrespondence
