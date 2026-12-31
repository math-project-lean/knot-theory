import KnotHolonomy.Topology.SignedConwayTwoBox
import KnotHolonomy.Family.TwoBoxConnectorMovie
import KnotHolonomy.Family.DoubleTwistUpperDisk
import KnotHolonomy.Family.M1ReidemeisterOne

/-!
# Actual geometric identification with explicitly stated Conway conventions

The compact space diffeotopy and its whole-source endpoint equation are reused.
They identify the fixed actual family with the KL positive/negative convention,
which is literally the Tran negative/positive convention in these coordinates.
The intended Tran positive/negative target is not asserted. Its separate native
representative is a literal mirror, not an assumed identity-start isotopy.
-/

noncomputable section
open Set Function
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace KnotHolonomy.Family.DoubleTwistConwayIdentification

open KnotHolonomy.Unknotting KnotHolonomy.Topology.SignedConwayTwoBox
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Dots.SharedGeometry

/-- The actual whole-source reciprocal calculation, including all closure pieces. -/
theorem KL_standardCircle_eq_physical (n k : ℕ) (z : Circle) :
    standardCircle .kauffmanLambropoulou n k .positive .negative z =
      TwoBoxClosedCurve.circleCurve (IntegerTwistTangle.decreasingWord n)
        (IntegerTwistTangle.decreasingWord k) z := by
  rw [standardCircle, TwoTermRationalNumerator.numeratorCircle_eq,
    KL_positive_word, negate_KL_negative_word]

/-- Tran's opposite coefficients have the same actual physical closure, source by source. -/
theorem Tran_oppositeCircle_eq_KL (n k : ℕ) (z : Circle) :
    standardCircle .tran n k .negative .positive z =
      standardCircle .kauffmanLambropoulou n k .positive .negative z := rfl

/-- Exact embedding endpoint, not just an occurrence-code comparison. -/
theorem KL_standardRepresentative_eq_independent (m : ℕ) :
    standardRepresentative .kauffmanLambropoulou m m .positive .negative =
      TwoBoxConnectorMovie.independentRepresentative m := by
  apply TauCeti.SmoothEmbedding.ext
  intro z
  rw [standardRepresentative_apply]
  change Geometry.OrientedSphereChart.embedding
      (standardCircle .kauffmanLambropoulou m m .positive .negative z) =
    Geometry.OrientedSphereChart.embedding
      (TwoBoxClosedCurve.circleCurve (IntegerTwistTangle.decreasingWord m)
        (IntegerTwistTangle.decreasingWord m) z)
  rw [KL_standardCircle_eq_physical]

/-- Actual compact Euclidean diffeotopy with a fully supplied whole-source endpoint.
The source diffeomorphism is part of the proved endpoint, not a hidden input. -/
theorem exists_compact_actual_to_KL_diffeotopy (m : ℕ) (hm : 2 ≤ m) :
    ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ,SphereChart.R3) ∞ SphereChart.R3,
      ∃ K : Set SphereChart.R3, IsCompact K ∧
        (∀ (t : unitInterval) (y : SphereChart.R3), y ∉ K → Φ (t,y) = y) ∧
        ∀ z : Circle, Φ.final (DoubleTwistCurve.circleCurve m z) =
          standardCircle .kauffmanLambropoulou m m .positive .negative
            (TwoBoxSourceClock.sourceDiffeomorph m z) := by
  obtain ⟨Φ,K,hK,hfix,hmove⟩ :=
    TwoBoxConnectorMovie.exists_compact_actual_to_independent_diffeotopy m hm
  refine ⟨Φ,K,hK,hfix,?_⟩
  intro z
  rw [KL_standardCircle_eq_physical]
  exact hmove z

/-- The existing actual space movie yields the positive-chart ambient equivalence. -/
theorem actual_KL_ambientEquiv (m : ℕ) (hm : 2 ≤ m) :
    KnotType.AmbientEquiv (OrientedDoubleTwistEmbedding.actualRepresentative m)
      (standardRepresentative .kauffmanLambropoulou m m .positive .negative) := by
  rw [KL_standardRepresentative_eq_independent]
  exact TwoBoxConnectorMovie.actual_independent_ambientEquiv m hm

/-- The exact identified family is stated with its convention in the type. -/
theorem actualKnot_eq_KLConway (m : ℕ) (hm : 2 ≤ m) :
    OrientedDoubleTwistEmbedding.actualKnot m =
      signedConwayKnot .kauffmanLambropoulou m m .positive .negative :=
  (KnotType.mk_eq_mk_iff _ _).mpr (actual_KL_ambientEquiv m hm)

/-- Tran's negative/positive coefficients, not the intended opposite pair. -/
theorem actualKnot_eq_TranOppositeConway (m : ℕ) (hm : 2 ≤ m) :
    OrientedDoubleTwistEmbedding.actualKnot m =
      signedConwayKnot .tran m m .negative .positive :=
  actualKnot_eq_KLConway m hm

/-- Literal mirror of the identified endpoint; no ambient equivalence of a mirror is claimed. -/
theorem intended_TranRepresentative_literal_mirror (m : ℕ) (z : Circle) :
    standardRepresentative .tran m m .positive .negative z =
      TwoTermRationalNumerator.spherePlaneMirror
        (standardRepresentative .kauffmanLambropoulou m m .positive .negative z) :=
  standardRepresentative_Tran_mirror_KL m m .positive .negative z

/-- Reuse of the already proved actual unknotting bound through the exact knot equality. -/
theorem KL_geometricUnknottingNumber_le (m : ℕ) (hm : 2 ≤ m) :
    geometricUnknottingNumber
      (signedConwayKnot .kauffmanLambropoulou m m .positive .negative) ≤ m := by
  rw [← actualKnot_eq_KLConway m hm]
  exact DoubleTwistUpperDisk.geometricUnknottingNumber_le m

theorem KL_unknottingCost_le (m : ℕ) (hm : 2 ≤ m) :
    unknottingCost
      (signedConwayKnot .kauffmanLambropoulou m m .positive .negative) ≤ (m : ℕ∞) := by
  rw [← actualKnot_eq_KLConway m hm]
  exact DoubleTwistUpperDisk.unknottingCost_le m

/-- The actual disk boundary representative is retained; only its knot class is rewritten. -/
theorem KL_upper_disk (m : ℕ) (hm : 2 ≤ m) :
    ∃ K : KnotType.Representative,
      KnotType.mk K =
        signedConwayKnot .kauffmanLambropoulou m m .positive .negative ∧
      ∃ D : ImmersedDisk K,
        totalDoublePointCount D = m ∧ positiveDoublePointCount D ≤ m := by
  rw [← actualKnot_eq_KLConway m hm]
  exact DoubleTwistUpperDisk.actual_upper_disk m


/-- The existing exact physical-box label correspondence. -/
def standardToActualCrossing (m : ℕ) :
    TwoBoxProjection.CrossingIndex m m ≃ DoubleTwistCrossingIndex.CrossingIndex m :=
  TwoBoxFamilyCoordinates.crossingIndexEquiv m

/-- The actual source diffeomorphism sends every old crossing source to its
independently generated native numerator source, on both strands. -/
theorem sourceDiffeomorph_crossingSource (m : ℕ)
    (q : TwoBoxProjection.CrossingIndex m m) (i : Fin 2) :
    TwoBoxSourceClock.sourceDiffeomorph m
        (DoubleTwistCrossingIndex.sourcePoint m (standardToActualCrossing m q) i) =
      TwoBoxProjection.crossingSource q i := by
  change TwoBoxSourceClock.sourceDiffeomorph m
      (DoubleTwistCrossingIndex.sourcePoint m
        (TwoBoxFamilyCoordinates.crossingIndexEquiv m q) i) = _
  rw [DoubleTwistCrossingIndex.sourcePoint, TwoBoxFamilyCoordinates.oldBoxClock_cell,
    TwoBoxProjection.crossingSource, TwoBoxFamilyCoordinates.newBoxClock_cell]
  apply TwoBoxSourceClock.sourceDiffeomorph_oldBoxClock
  cases q with
  | inl j =>
    exact ⟨(TwoBoxProjection.cellSource_mem_Ioo (2*m) j).1.le,
      (TwoBoxProjection.cellSource_mem_Ioo (2*m) j).2.le⟩
  | inr j =>
    exact ⟨(TwoBoxProjection.cellSource_mem_Ioo (2*m) j).1.le,
      (TwoBoxProjection.cellSource_mem_Ioo (2*m) j).2.le⟩

/-- The physical heights agree at every corresponding native crossing source. -/
theorem crossing_height_transport (m : ℕ)
    (q : TwoBoxProjection.CrossingIndex m m) (i : Fin 2) :
    standardCircle .kauffmanLambropoulou m m .positive .negative
        (TwoBoxProjection.crossingSource q i) 2 =
      DoubleTwistCrossingIndex.actualHeight m
        (DoubleTwistCrossingIndex.sourcePoint m (standardToActualCrossing m q) i) := by
  rw [KL_standardCircle_eq_physical]
  exact TwoBoxFamilyCoordinates.height_transport m q i

/-- Over choices are transferred at actual native ordered doubles, not code symbols. -/
theorem crossing_over_transport (m : ℕ) (q : TwoBoxProjection.CrossingIndex m m) :
    (standardDiagram .kauffmanLambropoulou m m .positive .negative).over
        (standardCrossingDouble .kauffmanLambropoulou m m .positive .negative q) =
      (DoubleTwistDiagram.actualDiagram m).over
        (DoubleTwistDiagram.actualCrossingDouble m (standardToActualCrossing m q)) :=
  TwoBoxFamilyCoordinates.over_transport m q

/-- Reversing the ordered pair transfers the complementary over choice as well. -/
theorem crossing_swapped_over_transport (m : ℕ) (q : TwoBoxProjection.CrossingIndex m m) :
    (standardDiagram .kauffmanLambropoulou m m .positive .negative).over
        (swapDouble (standardCrossingDouble
          .kauffmanLambropoulou m m .positive .negative q)) =
      (DoubleTwistDiagram.actualDiagram m).over
        (swapDouble (DoubleTwistDiagram.actualCrossingDouble m (standardToActualCrossing m q))) :=
  TwoBoxFamilyCoordinates.over_swap_transport m q

/-- Exact exhaustive source order, reused from the proved finite clock supplier. -/
theorem standard_preimages_in_actual_source_order (m : ℕ) :
    (standardDiagram .kauffmanLambropoulou m m .positive .negative).crossingPreimages =
      Set.range (TwoBoxFamilyCoordinates.rankedNewSourcePoint m) :=
  TwoBoxFamilyCoordinates.newDiagram_preimages_in_source_order m

/-- True three-crossing m=1 free reduction, reused from frozen RI169. -/
theorem m1_actual_three_crossing_reduction :
    FreeEquiv M1TriangleReplacement.beforeDiagram M1ReidemeisterOne.threeDiagram :=
  M1ReidemeisterOne.original_to_three

/-- The actual retained m=1 oriented crossing determinants are positive. This
calibrates the coordinate sign; it asserts no named standard m=1 ambient isotopy. -/
theorem m1_retained_overUnderDet_pos (q : Fin 3) :
    0 < if M1ReidemeisterOne.threeDiagram.over (M1ReidemeisterOne.retainedDouble q) then
      TwoBoxProjection.det2
        (angularTangent M1ReidemeisterOne.threeDiagram.curve
          (M1ReidemeisterOne.retainedDouble q).val.1)
        (angularTangent M1ReidemeisterOne.threeDiagram.curve
          (M1ReidemeisterOne.retainedDouble q).val.2)
    else
      TwoBoxProjection.det2
        (angularTangent M1ReidemeisterOne.threeDiagram.curve
          (M1ReidemeisterOne.retainedDouble q).val.2)
        (angularTangent M1ReidemeisterOne.threeDiagram.curve
          (M1ReidemeisterOne.retainedDouble q).val.1) :=
  M1ReidemeisterOne.retained_overFirst_det_pos q

end KnotHolonomy.Family.DoubleTwistConwayIdentification
