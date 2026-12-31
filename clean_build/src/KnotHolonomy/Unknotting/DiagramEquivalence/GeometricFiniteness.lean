import KnotHolonomy.Unknotting.DiagramEquivalence.MoviePath
import KnotHolonomy.Unknotting.DiagramEquivalence.ChartRepresentatives
import KnotHolonomy.Unknotting.DiagramEquivalence.RoundUnknot
import KnotHolonomy.Unknotting.UnknottingNumber

/-!
# Universal finiteness of the actual geometric unknotting cost

Every actual smooth S3 knot is moved by a genuine ambient diffeotopy into the
fixed sphere chart. In R3, the proved Sard construction supplies a finite
crossing movie to the round curve. Actual ambient extensions on regular
intervals and actual CrossingHomotopy witnesses at isolated events assemble
it into an ExactPath of the existing Crossing relation. The round endpoint
is identified with the original great-circle unknot by an explicit diffeotopy.

No diagram existence, Reidemeister completeness, or finiteness assumption is
used. Equality with the independently defined diagram cost remains a separate
part of the active goal.
-/

noncomputable section
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence
open KnotType

/-- Every actual smooth knot has a finite path of actual geometric crossing changes to the unknot. -/
theorem exists_geometric_unknotting_path (k : Knot) :
    ∃ n : ℕ, ExactPath Crossing n k unknot := by
  obtain ⟨K, rfl⟩ := mk_surjective k
  let R := ChartRepresentatives.fixedChartRepresentative K
  have hg : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, PlanarLift.Space) ∞
      Diagram.round.spaceCurve :=
    ⟨Diagram.round.spaceCurve_isImmersion, Diagram.round.spaceCurve_isClosedEmbedding.isEmbedding⟩
  obtain ⟨n, hn⟩ := MoviePath.exists_exactPath_lifts R.isSmoothEmbedding hg
  have hR : MovieCrossing.liftRepresentative R R.isSmoothEmbedding =
      ChartRepresentatives.realizeSpace R := by
    apply TauCeti.SmoothEmbedding.ext
    intro z
    rfl
  have hround : MovieCrossing.liftRepresentative Diagram.round.spaceCurve hg =
      Diagram.round.realization := by
    apply TauCeti.SmoothEmbedding.ext
    intro z
    rfl
  have hstart : mk (MovieCrossing.liftRepresentative R R.isSmoothEmbedding) = mk K :=
    (congrArg mk hR).trans (ChartRepresentatives.mk_realizeSpace_fixedChartRepresentative K)
  have hfinish : mk (MovieCrossing.liftRepresentative Diagram.round.spaceCurve hg) = unknot :=
    (congrArg mk hround).trans Diagram.round_realize_eq_unknot
  exact ⟨n, by simpa only [hstart, hfinish] using hn⟩

/-- Actual geometric crossing reachability holds for every smooth S3 knot. -/
theorem geometric_unknot_reachable (k : Knot) : Relation.ReflTransGen Crossing k unknot := by
  obtain ⟨n, hn⟩ := exists_geometric_unknotting_path k
  exact hn.reachable

/-- The previously extended geometric crossing cost is always finite. -/
theorem geometric_unknottingCost_ne_top (k : Knot) : unknottingCost k ≠ ⊤ :=
  (unknottingCost_ne_top_iff k).mpr (geometric_unknot_reachable k)

theorem geometric_unknottingCost_lt_top (k : Knot) : unknottingCost k < ⊤ :=
  lt_top_iff_ne_top.mpr (geometric_unknottingCost_ne_top k)

/-- The natural-valued geometric unknotting number, justified by universal finiteness. -/
def geometricUnknottingNumber (k : Knot) : ℕ := (unknottingCost k).toNat

/-- Casting the natural geometric value recovers exactly the original extended cost. -/
@[simp] theorem geometricUnknottingNumber_cast (k : Knot) :
    (geometricUnknottingNumber k : ℕ∞) = unknottingCost k :=
  ENat.natCast_toNat (geometric_unknottingCost_ne_top k)

/-- The natural geometric value is attained by an actual minimum crossing path. -/
theorem geometricUnknottingNumber_minimal (k : Knot) :
    ExactPath Crossing (geometricUnknottingNumber k) k unknot ∧
      ∀ n, ExactPath Crossing n k unknot → geometricUnknottingNumber k ≤ n :=
  (unknottingCost_eq_nat_iff k (geometricUnknottingNumber k)).mp
    (geometricUnknottingNumber_cast k).symm

end KnotHolonomy.Unknotting.DiagramEquivalence
