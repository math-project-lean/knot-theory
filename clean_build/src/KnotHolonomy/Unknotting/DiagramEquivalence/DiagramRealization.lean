import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramHeight
import KnotHolonomy.Unknotting.DiagramEquivalence.CurveImmersion
import KnotHolonomy.Unknotting.EndpointEmbedding
import KnotHolonomy.Unknotting.KnotType

/-!
# Actual smooth knot realizations of independent plane diagrams

The diagram supplies only a smooth plane immersion and finite crossing data.
Height interpolation separates all crossings, and the inverse-function
immersion theorem supplies genuine immersion charts. Thus the result below
is an actual TauCeti smooth circle embedding in S3, not assumed realization
data. Independence under Reidemeister moves and surjectivity are separate.
-/

noncomputable section
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence
namespace Diagram

local instance : Fact (Module.finrank ℝ SphereChart.E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The actual spatial curve has the chart-normal-form immersion property. -/
theorem spaceCurve_isImmersion (D : Diagram) :
    Manifold.IsImmersion (𝓡 1) 𝓘(ℝ, PlanarLift.Space) ∞ D.spaceCurve :=
  circle_isImmersion_of_isDiffImmersionAt D.spaceCurve_contMDiff D.spaceCurve_isDiffImmersionAt

/-- Realize every independent smooth plane diagram as a genuine smooth knot in S3. -/
def realization (D : Diagram) : KnotType.Representative :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding
    (SphereChart.embedding ∘ D.spaceCurve)
    ⟨EndpointEmbedding.embedding_comp_isImmersion D.spaceCurve_isImmersion,
      SphereChart.embedding.isEmbedding.comp D.spaceCurve_isClosedEmbedding.isEmbedding⟩

@[simp] theorem realization_apply (D : Diagram) (z : Circle) :
    D.realization z = SphereChart.embedding (D.spaceCurve z) := rfl

/-- The unoriented ambient knot class of the constructed spatial realization. -/
def realize (D : Diagram) : KnotType.Knot := KnotType.mk D.realization

/-- The actual sphere realization recovers the constructed spatial coordinates. -/
theorem coordinates_realization (D : Diagram) (z : Circle) :
    SphereChart.euclideanCoordinates.symm
      (stereographic' 3 SphereChart.northPole (D.realization z)) = D.spaceCurve z := by
  change SphereChart.euclideanCoordinates.symm
    (stereographic' 3 SphereChart.northPole
      ((stereographic' 3 SphereChart.northPole).symm
        (SphereChart.euclideanCoordinates (D.spaceCurve z)))) = _
  rw [(stereographic' 3 SphereChart.northPole).right_inv (by simp)]
  exact SphereChart.euclideanCoordinates.symm_apply_apply _

/-- The planar projection of the actual realization is precisely the original diagram. -/
theorem projection_realization (D : Diagram) (z : Circle) :
    PlanarLift.projection (SphereChart.euclideanCoordinates.symm
      (stereographic' 3 SphereChart.northPole (D.realization z))) = D.curve z := by
  rw [coordinates_realization, projection_spaceCurve]

/-- The third recovered coordinate is the constructed height. -/
theorem height_realization (D : Diagram) (z : Circle) :
    (SphereChart.euclideanCoordinates.symm
      (stereographic' 3 SphereChart.northPole (D.realization z))) 2 = D.diagramHeight z := by
  rw [coordinates_realization]
  rfl

/-- The actual realization has exactly the diagram's specified over/under order. -/
theorem realization_over_iff (D : Diagram) (c : OrderedDouble D.curve) :
    (SphereChart.euclideanCoordinates.symm
      (stereographic' 3 SphereChart.northPole (D.realization c.val.1))) 2 >
    (SphereChart.euclideanCoordinates.symm
      (stereographic' 3 SphereChart.northPole (D.realization c.val.2))) 2 ↔ D.over c = true := by
  rw [height_realization, height_realization]
  exact D.diagramHeight_gt_iff_over c

end Diagram
end KnotHolonomy.Unknotting.DiagramEquivalence
