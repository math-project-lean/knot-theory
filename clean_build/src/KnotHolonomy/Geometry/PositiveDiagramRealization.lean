import KnotHolonomy.Family.DoubleTwistDiagram
import KnotHolonomy.Family.OrientedDoubleTwistEmbedding
import KnotHolonomy.Geometry.OrientedSphereTransport

/-!
# Fresh diagram realizations through the explicitly positive sphere chart

The existing independent Diagram and its frozen realization are retained.
Compatible planar heights construct actual space embeddings, which are then
realized through OrientedSphereChart. Height independence is proved by applying
the existing chart-isotopy theorem to the fixed coordinate correction of the
actual interpolation family.

This module proves literal realization of the actual double-twist diagram in
the positive chart. It assumes and proves no named Conway-family identification,
and asserts no knot equality between the frozen and positive chart versions.
-/

noncomputable section
open Set Function
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace KnotHolonomy.Geometry.PositiveDiagramRealization

open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Family

/-- The actual smooth spatial lift of an independently compatible height. -/
def spaceEmbeddingWithHeight (D : Diagram) (h : Circle → ℝ)
    (hh : CompatibleHeight D h) :
    TauCeti.SmoothCircleEmbedding 𝓘(ℝ, SphereChart.R3) SphereChart.R3 :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (PlanarLift.lift D.curve h)
    hh.lift_isSmoothEmbedding

@[simp] theorem spaceEmbeddingWithHeight_apply (D : Diagram) (h : Circle → ℝ)
    (hh : CompatibleHeight D h) (z : Circle) :
    spaceEmbeddingWithHeight D h hh z = PlanarLift.lift D.curve h z := rfl

/-- Realize the actual spatial lift through the fixed outward-positive chart. -/
def realizationWithHeight (D : Diagram) (h : Circle → ℝ)
    (hh : CompatibleHeight D h) : KnotType.Representative :=
  OrientedDoubleTwistEmbedding.representativeOfSpaceEmbedding
    (spaceEmbeddingWithHeight D h hh)

@[simp] theorem realizationWithHeight_apply (D : Diagram) (h : Circle → ℝ)
    (hh : CompatibleHeight D h) (z : Circle) :
    realizationWithHeight D h hh z =
      OrientedSphereChart.embedding (PlanarLift.lift D.curve h z) := rfl

/-- The positive-chart realization at the independently constructed canonical height. -/
def realization (D : Diagram) : KnotType.Representative :=
  realizationWithHeight D D.diagramHeight (CompatibleHeight.canonical D)

/-- The knot class of the fresh positive-chart diagram realization. -/
def realize (D : Diagram) : KnotType.Knot := KnotType.mk (realization D)

@[simp] theorem realization_apply (D : Diagram) (z : Circle) :
    realization D z = OrientedSphereChart.embedding (D.spaceCurve z) := rfl

@[simp] theorem realizationWithHeight_canonical (D : Diagram) :
    realizationWithHeight D D.diagramHeight (CompatibleHeight.canonical D) =
      realization D := rfl

/-- Literal chart transport, with no ambient-isotopy assertion about the transport itself. -/
theorem sphereTransport_realizationWithHeight (D : Diagram) (h : Circle → ℝ)
    (hh : CompatibleHeight D h) (z : Circle) :
    OrientedSphereTransport.sphereTransport (D.realizationWithHeight h hh z) =
      realizationWithHeight D h hh z := by
  rw [Diagram.realizationWithHeight_apply, realizationWithHeight_apply]
  exact OrientedSphereTransport.sphereTransport_frozenEmbedding _

/-- An actual space-embedding isotopy induces ambient equivalence through the
positive chart. The fixed coordinate correction is applied to the whole family,
rather than claiming equality of frozen and positive knot constructors. -/
theorem ambientEquiv_of_positiveChartIsotopy
    (F : ℝ × Circle → PlanarLift.Space)
    (hF : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 1)) 𝓘(ℝ, PlanarLift.Space) ∞ F)
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, PlanarLift.Space) ∞
        (fun z => F (t, z)))
    {K L : KnotType.Representative}
    (hK : ∀ z, K z = OrientedSphereChart.embedding (F (0, z)))
    (hL : ∀ z, L z = OrientedSphereChart.embedding (F (1, z))) :
    KnotType.AmbientEquiv K L := by
  apply ambientEquiv_of_chartIsotopy
    (fun p => OrientedSphereChart.coordinateChange (F p))
  · exact OrientedSphereChart.coordinateChange.toDiffeomorph.contMDiff.comp hF
  · intro t ht
    exact ⟨(hemb t ht).isImmersion.comp_diffeomorph
        OrientedSphereChart.coordinateChange.toDiffeomorph,
      OrientedSphereChart.coordinateChange.toHomeomorph.isEmbedding.comp
        (hemb t ht).isEmbedding⟩
  · intro z
    exact hK z
  · intro z
    exact hL z

/-- Two actual compatible heights give ambient-equivalent positive-chart realizations. -/
theorem height_realization_ambientEquiv {D : Diagram} {h g : Circle → ℝ}
    (hh : CompatibleHeight D h) (hg : CompatibleHeight D g) :
    KnotType.AmbientEquiv (realizationWithHeight D h hh)
      (realizationWithHeight D g hg) := by
  apply ambientEquiv_of_positiveChartIsotopy (HeightIndependence.family D h g)
    (HeightIndependence.family_contMDiff hh hg)
    (HeightIndependence.family_slice_isSmoothEmbedding hh hg)
  · intro z
    simp only [realizationWithHeight_apply, HeightIndependence.family_zero]
  · intro z
    simp only [realizationWithHeight_apply, HeightIndependence.family_one]

/-- Positive-chart knot classes are independent of an actual compatible height. -/
theorem height_realization_eq {D : Diagram} {h g : Circle → ℝ}
    (hh : CompatibleHeight D h) (hg : CompatibleHeight D g) :
    KnotType.mk (realizationWithHeight D h hh) =
      KnotType.mk (realizationWithHeight D g hg) :=
  (KnotType.mk_eq_mk_iff _ _).mpr (height_realization_ambientEquiv hh hg)

/-- Every compatible-height realization has the fresh canonical positive knot class. -/
theorem height_realization_eq_canonical {D : Diagram} {h : Circle → ℝ}
    (hh : CompatibleHeight D h) :
    KnotType.mk (realizationWithHeight D h hh) = realize D := by
  simpa only [realizationWithHeight_canonical, realize] using
    height_realization_eq hh (CompatibleHeight.canonical D)

/-- The already proved actual height is compatible with the actual independent diagram. -/
theorem actualDiagram_compatibleHeight (m : ℕ) :
    CompatibleHeight (DoubleTwistDiagram.actualDiagram m)
      (DoubleTwistCrossingIndex.actualHeight m) :=
  DoubleTwistDiagram.actualDiagram_compatibleHeight m

/-- The actual-height positive diagram realization is literally the versioned
positive-chart representative of the actual spatial source curve. -/
theorem actualDiagram_realizationWithHeight (m : ℕ) :
    realizationWithHeight (DoubleTwistDiagram.actualDiagram m)
      (DoubleTwistCrossingIndex.actualHeight m) (actualDiagram_compatibleHeight m) =
      OrientedDoubleTwistEmbedding.actualRepresentative m := by
  apply TauCeti.SmoothEmbedding.ext
  intro z
  rw [realizationWithHeight_apply, OrientedDoubleTwistEmbedding.actualRepresentative_apply]
  exact congrArg OrientedSphereChart.embedding
    (congrFun (DoubleTwistDiagram.actualDiagram_lift m) z)

/-- The fresh positive realization of the independent actual diagram has the
actual positive-chart knot class. This proves no named Conway-family identity. -/
theorem actualDiagram_realize (m : ℕ) :
    realize (DoubleTwistDiagram.actualDiagram m) =
      OrientedDoubleTwistEmbedding.actualKnot m := by
  calc
    realize (DoubleTwistDiagram.actualDiagram m) =
        KnotType.mk (realizationWithHeight (DoubleTwistDiagram.actualDiagram m)
          (DoubleTwistCrossingIndex.actualHeight m) (actualDiagram_compatibleHeight m)) :=
      (height_realization_eq_canonical (actualDiagram_compatibleHeight m)).symm
    _ = KnotType.mk (OrientedDoubleTwistEmbedding.actualRepresentative m) :=
      congrArg KnotType.mk (actualDiagram_realizationWithHeight m)
    _ = OrientedDoubleTwistEmbedding.actualKnot m := rfl

end KnotHolonomy.Geometry.PositiveDiagramRealization
