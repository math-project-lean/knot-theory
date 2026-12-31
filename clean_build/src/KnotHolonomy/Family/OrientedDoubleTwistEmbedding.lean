import KnotHolonomy.Geometry.OrientedSphereChart
import KnotHolonomy.Family.DoubleTwistEmbedding
import KnotHolonomy.Family.DoubleTwistCrossingIndex

/-!
# A separately versioned oriented-chart representative of the actual double twist

The spatial source curve is the same proved `DoubleTwistCurve.circleCurve`.
Only this new module uses the explicitly positive outward-oriented sphere chart.
The old representative, old knot constructor, and earlier consumer interfaces
remain unchanged. No equivalence with that old constructor or Conway-family
identification is asserted.
-/

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Family.OrientedDoubleTwistEmbedding
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve
open KnotHolonomy.Unknotting KnotHolonomy.Geometry

local instance : Fact (Module.finrank ℝ SphereChart.E4 = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Genuine immersion transport through the actual corrected sphere chart. -/
theorem embedding_comp_isImmersion {f : Circle → SphereChart.R3}
    (hf : Manifold.IsImmersion (𝓡 1) 𝓘(ℝ, SphereChart.R3) ∞ f) :
    Manifold.IsImmersion (𝓡 1) (𝓡 3) ∞ (OrientedSphereChart.embedding ∘ f) := by
  have hc := hf.comp_diffeomorph OrientedSphereChart.coordinateChange.toDiffeomorph
  have hs := EndpointEmbedding.embedding_comp_isImmersion hc
  convert hs using 1
  funext z
  rfl

/-- Realize any actual three-space circle embedding using the fixed positive chart. -/
def representativeOfSpaceEmbedding
    (f : TauCeti.SmoothCircleEmbedding 𝓘(ℝ, SphereChart.R3) SphereChart.R3) :
    KnotType.Representative :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (OrientedSphereChart.embedding ∘ f)
    ⟨embedding_comp_isImmersion f.isImmersion,
      OrientedSphereChart.embedding.isEmbedding.comp f.isEmbedding⟩

@[simp] theorem representativeOfSpaceEmbedding_apply
    (f : TauCeti.SmoothCircleEmbedding 𝓘(ℝ, SphereChart.R3) SphereChart.R3) (z : Circle) :
    representativeOfSpaceEmbedding f z = OrientedSphereChart.embedding (f z) := rfl

/-- Exact pointwise correction relative to the frozen sphere chart, with no knot equivalence claim. -/
theorem representativeOfSpaceEmbedding_frozen_coordinates
    (f : TauCeti.SmoothCircleEmbedding 𝓘(ℝ, SphereChart.R3) SphereChart.R3) (z : Circle) :
    representativeOfSpaceEmbedding f z =
      SphereChart.embedding (OrientedSphereChart.coordinateChange (f z)) := rfl

/-- The actual knot class realized by this explicit version of the sphere chart. -/
def knotOfSpaceEmbedding
    (f : TauCeti.SmoothCircleEmbedding 𝓘(ℝ, SphereChart.R3) SphereChart.R3) : KnotType.Knot :=
  KnotType.mk (representativeOfSpaceEmbedding f)

/-- Versioned genuine sphere representative of the same actual double-twist source curve. -/
def actualRepresentative (m : ℕ) : KnotType.Representative :=
  representativeOfSpaceEmbedding (DoubleTwistEmbedding.spaceEmbedding m)

@[simp] theorem actualRepresentative_apply (m : ℕ) (z : Circle) :
    actualRepresentative m z = OrientedSphereChart.embedding (circleCurve m z) := rfl

/-- The sphere representative has the actual smooth-embedding predicate. -/
theorem actualRepresentative_isSmoothEmbedding (m : ℕ) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (actualRepresentative m) :=
  (actualRepresentative m).isSmoothEmbedding

theorem actualRepresentative_isImmersion (m : ℕ) :
    Manifold.IsImmersion (𝓡 1) (𝓡 3) ∞ (actualRepresentative m) :=
  (actualRepresentative m).isImmersion

theorem actualRepresentative_isEmbedding (m : ℕ) : IsEmbedding (actualRepresentative m) :=
  (actualRepresentative m).isEmbedding

theorem actualRepresentative_injective (m : ℕ) : Injective (actualRepresentative m) :=
  (actualRepresentative m).isEmbedding.injective

/-- Literal relation to the frozen chart applied to the corrected spatial curve. -/
theorem actualRepresentative_frozen_coordinates (m : ℕ) (z : Circle) :
    actualRepresentative m z =
      SphereChart.embedding (OrientedSphereChart.coordinateChange (circleCurve m z)) := rfl

/-- The versioned representative uses exactly the existing one-cycle source clock. -/
theorem actualRepresentative_scaled_exp (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    actualRepresentative m (Circle.exp (2 * Real.pi / period m * t)) =
      OrientedSphereChart.embedding (rawCurve m t) := by
  rw [actualRepresentative_apply, circleCurve_scaled_exp m t ht]

/-- Each literal full-twist traversal is present in the versioned sphere representative. -/
theorem actualRepresentative_box_source (m : ℕ) (b : Fin 4) (t : ℝ)
    (ht : t ∈ Icc (boxStart m b) (boxStart m b + width m)) :
    actualRepresentative m (Circle.exp (2 * Real.pi / period m * t)) =
      OrientedSphereChart.embedding
        (boxTranslation m b + strand (fullPhase m) (boxLabel b) (boxParameter m b t)) := by
  rw [actualRepresentative_scaled_exp m t (DoubleTwistEmbedding.box_source_mem_Ico m b t ht),
    DoubleTwistEmbedding.rawCurve_box_source m b t ht]

/-- The existing exact crossing index supplies the same actual source points in the new chart. -/
theorem actualRepresentative_crossing_source (m : ℕ)
    (q : DoubleTwistCrossingIndex.CrossingIndex m) (i : Fin 2) :
    actualRepresentative m (DoubleTwistCrossingIndex.sourcePoint m q i) =
      OrientedSphereChart.embedding
        (DoubleTwistCrossingIndex.physicalTranslation m q.1 +
          strand (fullPhase m) i (DoubleTwistCrossingIndex.rootParameter m q.2)) := by
  rw [actualRepresentative_apply, DoubleTwistCrossingIndex.circleCurve_sourcePoint]

/-- The actual ambient realization of the versioned representative. -/
def ambientRepresentative (m : ℕ) (z : Circle) : SphereChart.E4 := actualRepresentative m z

@[simp] theorem ambientRepresentative_apply (m : ℕ) (z : Circle) :
    ambientRepresentative m z = OrientedSphereChart.ambientMap (circleCurve m z) := rfl

/-- Exact ambient coordinates at each point of the same spatial source curve. -/
theorem ambientRepresentative_formula (m : ℕ) (z : Circle) :
    ambientRepresentative m z = WithLp.toLp 2
      ![(OrientedSphereChart.squaredRadius (circleCurve m z) - 4) /
          (OrientedSphereChart.squaredRadius (circleCurve m z) + 4),
        4 * circleCurve m z 0 / (OrientedSphereChart.squaredRadius (circleCurve m z) + 4),
        4 * circleCurve m z 1 / (OrientedSphereChart.squaredRadius (circleCurve m z) + 4),
        -4 * circleCurve m z 2 / (OrientedSphereChart.squaredRadius (circleCurve m z) + 4)] :=
  OrientedSphereChart.ambientMap_formula (circleCurve m z)

/-- The coordinate chart frame has the proved positive conformal determinant along this curve. -/
theorem actualRepresentative_chart_frame_det (m : ℕ) (z : Circle) :
    (OrientedSphereChart.outwardFirstFrame (circleCurve m z)).det =
      (4 / (OrientedSphereChart.squaredRadius (circleCurve m z) + 4)) ^ 3 :=
  OrientedSphereChart.outwardFirstFrame_det (circleCurve m z)

/-- Chart orientation is actually outward-positive at every source point. -/
theorem actualRepresentative_chart_frame_det_pos (m : ℕ) (z : Circle) :
    0 < (OrientedSphereChart.outwardFirstFrame (circleCurve m z)).det :=
  OrientedSphereChart.outwardFirstFrame_det_pos (circleCurve m z)

/-- Versioned knot class of the actual double-twist curve in the proved positive chart. -/
def actualKnot (m : ℕ) : KnotType.Knot := KnotType.mk (actualRepresentative m)

@[simp] theorem actualKnot_eq_mk (m : ℕ) : actualKnot m = KnotType.mk (actualRepresentative m) := rfl

theorem actualKnot_eq_knotOfSpaceEmbedding (m : ℕ) :
    actualKnot m = knotOfSpaceEmbedding (DoubleTwistEmbedding.spaceEmbedding m) := rfl

end KnotHolonomy.Family.OrientedDoubleTwistEmbedding
