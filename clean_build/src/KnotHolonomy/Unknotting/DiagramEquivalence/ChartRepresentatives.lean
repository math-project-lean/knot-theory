import KnotHolonomy.Unknotting.DiagramEquivalence.MoveOffPole
import KnotHolonomy.Unknotting.EndpointEmbedding

/-!
# Actual representatives in the fixed Euclidean sphere chart

A representative avoiding northPole projects to a genuine smooth embedding
of the circle in coordinate three-space. Re-embedding through the same fixed
chart returns it pointwise. Applying the explicit ambient motion from
MoveOffPole yields such coordinates for every sphere knot, preserving its
ambient isotopy class.
-/

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence.ChartRepresentatives

open SphereChart

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- Genuine smooth circle embeddings in the fixed coordinate three-space. -/
abbrev SpaceRepresentative := TauCeti.SmoothCircleEmbedding 𝓘(ℝ, R3) R3

/-- The fixed stereographic chart in ordinary coordinate-function space. -/
def chartProjection : OpenPartialHomeomorph S3 R3 :=
  (stereographic' 3 northPole).trans
    euclideanCoordinates.symm.toHomeomorph.toOpenPartialHomeomorph

@[simp] theorem chartProjection_apply (x : S3) :
    chartProjection x = euclideanCoordinates.symm (stereographic' 3 northPole x) := rfl

@[simp] theorem chartProjection_source : chartProjection.source = {northPole}ᶜ := by
  simp [chartProjection]

private theorem stereo_mem_maximalAtlas :
    stereographic' 3 northPole ∈ IsManifold.maximalAtlas (𝓡 3) ∞ S3 :=
  IsManifold.subset_maximalAtlas ⟨northPole, rfl⟩

theorem chartProjection_contMDiffOn :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, R3) ∞ chartProjection chartProjection.source :=
  euclideanCoordinates.symm.contDiff.contMDiff.comp_contMDiffOn
    ((contMDiffOn_of_mem_maximalAtlas stereo_mem_maximalAtlas).mono (fun _ hx => hx.1))

theorem chartProjection_symm_contMDiffOn :
    ContMDiffOn 𝓘(ℝ, R3) (𝓡 3) ∞ chartProjection.symm chartProjection.target :=
  embedding.contMDiff.contMDiffOn

/-- The actual coordinate formula, independent of its smoothness proof. -/
def coordinates (K : KnotType.Representative) (z : Circle) : R3 :=
  euclideanCoordinates.symm (stereographic' 3 northPole (K z))

/-- The chart normal form transports the sphere immersion to coordinate three-space. -/
theorem coordinates_isImmersion (K : KnotType.Representative)
    (hAvoid : ∀ z, K z ≠ northPole) :
    Manifold.IsImmersion (𝓡 1) 𝓘(ℝ, R3) ∞ (coordinates K) := by
  exact EndpointEmbedding.isImmersion_postcompose chartProjection euclideanCoordinates.symm
    chartProjection_contMDiffOn chartProjection_symm_contMDiffOn K.isImmersion
    (fun z => by simpa using hAvoid z)

/-- Re-embedding the coordinates gives back the exact sphere point. -/
theorem embedding_coordinates (K : KnotType.Representative)
    (hAvoid : ∀ z, K z ≠ northPole) (z : Circle) :
    embedding (coordinates K z) = K z := by
  change (stereographic' 3 northPole).symm
    (euclideanCoordinates (euclideanCoordinates.symm (stereographic' 3 northPole (K z)))) = K z
  rw [euclideanCoordinates.apply_symm_apply]
  exact (stereographic' 3 northPole).left_inv (by simpa using hAvoid z)

theorem coordinates_injective (K : KnotType.Representative)
    (hAvoid : ∀ z, K z ≠ northPole) : Function.Injective (coordinates K) := by
  intro z w h
  apply K.isEmbedding.injective
  have he := congrArg embedding h
  simpa only [embedding_coordinates K hAvoid] using he

/-- Circle compactness upgrades the injective coordinate map to a closed embedding. -/
theorem coordinates_isClosedEmbedding (K : KnotType.Representative)
    (hAvoid : ∀ z, K z ≠ northPole) : Topology.IsClosedEmbedding (coordinates K) :=
  (coordinates_isImmersion K hAvoid).contMDiff.continuous.isClosedEmbedding
    (coordinates_injective K hAvoid)

/-- A genuine coordinate-space smooth embedding of a knot avoiding the fixed pole. -/
def chartRepresentative (K : KnotType.Representative)
    (hAvoid : ∀ z, K z ≠ northPole) : SpaceRepresentative :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (coordinates K)
    ⟨coordinates_isImmersion K hAvoid, (coordinates_isClosedEmbedding K hAvoid).isEmbedding⟩

@[simp] theorem chartRepresentative_apply (K : KnotType.Representative)
    (hAvoid : ∀ z, K z ≠ northPole) (z : Circle) :
    chartRepresentative K hAvoid z = euclideanCoordinates.symm (stereographic' 3 northPole (K z)) := rfl

@[simp] theorem embedding_chartRepresentative (K : KnotType.Representative)
    (hAvoid : ∀ z, K z ≠ northPole) (z : Circle) :
    embedding (chartRepresentative K hAvoid z) = K z :=
  embedding_coordinates K hAvoid z

/-- Re-embed a genuine coordinate-space representative in the fixed sphere chart. -/
def realizeSpace (R : SpaceRepresentative) : KnotType.Representative :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (embedding ∘ R)
    ⟨EndpointEmbedding.embedding_comp_isImmersion R.isImmersion,
      embedding.isEmbedding.comp R.isEmbedding⟩

@[simp] theorem realizeSpace_apply (R : SpaceRepresentative) (z : Circle) :
    realizeSpace R z = embedding (R z) := rfl

/-- The two actual representation constructions are inverse on knots avoiding the fixed pole. -/
@[simp] theorem realizeSpace_chartRepresentative (K : KnotType.Representative)
    (hAvoid : ∀ z, K z ≠ northPole) : realizeSpace (chartRepresentative K hAvoid) = K := by
  apply TauCeti.SmoothEmbedding.ext
  exact embedding_chartRepresentative K hAvoid

/-- Fixed-chart coordinates of the actual ambient-isotopic moved representative. -/
def fixedChartRepresentative (K : KnotType.Representative) : SpaceRepresentative :=
  chartRepresentative (MoveOffPole.movedRepresentative K)
    (MoveOffPole.movedRepresentative_avoids_north K)

@[simp] theorem realizeSpace_fixedChartRepresentative (K : KnotType.Representative) :
    realizeSpace (fixedChartRepresentative K) = MoveOffPole.movedRepresentative K :=
  realizeSpace_chartRepresentative _ _

/-- Fixed Euclidean coordinates retain the original ambient knot type. -/
@[simp] theorem mk_realizeSpace_fixedChartRepresentative (K : KnotType.Representative) :
    KnotType.mk (realizeSpace (fixedChartRepresentative K)) = KnotType.mk K := by
  rw [realizeSpace_fixedChartRepresentative, MoveOffPole.mk_movedRepresentative]

/-- Every representative has fixed-chart Euclidean coordinates after a specified genuine ambient motion. -/
theorem exists_fixedChart_representative (K : KnotType.Representative) :
    ∃ (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3) (L : KnotType.Representative) (R : SpaceRepresentative),
      (∀ z, L z = Φ.final (K z)) ∧ (∀ z, L z ≠ northPole) ∧
      (∀ z, embedding (R z) = L z) ∧ KnotType.AmbientEquiv K L ∧
      KnotType.mk L = KnotType.mk K := by
  refine ⟨MoveOffPole.avoidNorthDiffeotopy K, MoveOffPole.movedRepresentative K,
    fixedChartRepresentative K, MoveOffPole.movedRepresentative_apply K,
    MoveOffPole.movedRepresentative_avoids_north K, ?_,
    MoveOffPole.ambientEquiv_movedRepresentative K, MoveOffPole.mk_movedRepresentative K⟩
  exact embedding_chartRepresentative _ _

end KnotHolonomy.Unknotting.DiagramEquivalence.ChartRepresentatives
