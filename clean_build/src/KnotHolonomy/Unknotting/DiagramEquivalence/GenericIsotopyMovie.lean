import KnotHolonomy.Unknotting.DiagramEquivalence.SphereIsotopyMovie
import KnotHolonomy.Unknotting.DiagramEquivalence.GenericEmbeddedPlanarMovie
import KnotHolonomy.Unknotting.DiagramEquivalence.ProjectionDiagram
import KnotHolonomy.Unknotting.DiagramEquivalence.PlanarMovieFiniteness
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Generic embedded movie data from actual equality of realized sphere knots

The input is only equality of actual realized knot classes. The embedded coordinate movie
and the small generic coefficient are constructed by proved existence theorems. Endpoint
regularity comes from the actual endpoint diagrams and endpoint equality, not a supplied
generic-endpoint assumption. Reidemeister completeness is not asserted here.
-/

noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence.GenericIsotopyMovie

open PlanarMovieJets

/-- Genuine independent branch tangents have a nonzero literal planar determinant. -/
theorem detPlane_ne_zero_of_linearIndependent {u v : Plane}
    (h : LinearIndependent ℝ ![u, v]) : GenericPlanarMovie.detPlane u v ≠ 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := ![u, v]
  have hunit : IsUnit A := Matrix.linearIndependent_rows_iff_isUnit.mp
    (show LinearIndependent ℝ A.row from h)
  have hdet : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hunit).ne_zero
  have hformula : A.det = GenericPlanarMovie.detPlane u v := by
    calc
      A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
      _ = GenericPlanarMovie.detPlane u v := rfl
  exact hformula ▸ hdet

/-- Actual regular projection data imply the literal endpoint conditions used to prove
finiteness of the critical event sets. -/
theorem regularSlice_of_projectionRegular {H : Homotopy} {a : Param} {t : ℝ}
    (h : ProjectionDiagram.Regular (GenericPlanarMovie.planeFamily H a t)) :
    PlanarMovieFiniteness.RegularSlice H a t := by
  constructor
  · exact h.velocity_nonzero
  · intro p q hpq he
    exact detPlane_ne_zero_of_linearIndependent (h.transverse ⟨(p, q), hpq, he⟩)
  · intro nodes hinj he
    rcases h.noTriple (nodes 0) (nodes 1) (nodes 2) (he 1).symm (he 2).symm with
      h01 | h02 | h12
    · have hh := hinj h01
      norm_num at hh
    · have hh := hinj h02
      norm_num at hh
    · have hh := hinj h12
      norm_num at hh
/-- Literal endpoint equality transports the already genuine initial diagram regularity. -/
theorem initial_projection_regular {D : Diagram} {F : Homotopy}
    (hzero : ∀ z, F (0, z) = D.spaceCurve z) :
    ProjectionDiagram.Regular (ProjectionDiagram.curve (fun z ↦ F (0, z))) := by
  have heq : ProjectionDiagram.curve (fun z ↦ F (0, z)) = D.curve := by
    funext z
    change PlanarLift.projection (F (0, z)) = D.curve z
    rw [hzero z, D.projection_spaceCurve]
  rw [heq]
  exact ProjectionDiagram.ofDiagram D

/-- The reparametrized endpoint diagram supplies actual final regularity without requiring
its newly chosen canonical height to equal the pullback of the old canonical height. -/
theorem final_projection_regular {E : Diagram} {ρ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle} {F : Homotopy}
    (hone : ∀ z, F (1, z) = E.spaceCurve (ρ z)) :
    ProjectionDiagram.Regular (ProjectionDiagram.curve (fun z ↦ F (1, z))) := by
  have heq : ProjectionDiagram.curve (fun z ↦ F (1, z)) = (E.reparam ρ).curve := by
    funext z
    change PlanarLift.projection (F (1, z)) = (E.reparam ρ).curve z
    rw [hone z, E.projection_spaceCurve]
    rfl
  rw [heq]
  exact ProjectionDiagram.ofDiagram (E.reparam ρ)

/-- Actual knot equality constructs a genuine endpoint-fixed generic spatial movie, retaining
all embeddings on I, exact spatial endpoints, actual regular endpoint projections, and compatible
endpoint heights. No generic endpoint or embedding-radius witness is assumed. -/
theorem exists_generic_embedded_movie_of_realize_eq (D E : Diagram) (h : D.realize = E.realize) :
    ∃ (ρ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) (H : Homotopy) (a : Param),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H ∧
      ‖a‖ < 1 ∧ PlanarMovieSeparation.GoodSeparated H a ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞
        (GenericEmbeddedPlanarMovie.spatialFamily H a) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞
          (fun z ↦ GenericEmbeddedPlanarMovie.spatialFamily H a (t, z))) ∧
      (∀ z, GenericEmbeddedPlanarMovie.spatialFamily H a (0, z) = D.spaceCurve z) ∧
      (∀ z, GenericEmbeddedPlanarMovie.spatialFamily H a (1, z) = E.spaceCurve (ρ z)) ∧
      ProjectionDiagram.Regular
        (ProjectionDiagram.curve (fun z ↦ GenericEmbeddedPlanarMovie.spatialFamily H a (0, z))) ∧
      ProjectionDiagram.Regular
        (ProjectionDiagram.curve (fun z ↦ GenericEmbeddedPlanarMovie.spatialFamily H a (1, z))) ∧
      CompatibleHeight D (fun z ↦ GenericEmbeddedPlanarMovie.spatialFamily H a (0, z) 2) ∧
      CompatibleHeight (E.reparam ρ) (fun z ↦ GenericEmbeddedPlanarMovie.spatialFamily H a (1, z) 2) := by
  obtain ⟨ρ, H, hH, hemb, hzero, hone, _, _⟩ :=
    SphereIsotopyMovie.exists_coordinateMovie_of_realize_eq D E h
  obtain ⟨a, ha, hgood, hF, hFemb, hFzero, hFone⟩ :=
    GenericEmbeddedPlanarMovie.exists_small_endpoint_fixed_movie hH
      (fun t _ ↦ hemb t) (show (0 : ℝ) < 1 by norm_num)
  have hz : ∀ z, GenericEmbeddedPlanarMovie.spatialFamily H a (0, z) = D.spaceCurve z :=
    fun z ↦ (hFzero z).trans (hzero z)
  have ho : ∀ z, GenericEmbeddedPlanarMovie.spatialFamily H a (1, z) = E.spaceCurve (ρ z) :=
    fun z ↦ (hFone z).trans (hone z)
  obtain ⟨_, _, hc0, hc1⟩ := SphereIsotopyMovie.coordinateMovie_endpoint_data hz ho
  exact ⟨ρ, H, a, hH, ha, hgood, hF, hFemb, hz, ho,
    initial_projection_regular hz, final_projection_regular ho, hc0, hc1⟩

/-- Equality of the realized sphere knots constructs a genuine smooth embedded movie with
exact spatial endpoints, compatible endpoint heights, a finite set of precisely the literal
RI/RII/RIII critical times, and an actual lifted diagram at every remaining time. The finite
movie and its endpoint regularity are conclusions derived from the knot equality. -/
theorem exists_finite_generic_movie_of_realize_eq (D E : Diagram) (h : D.realize = E.realize) :
    ∃ (ρ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) (H : Homotopy) (a : Param)
      (movie : PlanarMovieFiniteness.FinitePlanarMovie H a),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H ∧
      ‖a‖ < 1 ∧ PlanarMovieSeparation.GoodSeparated H a ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞
        (GenericEmbeddedPlanarMovie.spatialFamily H a) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞
          (fun z ↦ GenericEmbeddedPlanarMovie.spatialFamily H a (t, z))) ∧
      (∀ z, GenericEmbeddedPlanarMovie.spatialFamily H a (0, z) = D.spaceCurve z) ∧
      (∀ z, GenericEmbeddedPlanarMovie.spatialFamily H a (1, z) = E.spaceCurve (ρ z)) ∧
      PlanarMovieFiniteness.RegularSlice H a 0 ∧
      PlanarMovieFiniteness.RegularSlice H a 1 ∧
      CompatibleHeight D (fun z ↦ GenericEmbeddedPlanarMovie.spatialFamily H a (0, z) 2) ∧
      CompatibleHeight (E.reparam ρ) (fun z ↦ GenericEmbeddedPlanarMovie.spatialFamily H a (1, z) 2) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, t ∉ movie.times →
        ∃ Q : Diagram, Q.curve = GenericPlanarMovie.planeFamily H a t ∧
          CompatibleHeight Q (fun z ↦ PlanarMovieJets.perturb H a t z 2) ∧
          PlanarLift.lift Q.curve (fun z ↦ PlanarMovieJets.perturb H a t z 2) =
            PlanarMovieJets.perturb H a t) := by
  obtain ⟨ρ, H, a, hH, ha, hgood, hF, hemb, hzero, hone, hr0, hr1, hc0, hc1⟩ :=
    exists_generic_embedded_movie_of_realize_eq D E h
  have h0 : PlanarMovieFiniteness.RegularSlice H a 0 :=
    regularSlice_of_projectionRegular hr0
  have h1 : PlanarMovieFiniteness.RegularSlice H a 1 :=
    regularSlice_of_projectionRegular hr1
  let movie := PlanarMovieFiniteness.finitePlanarMovie hH hgood h0 h1
  refine ⟨ρ, H, a, movie, hH, ha, hgood, hF, hemb, hzero, hone, h0, h1, hc0, hc1, ?_⟩
  intro t ht hnot
  apply PlanarMovieFiniteness.exists_diagram_at_noncritical hH ht
    (fun hcritical ↦ hnot ((movie.times_exact t).mpr hcritical))
  exact (hemb t ht).isEmbedding.injective
end KnotHolonomy.Unknotting.DiagramEquivalence.GenericIsotopyMovie


