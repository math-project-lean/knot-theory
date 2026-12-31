import KnotHolonomy.Unknotting.DiagramEquivalence.ImageReparametrization
import KnotHolonomy.Unknotting.DiagramEquivalence.PunctureMovie
import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization
import KnotHolonomy.Unknotting.DiagramEquivalence.HeightIndependence

/-!
# An actual embedded coordinate movie from equality of realized sphere knots

Quotient equality supplies genuine ambient image equivalence, and the actual image
reparametrization theorem supplies a pointwise source diffeomorphism. Stationary real time
extends that sphere motion; relative puncturing then constructs an actual all-time smooth
embedded movie in the fixed Euclidean chart with exact endpoints.

The final height is the original canonical height pulled back by the source diffeomorphism.
It is proved compatible with the reparametrized diagram; no commutation claim is made for
the separately reconstructed canonical height of that diagram. No Reidemeister-completeness
or FreeEquiv conclusion is used or asserted.
-/

noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence.SphereIsotopyMovie

open SphereChart

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- Every point of the actual inverse stereographic embedding avoids its omitted north pole. -/
theorem embedding_avoids_north (x : R3) : embedding x ≠ northPole := by
  have hm := (stereographic' 3 northPole).map_target
    (show euclideanCoordinates x ∈ (stereographic' 3 northPole).target by simp)
  change (stereographic' 3 northPole).symm (euclideanCoordinates x) ≠ northPole
  simpa only [stereographic'_source, mem_compl_iff, mem_singleton_iff] using hm

/-- The endpoint realization really avoids north; avoidance is not new input data. -/
theorem realization_avoids_north (D : Diagram) (z : Circle) : D.realization z ≠ northPole :=
  embedding_avoids_north (D.spaceCurve z)

/-- A genuine unit-interval sphere diffeotopy, applied in smooth stationary real time. -/
def stationarySphereMovie (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3)
    (K : KnotType.Representative) (p : ℝ × Circle) : S3 :=
  Φ (PunctureMovie.stationaryTime p.1, K p.2)

theorem stationarySphereMovie_contMDiff (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3)
    (K : KnotType.Representative) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 3) ∞ (stationarySphereMovie Φ K) :=
  Φ.contMDiff.comp
    ((PunctureMovie.stationaryTime_contMDiff.comp contMDiff_fst).prodMk
      (K.contMDiff.comp contMDiff_snd))

@[simp]
theorem stationarySphereMovie_zero (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3)
    (K : KnotType.Representative) (z : Circle) : stationarySphereMovie Φ K (0, z) = K z := by
  simp [stationarySphereMovie]

@[simp]
theorem stationarySphereMovie_one (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3)
    (K : KnotType.Representative) (z : Circle) :
    stationarySphereMovie Φ K (1, z) = Φ.final (K z) := by
  simp [stationarySphereMovie, TauCeti.Diffeotopy.final_apply]

/-- Every real-time slice is an actual smooth embedding, by the actual time-slice diffeomorphism. -/
theorem stationarySphereMovie_isSmoothEmbedding (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3)
    (K : KnotType.Representative) (t : ℝ) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (fun z ↦ stationarySphereMovie Φ K (t, z)) :=
  (K.transDiffeomorph (Φ.timeSlice (PunctureMovie.stationaryTime t))).isSmoothEmbedding

/-- Quotient equality alone constructs an all-real smooth embedded coordinate movie.
The final parametrization is explicit, and both coordinate endpoints are exact. -/
theorem exists_coordinateMovie_of_realize_eq (D E : Diagram) (h : D.realize = E.realize) :
    ∃ (ρ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) (F : ℝ × Circle → R3),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, R3) ∞ F ∧
      (∀ t : ℝ, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, R3) ∞ (fun z ↦ F (t, z))) ∧
      (∀ z, F (0, z) = D.spaceCurve z) ∧
      (∀ z, F (1, z) = E.spaceCurve (ρ z)) ∧
      (∀ t, t ≤ 0 → ∀ z, F (t, z) = F (0, z)) ∧
      (∀ t, 1 ≤ t → ∀ z, F (t, z) = F (1, z)) := by
  have hEquiv : KnotType.AmbientEquiv D.realization E.realization :=
    (KnotType.mk_eq_mk_iff D.realization E.realization).mp h
  obtain ⟨Φ, ρ, hpoint⟩ := ImageReparametrization.exists_pointwise_of_ambientEquiv hEquiv
  let H := stationarySphereMovie Φ D.realization
  have hH := stationarySphereMovie_contMDiff Φ D.realization
  have hH0 : ∀ z, H (0, z) = D.realization z := stationarySphereMovie_zero Φ D.realization
  have hH1 : ∀ z, H (1, z) = E.realization (ρ z) := by
    intro z
    exact (stationarySphereMovie_one Φ D.realization z).trans (hpoint z)
  have hAvoid0 : ∀ z, H (0, z) ≠ northPole := by
    intro z
    rw [hH0 z]
    exact realization_avoids_north D z
  have hAvoid1 : ∀ z, H (1, z) ≠ northPole := by
    intro z
    rw [hH1 z]
    exact realization_avoids_north E (ρ z)
  obtain ⟨Ψ, F, hΨ, hF, hLift, hStart, hEnd, hEmbed⟩ :=
    PunctureMovie.exists_relative_coordinateMovie H hH hAvoid0 hAvoid1
  have hAll : ∀ t : ℝ, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, R3) ∞ (fun z ↦ F (t, z)) :=
    hEmbed (fun t _ ↦ stationarySphereMovie_isSmoothEmbedding Φ D.realization t)
  have hZero : ∀ z, F (0, z) = D.spaceCurve z := by
    intro z
    apply embedding.isEmbedding.injective
    exact (hStart z).trans (hH0 z)
  have hOne : ∀ z, F (1, z) = E.spaceCurve (ρ z) := by
    intro z
    apply embedding.isEmbedding.injective
    exact (hEnd z).trans (hH1 z)
  refine ⟨ρ, F, hF, hAll, hZero, hOne, ?_, ?_⟩
  · intro t ht z
    apply embedding.isEmbedding.injective
    rw [hLift t z, hLift 0 z]
    have hσ : Real.smoothTransition t = 0 := Real.smoothTransition.zero_of_nonpos ht
    have hτ : PunctureMovie.stationaryTime t = 0 := Subtype.ext hσ
    rw [hτ, hσ, PunctureMovie.stationaryTime_zero, Real.smoothTransition.zero]
  · intro t ht z
    apply embedding.isEmbedding.injective
    rw [hLift t z, hLift 1 z]
    have hσ : Real.smoothTransition t = 1 := Real.smoothTransition.one_of_one_le ht
    have hτ : PunctureMovie.stationaryTime t = 1 := Subtype.ext hσ
    rw [hτ, hσ, PunctureMovie.stationaryTime_one, Real.smoothTransition.one]

/-- Pullback of the original canonical height is an actual compatible height for reparametrization. -/
theorem compatible_reparam_height (E : Diagram) (ρ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) :
    CompatibleHeight (E.reparam ρ) (E.diagramHeight ∘ ρ) := by
  refine ⟨E.diagramHeight_contMDiff.comp ρ.contMDiff, ?_⟩
  intro c
  exact E.diagramHeight_gt_iff_over (DiagramReparametrization.reparamDouble E ρ c)

/-- The explicit compatible lift is the original space curve composed with ρ.
It need not be the separately chosen canonical lift of E.reparam ρ. -/
@[simp]
theorem lift_reparam_height (E : Diagram) (ρ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) (z : Circle) :
    PlanarLift.lift (E.reparam ρ).curve (E.diagramHeight ∘ ρ) z = E.spaceCurve (ρ z) := rfl

/-- Exact coordinate endpoints give the required plane diagrams and actual compatible heights. -/
theorem coordinateMovie_endpoint_data {D E : Diagram}
    {ρ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle} {F : ℝ × Circle → R3}
    (hZero : ∀ z, F (0, z) = D.spaceCurve z)
    (hOne : ∀ z, F (1, z) = E.spaceCurve (ρ z)) :
    (∀ z, PlanarLift.projection (F (0, z)) = D.curve z) ∧
    (∀ z, PlanarLift.projection (F (1, z)) = (E.reparam ρ).curve z) ∧
    CompatibleHeight D (fun z ↦ F (0, z) 2) ∧
    CompatibleHeight (E.reparam ρ) (fun z ↦ F (1, z) 2) := by
  have hh0 : (fun z ↦ F (0, z) 2) = D.diagramHeight := by
    funext z
    rw [hZero z]
    rfl
  have hh1 : (fun z ↦ F (1, z) 2) = E.diagramHeight ∘ ρ := by
    funext z
    rw [hOne z]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    rw [hZero z, D.projection_spaceCurve]
  · intro z
    rw [hOne z, E.projection_spaceCurve]
    rfl
  · rw [hh0]
    exact CompatibleHeight.canonical D
  · rw [hh1]
    exact compatible_reparam_height E ρ

/-- A quotient equality unconditionally supplies a globally embedded movie with the endpoint
plane diagrams and real height compatibility needed by subsequent generic-movie perturbation. -/
theorem exists_coordinateMovie_with_compatible_endpoints (D E : Diagram) (h : D.realize = E.realize) :
    ∃ (ρ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) (F : ℝ × Circle → R3),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, R3) ∞ F ∧
      (∀ t : ℝ, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, R3) ∞ (fun z ↦ F (t, z))) ∧
      (∀ z, F (0, z) = D.spaceCurve z) ∧
      (∀ z, F (1, z) = PlanarLift.lift (E.reparam ρ).curve (E.diagramHeight ∘ ρ) z) ∧
      (∀ z, PlanarLift.projection (F (0, z)) = D.curve z) ∧
      (∀ z, PlanarLift.projection (F (1, z)) = (E.reparam ρ).curve z) ∧
      CompatibleHeight D (fun z ↦ F (0, z) 2) ∧
      CompatibleHeight (E.reparam ρ) (fun z ↦ F (1, z) 2) := by
  obtain ⟨ρ, F, hF, hemb, hZero, hOne, hleft, hright⟩ := exists_coordinateMovie_of_realize_eq D E h
  obtain ⟨hplane0, hplane1, hheight0, hheight1⟩ := coordinateMovie_endpoint_data hZero hOne
  refine ⟨ρ, F, hF, hemb, hZero, ?_, hplane0, hplane1, hheight0, hheight1⟩
  intro z
  rw [lift_reparam_height]
  exact hOne z

end KnotHolonomy.Unknotting.DiagramEquivalence.SphereIsotopyMovie
