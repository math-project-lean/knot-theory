import KnotHolonomy.Family.OrientedDoubleTwistEmbedding
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# Genuine global sphere transport between the frozen and signed charts

A concrete isometry of the orthogonal complement of the north pole sends the
actual frozen chart basis to the fixed signed coordinate inclusion. Extend it
by the identity on the pole line to a genuine ambient linear isometry, and
restrict it to a genuine sphere diffeomorphism. This establishes literal map
transport, without an orientation-preserving or isotopy assertion.
-/

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff InnerProductSpace
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Geometry.OrientedSphereTransport
open KnotHolonomy.Unknotting
open KnotHolonomy.Family
open OrientedSphereChart

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The actual frozen complement coordinates followed by the literal signed inclusion. -/
def complementTransport : NorthComplement ≃ₗᵢ[ℝ] NorthComplement :=
  chosenComplementCoordinates.trans fixedComplementEuclideanIsometry

/-- Extend the actual complement isometry by the identity on its orthogonal line. -/
def ambientTransport : E4 ≃ₗᵢ[ℝ] E4 :=
  (NorthComplement.orthogonalDecomposition.trans
    (LinearIsometryEquiv.withLpProdCongr 2 complementTransport
      (LinearIsometryEquiv.refl ℝ NorthComplementᗮ))).trans
    NorthComplement.orthogonalDecomposition.symm

/-- Actual orthogonal decomposition formula for the global linear transport. -/
theorem ambientTransport_apply (v : E4) :
    ambientTransport v =
      (complementTransport (NorthComplement.orthogonalProjectionOnto v) : E4) +
        (NorthComplementᗮ.orthogonalProjectionOnto v : E4) := by
  simp [ambientTransport, Submodule.orthogonalDecomposition_symm_apply]

/-- The global transport acts by its constructed isometry on the actual complement. -/
theorem ambientTransport_on_complement (w : NorthComplement) :
    ambientTransport (w : E4) = (complementTransport w : E4) := by
  rw [ambientTransport_apply]
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero w.property]
  simp

/-- Its action on the orthogonal pole line is literally the identity. -/
theorem ambientTransport_on_orthogonal (w : NorthComplementᗮ) :
    ambientTransport (w : E4) = (w : E4) := by
  rw [ambientTransport_apply]
  rw [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal w.property,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  simp

theorem northPole_mem_orthogonal : (SphereChart.northPole : E4) ∈ NorthComplementᗮ :=
  (ℝ ∙ (SphereChart.northPole : E4)).le_orthogonal_orthogonal
    (Submodule.mem_span_singleton_self (SphereChart.northPole : E4))

@[simp] theorem ambientTransport_northPole :
    ambientTransport (SphereChart.northPole : E4) = (SphereChart.northPole : E4) :=
  ambientTransport_on_orthogonal ⟨_, northPole_mem_orthogonal⟩

/-- Actual complement vector used by the frozen inverse stereographic chart. -/
def frozenComplementVector (x : R3) : NorthComplement :=
  chosenComplementCoordinates.symm (SphereChart.euclideanCoordinates x)

/-- The constructed isometry sends the frozen chart vector to the exact fixed signed vector. -/
@[simp] theorem complementTransport_frozenVector (x : R3) :
    (complementTransport (frozenComplementVector x) : E4) = fixedInclusion x := by
  simp [complementTransport, frozenComplementVector, fixedComplementEuclideanIsometry]

@[simp] theorem ambientTransport_frozenVector (x : R3) :
    ambientTransport (frozenComplementVector x : E4) = fixedInclusion x := by
  rw [ambientTransport_on_complement, complementTransport_frozenVector]

theorem frozenComplementVector_norm (x : R3) :
    ‖(frozenComplementVector x : E4)‖ = ‖fixedInclusion x‖ := by
  have h := complementTransport.norm_map (frozenComplementVector x)
  change ‖(complementTransport (frozenComplementVector x) : E4)‖ =
    ‖(frozenComplementVector x : E4)‖ at h
  rw [complementTransport_frozenVector] at h
  exact h.symm

/-- Literal ambient formula of the frozen chart, with its actual chosen complement vector. -/
theorem frozenAmbientMap_formula (x : R3) :
    SphereChart.ambientMap SphereChart.northPole x =
      (‖(frozenComplementVector x : E4)‖ ^ 2 + 4)⁻¹ • (4 : ℝ) •
          (frozenComplementVector x : E4) +
        (‖(frozenComplementVector x : E4)‖ ^ 2 + 4)⁻¹ •
          (‖(frozenComplementVector x : E4)‖ ^ 2 - 4) • (SphereChart.northPole : E4) := by
  change ((stereographic' 3 SphereChart.northPole).symm (SphereChart.euclideanCoordinates x) : E4) = _
  rw [stereographic'_symm_apply]
  rfl

/-- The global linear transport literally carries the old ambient chart to the new one. -/
theorem ambientTransport_frozenChart (x : R3) :
    ambientTransport (SphereChart.ambientMap SphereChart.northPole x) =
      OrientedSphereChart.ambientMap x := by
  rw [frozenAmbientMap_formula, OrientedSphereChart.ambientMap_stereoInvFunAux]
  simp only [map_add, map_smul, ambientTransport_frozenVector, ambientTransport_northPole,
    frozenComplementVector_norm]
  simp [stereoInvFunAux, smul_add]

/-- Restriction of the actual global isometry is a genuine smooth sphere diffeomorphism. -/
def sphereTransport : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3 where
  toEquiv := ambientTransport.unitSphereEquiv
  contMDiff_toFun := by
    change ContMDiff (𝓡 3) (𝓡 3) ∞ ambientTransport.toLinearIsometry.unitSphereMap
    exact ambientTransport.toLinearIsometry.isSmoothEmbedding_unitSphereMap.contMDiff
  contMDiff_invFun := by
    change ContMDiff (𝓡 3) (𝓡 3) ∞ ambientTransport.symm.toLinearIsometry.unitSphereMap
    exact ambientTransport.symm.toLinearIsometry.isSmoothEmbedding_unitSphereMap.contMDiff

/-- The same actual diffeomorphism also preserves the ambient round-sphere metric. -/
theorem sphereTransport_isometry : Isometry sphereTransport :=
  ambientTransport.isometry_unitSphereEquiv

@[simp] theorem sphereTransport_coe (z : S3) :
    (sphereTransport z : E4) = ambientTransport (z : E4) := rfl

@[simp] theorem sphereTransport_symm_coe (z : S3) :
    (sphereTransport.symm z : E4) = ambientTransport.symm (z : E4) := rfl

@[simp] theorem sphereTransport_northPole :
    sphereTransport SphereChart.northPole = SphereChart.northPole := by
  apply Subtype.ext
  exact ambientTransport_northPole

@[simp] theorem sphereTransport_symm_northPole :
    sphereTransport.symm SphereChart.northPole = SphereChart.northPole := by
  simpa only [sphereTransport_northPole] using sphereTransport.symm_apply_apply SphereChart.northPole

/-- Actual sphere-level identity, valid for every chart coordinate. -/
@[simp] theorem sphereTransport_frozenEmbedding (x : R3) :
    sphereTransport (SphereChart.embedding x) = OrientedSphereChart.embedding x := by
  apply Subtype.ext
  exact ambientTransport_frozenChart x

/-- Its actual inverse carries the new chart back to the frozen chart. -/
@[simp] theorem sphereTransport_symm_orientedEmbedding (x : R3) :
    sphereTransport.symm (OrientedSphereChart.embedding x) = SphereChart.embedding x := by
  rw [← sphereTransport_frozenEmbedding]
  exact sphereTransport.symm_apply_apply (SphereChart.embedding x)

/-- Exact global composition relating the two independently retained chart maps. -/
theorem sphereTransport_comp_frozenEmbedding :
    sphereTransport ∘ SphereChart.embedding = OrientedSphereChart.embedding := by
  funext x
  exact sphereTransport_frozenEmbedding x

theorem sphereTransport_symm_comp_orientedEmbedding :
    sphereTransport.symm ∘ OrientedSphereChart.embedding = SphereChart.embedding := by
  funext x
  exact sphereTransport_symm_orientedEmbedding x

/-- Literal representative transport; this does not claim a quotient knot equality or isotopy. -/
theorem sphereTransport_actualRepresentative (m : ℕ) (z : Circle) :
    sphereTransport (DoubleTwistEmbedding.actualRepresentative m z) =
      OrientedDoubleTwistEmbedding.actualRepresentative m z := by
  rw [DoubleTwistEmbedding.actualRepresentative_apply,
    OrientedDoubleTwistEmbedding.actualRepresentative_apply, sphereTransport_frozenEmbedding]

@[simp] theorem sphereTransport_symm_actualRepresentative (m : ℕ) (z : Circle) :
    sphereTransport.symm (OrientedDoubleTwistEmbedding.actualRepresentative m z) =
      DoubleTwistEmbedding.actualRepresentative m z := by
  rw [← sphereTransport_actualRepresentative]
  exact sphereTransport.symm_apply_apply (DoubleTwistEmbedding.actualRepresentative m z)

theorem sphereTransport_comp_actualRepresentative (m : ℕ) :
    sphereTransport ∘ DoubleTwistEmbedding.actualRepresentative m =
      OrientedDoubleTwistEmbedding.actualRepresentative m := by
  funext z
  exact sphereTransport_actualRepresentative m z

end KnotHolonomy.Geometry.OrientedSphereTransport

