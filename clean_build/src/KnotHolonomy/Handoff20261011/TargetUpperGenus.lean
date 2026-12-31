import KnotHolonomy.Family.DoubleTwistSeifertGenusUpper
import ActualMirrorSignedDisk12.Reflection

/-!
# Native surface-genus transport to the literal Tran target

The surface carrier, its orientation and its boundary parametrization stay fixed.
The existing embedded surface is postcomposed with an actual ambient orthogonal
map.  Norm preservation proves every proper-slice field, including the literal
squared-radius neat derivative.  This proves statements about the existing
homological genus definitions; no identification with classical genus is assumed.
-/
noncomputable section
open Set Function
open scoped Manifold ContDiff ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u

namespace KnotHolonomy.Handoff20261011.TargetUpperGenus
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open OrthogonalKnotTransport (sphereDiffeomorph transportRepresentative knotMap knotMap_mk knotMap_inverse)
open SurfaceGenus

/-- The actual ambient orthogonal map, as a smooth Euclidean diffeomorphism. -/
def ambientDiffeomorph (A : E4 ≃ₗᵢ[ℝ] E4) :
    E4 ≃ₘ⟮𝓘(ℝ, E4), 𝓘(ℝ, E4)⟯ E4 where
  toEquiv := A.toEquiv
  contMDiff_toFun := A.toContinuousLinearEquiv.contDiff.contMDiff
  contMDiff_invFun := A.symm.toContinuousLinearEquiv.contDiff.contMDiff

@[simp] theorem ambientDiffeomorph_apply (A : E4 ≃ₗᵢ[ℝ] E4) (p : E4) :
    ambientDiffeomorph A p = A p := rfl

/-- Actual transport of the embedding; the native oriented surface is the same. -/
def transportSeifertSurface (A : E4 ≃ₗᵢ[ℝ] E4)
    {S : CompactOrientedSurface.{u}} {K : Representative}
    (s : SeifertSurface S K) : SeifertSurface S (transportRepresentative A K) where
  embedding := s.embedding.transDiffeomorph (sphereDiffeomorph A)
  boundary_eq z := by
    change sphereDiffeomorph A (s.embedding (S.boundary.map z)) =
      sphereDiffeomorph A (K z)
    exact congrArg (sphereDiffeomorph A) (s.boundary_eq z)

@[simp] theorem transportSeifertSurface_embedding (A : E4 ≃ₗᵢ[ℝ] E4)
    {S : CompactOrientedSurface.{u}} {K : Representative}
    (s : SeifertSurface S K) (p : S.core.carrier) :
    (transportSeifertSurface A s).embedding p = sphereDiffeomorph A (s.embedding p) := rfl

/-- Actual proper smooth surface transport.  The original neatness proof applies
because the squared radius is literally unchanged as a function on the carrier. -/
def transportProperSliceSurface (A : E4 ≃ₗᵢ[ℝ] E4)
    {S : CompactOrientedSurface.{u}} {K : Representative}
    (s : ProperSliceSurface S K) : ProperSliceSurface S (transportRepresentative A K) where
  embedding := s.embedding.transDiffeomorph (ambientDiffeomorph A)
  boundary_eq z := by
    change A (s.embedding (S.boundary.map z)) = A (ambientKnot K z)
    exact congrArg A (s.boundary_eq z)
  interior_mem p hp := by
    change ‖A (s.embedding p)‖ < 1
    simpa only [A.norm_map] using s.interior_mem p hp
  boundary_mem p hp := by
    change ‖A (s.embedding p)‖ = 1
    simpa only [A.norm_map] using s.boundary_mem p hp
  neat p hp := by
    change mfderiv SurfaceLocalGeometry.boundaryModel 𝓘(ℝ, ℝ)
      (fun q => ‖A (s.embedding q)‖ ^ 2) p ≠ 0
    have heq : (fun q : S.core.carrier => ‖A (s.embedding q)‖ ^ 2) =
        (fun q : S.core.carrier => ‖s.embedding q‖ ^ 2) := by
      funext q
      rw [A.norm_map]
    rw [heq]
    exact s.neat p hp

@[simp] theorem transportProperSliceSurface_embedding (A : E4 ≃ₗᵢ[ℝ] E4)
    {S : CompactOrientedSurface.{u}} {K : Representative}
    (s : ProperSliceSurface S K) (p : S.core.carrier) :
    (transportProperSliceSurface A s).embedding p = A (s.embedding p) := rfl

theorem transportProperSliceSurface_squaredRadius (A : E4 ≃ₗᵢ[ℝ] E4)
    {S : CompactOrientedSurface.{u}} {K : Representative}
    (s : ProperSliceSurface S K) :
    (fun p => ‖(transportProperSliceSurface A s).embedding p‖ ^ 2) =
      (fun p => ‖s.embedding p‖ ^ 2) := by
  funext p
  exact congrArg (fun r : ℝ => r ^ 2) (A.norm_map (s.embedding p))

/-- Witness transport retains the same carrier and its actual rational singular H₁. -/
def transportSeifertWitness (A : E4 ≃ₗᵢ[ℝ] E4) {k : Knot}
    (w : SeifertSurfaceWitness.{u} k) : SeifertSurfaceWitness.{u} (knotMap A k) where
  representative := transportRepresentative A w.representative
  knot_eq := (knotMap_mk A w.representative).symm.trans (congrArg (knotMap A) w.knot_eq)
  surface := w.surface
  seifert := transportSeifertSurface A w.seifert

/-- The original native surface, rather than a replacement genus model. -/
@[simp] theorem transportSeifertWitness_surface (A : E4 ≃ₗᵢ[ℝ] E4) {k : Knot}
    (w : SeifertSurfaceWitness.{u} k) : (transportSeifertWitness A w).surface = w.surface := rfl

def transportSliceWitness (A : E4 ≃ₗᵢ[ℝ] E4) {k : Knot}
    (w : SliceSurfaceWitness.{u} k) : SliceSurfaceWitness.{u} (knotMap A k) where
  representative := transportRepresentative A w.representative
  knot_eq := (knotMap_mk A w.representative).symm.trans (congrArg (knotMap A) w.knot_eq)
  surface := w.surface
  proper := transportProperSliceSurface A w.proper

@[simp] theorem transportSliceWitness_surface (A : E4 ≃ₗᵢ[ℝ] E4) {k : Knot}
    (w : SliceSurfaceWitness.{u} k) : (transportSliceWitness A w).surface = w.surface := rfl

theorem seifertCandidate_transport (A : E4 ≃ₗᵢ[ℝ] E4) (k : Knot) (g : ℕ)
    (h : SeifertGenusCandidate.{u} k g) : SeifertGenusCandidate.{u} (knotMap A k) g := by
  obtain ⟨w, hw⟩ := h
  exact ⟨transportSeifertWitness A w, hw⟩

theorem sliceCandidate_transport (A : E4 ≃ₗᵢ[ℝ] E4) (k : Knot) (g : ℕ)
    (h : SliceGenusCandidate.{u} k g) : SliceGenusCandidate.{u} (knotMap A k) g := by
  obtain ⟨w, hw⟩ := h
  exact ⟨transportSliceWitness A w, hw⟩

/-- Every genus candidate is transported in both directions by the actual inverse. -/
theorem seifertCandidate_transport_iff (A : E4 ≃ₗᵢ[ℝ] E4) (k : Knot) (g : ℕ) :
    SeifertGenusCandidate.{u} (knotMap A k) g ↔ SeifertGenusCandidate.{u} k g := by
  constructor
  · intro h
    simpa only [knotMap_inverse] using seifertCandidate_transport A.symm (knotMap A k) g h
  · exact seifertCandidate_transport A k g

theorem sliceCandidate_transport_iff (A : E4 ≃ₗᵢ[ℝ] E4) (k : Knot) (g : ℕ) :
    SliceGenusCandidate.{u} (knotMap A k) g ↔ SliceGenusCandidate.{u} k g := by
  constructor
  · intro h
    simpa only [knotMap_inverse] using sliceCandidate_transport A.symm (knotMap A k) g h
  · exact sliceCandidate_transport A k g

/-- The equality concerns the existing extended homological infimum, also at ∞. -/
theorem homologicalSeifertGenus_transport (A : E4 ≃ₗᵢ[ℝ] E4) (k : Knot) :
    homologicalSeifertGenus.{u} (knotMap A k) = homologicalSeifertGenus.{u} k := by
  simp only [homologicalSeifertGenus, seifertCandidate_transport_iff]

theorem homologicalSliceGenus_transport (A : E4 ≃ₗᵢ[ℝ] E4) (k : Knot) :
    homologicalSliceGenus.{u} (knotMap A k) = homologicalSliceGenus.{u} k := by
  simp only [homologicalSliceGenus, sliceCandidate_transport_iff]

open KnotHolonomy.Family
open KnotHolonomy.Topology.SignedConwayTwoBox
open NormalizedIntegerTangle
open ActualTranEqualBoxAmbient12 ActualMirrorSignedDisk12

/-- The fixed literal mirror transports the same surface candidates in every universe. -/
theorem intended_seifert_genus_one_candidate (m : ℕ) (hm : 2 ≤ m) :
    SeifertGenusCandidate.{u} (signedConwayKnot .tran m m .positive .negative) 1 := by
  rw [← mirror_actualKnot_eq_intended m hm, ← reflection_knot_exact]
  exact seifertCandidate_transport reflection (OrientedDoubleTwistEmbedding.actualKnot m) 1
    (DoubleTwistSeifertGenusUpper.actual_seifert_genus_one_candidate_universe m (by omega))

theorem intended_slice_genus_one_candidate (m : ℕ) (hm : 2 ≤ m) :
    SliceGenusCandidate.{u} (signedConwayKnot .tran m m .positive .negative) 1 := by
  rw [← mirror_actualKnot_eq_intended m hm, ← reflection_knot_exact]
  exact sliceCandidate_transport reflection (OrientedDoubleTwistEmbedding.actualKnot m) 1
    (DoubleTwistSeifertGenusUpper.actual_slice_genus_one_candidate_universe m (by omega))

/-- Equality with the source native homological invariant, proved by real reflection. -/
theorem intended_homologicalSeifertGenus_eq_source (m : ℕ) (hm : 2 ≤ m) :
    homologicalSeifertGenus.{u} (signedConwayKnot .tran m m .positive .negative) =
      homologicalSeifertGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) := by
  rw [← mirror_actualKnot_eq_intended m hm, ← reflection_knot_exact,
    homologicalSeifertGenus_transport]

theorem intended_homologicalSliceGenus_eq_source (m : ℕ) (hm : 2 ≤ m) :
    homologicalSliceGenus.{u} (signedConwayKnot .tran m m .positive .negative) =
      homologicalSliceGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) := by
  rw [← mirror_actualKnot_eq_intended m hm, ← reflection_knot_exact,
    homologicalSliceGenus_transport]

/-- Actual target native upper bounds.  Classical g and g4 comparison is a separate supplier. -/
theorem intended_homologicalSeifertGenus_le_one (m : ℕ) (hm : 2 ≤ m) :
    homologicalSeifertGenus.{u} (signedConwayKnot .tran m m .positive .negative) ≤ 1 :=
  seifertGenus_le_candidate _ 1 (intended_seifert_genus_one_candidate m hm)

theorem intended_homologicalSliceGenus_le_one (m : ℕ) (hm : 2 ≤ m) :
    homologicalSliceGenus.{u} (signedConwayKnot .tran m m .positive .negative) ≤ 1 :=
  sliceGenus_le_candidate _ 1 (intended_slice_genus_one_candidate m hm)

end KnotHolonomy.Handoff20261011.TargetUpperGenus