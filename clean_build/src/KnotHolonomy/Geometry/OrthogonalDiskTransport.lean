import KnotHolonomy.Geometry.OrthogonalKnotTransport
import KnotHolonomy.Geometry.ClaspNumber
import Mathlib.LinearAlgebra.Determinant

/-!
# Actual collared immersed-disk transport through ambient orthogonal maps

Every disk field is proved from the actual map A ∘ D.map. Double images are
literal set images and total counts are preserved. The actual oriented sheet
determinant scales by the actual ambient determinant; positive counts are
preserved only when that determinant is explicitly positive. Nothing assigns
an orientation sign to the earlier arbitrary-basis chart transport.
-/

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Geometry.OrthogonalDiskTransport
open KnotHolonomy.Unknotting KnotType
open KnotHolonomy.Dots.SharedGeometry
open OrthogonalKnotTransport (transportRepresentative knotMap knotMap_mk knotMap_inverse
  orientedRepresentative_eq_transport oriented_actualKnot_eq_map)
open KnotHolonomy.Family

/-- The actual ordered standard Euclidean basis of ambient four-space. -/
def ambientBasis := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

/-- The actual determinant of the ambient linear map. Its sign is not assumed. -/
def ambientDeterminant (A : E4 ≃ₗᵢ[ℝ] E4) : ℝ := LinearMap.det A.toLinearMap

/-- Its literal coordinate matrix in the fixed ordered standard ambient basis. -/
def ambientCoordinateMatrix (A : E4 ≃ₗᵢ[ℝ] E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => A (EuclideanSpace.single j 1) i

theorem ambientDeterminant_coordinateMatrix (A : E4 ≃ₗᵢ[ℝ] E4) :
    ambientDeterminant A = (ambientCoordinateMatrix A).det := by
  rw [ambientDeterminant, ← LinearMap.det_toMatrix ambientBasis A.toLinearMap]
  congr 1

theorem ambientDeterminant_ne_zero (A : E4 ≃ₗᵢ[ℝ] E4) : ambientDeterminant A ≠ 0 :=
  A.toLinearEquiv.isUnit_det'.ne_zero

/-- The actual four sheet directions, in the frozen first-sheet/second-sheet order. -/
def sheetFrame (f : E2 → E4) (p q : E2) : Fin 4 → E4 :=
  ![fderiv ℝ f p (basis2 0), fderiv ℝ f p (basis2 1),
    fderiv ℝ f q (basis2 0), fderiv ℝ f q (basis2 1)]

/-- The shared coordinate determinant is exactly this standard-basis determinant. -/
theorem doublePointDeterminant_basis (f : E2 → E4) (p q : E2) :
    doublePointDeterminant f p q = ambientBasis.det (sheetFrame f p q) := by
  rw [Module.Basis.det_apply]
  unfold doublePointDeterminant
  congr 1

/-- Actual ordinary derivatives compose with the actual continuous linear isometry. -/
theorem fderiv_transport (A : E4 ≃ₗᵢ[ℝ] E4) (f : E2 → E4) (hf : ContDiff ℝ ∞ f) (p : E2) :
    fderiv ℝ (A ∘ f) p = A.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ f p) := by
  change fderiv ℝ (A.toContinuousLinearEquiv ∘ f) p = _
  rw [fderiv_comp p A.toContinuousLinearEquiv.differentiableAt (hf.differentiable (by simp) p),
    A.toContinuousLinearEquiv.fderiv]

theorem sheetFrame_transport (A : E4 ≃ₗᵢ[ℝ] E4) (f : E2 → E4) (hf : ContDiff ℝ ∞ f) (p q : E2) :
    sheetFrame (A ∘ f) p q = A ∘ sheetFrame f p q := by
  funext i
  fin_cases i <;> simp [sheetFrame, fderiv_transport A f hf, ContinuousLinearMap.comp_apply]

/-- Exact oriented determinant scaling by the actual ambient determinant. -/
theorem doublePointDeterminant_transport (A : E4 ≃ₗᵢ[ℝ] E4) (f : E2 → E4)
    (hf : ContDiff ℝ ∞ f) (p q : E2) :
    doublePointDeterminant (A ∘ f) p q = ambientDeterminant A * doublePointDeterminant f p q := by
  rw [doublePointDeterminant_basis, sheetFrame_transport A f hf]
  change ambientBasis.det (A.toLinearMap ∘ sheetFrame f p q) = _
  rw [Module.Basis.det_comp, ← doublePointDeterminant_basis]
  rfl

/-- Actual double-image sets transform by the actual injective ambient map. -/
theorem doubleImages_transport (A : E4 ≃ₗᵢ[ℝ] E4) (f : E2 → E4) :
    doubleImages (A ∘ f) = A '' doubleImages f := by
  ext x
  constructor
  · rintro ⟨p, hp, q, hq, hpq, hpx, hqx⟩
    refine ⟨f p, ⟨p, hp, q, hq, hpq, rfl, ?_⟩, hpx⟩
    exact A.injective (hqx.trans hpx.symm)
  · rintro ⟨y, ⟨p, hp, q, hq, hpq, hpx, hqx⟩, rfl⟩
    exact ⟨p, hp, q, hq, hpq, congrArg A hpx, congrArg A hqx⟩

/-- Every shared disk field follows from actual orthogonal postcomposition. -/
def transportDisk (A : E4 ≃ₗᵢ[ℝ] E4) {K : Representative} (D : ImmersedDisk K) :
    ImmersedDisk (transportRepresentative A K) where
  map := A ∘ D.map
  smooth := A.toContinuousLinearEquiv.contDiff.comp D.smooth
  regular p hp := by
    rw [fderiv_transport A D.map D.smooth p]
    exact A.injective.comp (D.regular p hp)
  interior_mem p hp := by simpa only [comp_apply, A.norm_map] using D.interior_mem p hp
  collarWidth := D.collarWidth
  collarWidth_pos := D.collarWidth_pos
  collarWidth_lt_one := D.collarWidth_lt_one
  collar_eq r hr z := by
    change A (D.map (r • circlePoint z)) = r • ambientKnot (transportRepresentative A K) z
    rw [D.collar_eq r hr z]
    simp [ambientKnot, map_smul]
  noTriple p hp q hq r hr hpq hpr := D.noTriple p hp q hq r hr (A.injective hpq) (A.injective hpr)
  transverse p hp q hq hpq he := by
    rw [doublePointDeterminant_transport A D.map D.smooth p q]
    exact mul_ne_zero (ambientDeterminant_ne_zero A) (D.transverse p hp q hq hpq (A.injective he))
  finiteDoubleImages := by
    rw [doubleImages_transport]
    exact D.finiteDoubleImages.image A

@[simp] theorem transportDisk_map (A : E4 ≃ₗᵢ[ℝ] E4) {K : Representative} (D : ImmersedDisk K) :
    (transportDisk A D).map = A ∘ D.map := rfl

/-- The number of actual double image points is preserved for every orientation sign. -/
@[simp] theorem totalDoublePointCount_transportDisk (A : E4 ≃ₗᵢ[ℝ] E4) {K : Representative}
    (D : ImmersedDisk K) : totalDoublePointCount (transportDisk A D) = totalDoublePointCount D := by
  change (doubleImages (A ∘ D.map)).ncard = (doubleImages D.map).ncard
  rw [doubleImages_transport, Set.ncard_image_of_injective _ A.injective]

/-- Positive image preservation has an explicit actual ambient determinant premise. -/
theorem positiveDoubleImages_transport_of_pos (A : E4 ≃ₗᵢ[ℝ] E4)
    (hA : 0 < ambientDeterminant A) (f : E2 → E4) (hf : ContDiff ℝ ∞ f) :
    positiveDoubleImages (A ∘ f) = A '' positiveDoubleImages f := by
  ext x
  constructor
  · rintro ⟨p, hp, q, hq, hpq, hpx, hqx, hpos⟩
    rw [doublePointDeterminant_transport A f hf p q] at hpos
    refine ⟨f p, ⟨p, hp, q, hq, hpq, rfl, A.injective (hqx.trans hpx.symm), ?_⟩, hpx⟩
    exact (mul_pos_iff_of_pos_left hA).mp hpos
  · rintro ⟨y, ⟨p, hp, q, hq, hpq, hpx, hqx, hpos⟩, rfl⟩
    refine ⟨p, hp, q, hq, hpq, congrArg A hpx, congrArg A hqx, ?_⟩
    rw [doublePointDeterminant_transport A f hf p q]
    exact mul_pos hA hpos

/-- Positive counts are preserved under an actually positive determinant, rather than by default. -/
theorem positiveDoublePointCount_transportDisk_of_pos (A : E4 ≃ₗᵢ[ℝ] E4)
    (hA : 0 < ambientDeterminant A) {K : Representative} (D : ImmersedDisk K) :
    positiveDoublePointCount (transportDisk A D) = positiveDoublePointCount D := by
  change (positiveDoubleImages (A ∘ D.map)).ncard = (positiveDoubleImages D.map).ncard
  rw [positiveDoubleImages_transport_of_pos A hA D.map D.smooth,
    Set.ncard_image_of_injective _ A.injective]

/-- Without a sign premise, the new positive count is still bounded by the old total count. -/
theorem positiveDoublePointCount_transportDisk_le_total (A : E4 ≃ₗᵢ[ℝ] E4)
    {K : Representative} (D : ImmersedDisk K) :
    positiveDoublePointCount (transportDisk A D) ≤ totalDoublePointCount D := by
  rw [← totalDoublePointCount_transportDisk A D]
  exact positiveDoublePointCount_le_total (transportDisk A D)

/-- Actual disk witnesses imply the unsigned collared cost cannot increase. -/
theorem collaredClaspCost_transport_le (A : E4 ≃ₗᵢ[ℝ] E4) (k : Knot) :
    ClaspNumber.collaredClaspCost (knotMap A k) ≤ ClaspNumber.collaredClaspCost k := by
  apply (ClaspNumber.le_totalCost_iff k _).mpr
  intro K hK D
  have hnew : mk (transportRepresentative A K) = knotMap A k := by
    simpa only [knotMap_mk] using congrArg (knotMap A) hK
  have hc := ClaspNumber.totalCost_le_of_disk (transportRepresentative A K) hnew (transportDisk A D)
  simpa only [totalDoublePointCount_transportDisk] using hc

/-- The actual inverse map gives equality of unsigned collared clasp costs. -/
theorem collaredClaspCost_transport (A : E4 ≃ₗᵢ[ℝ] E4) (k : Knot) :
    ClaspNumber.collaredClaspCost (knotMap A k) = ClaspNumber.collaredClaspCost k := by
  apply le_antisymm (collaredClaspCost_transport_le A k)
  simpa only [knotMap_inverse] using collaredClaspCost_transport_le A.symm (knotMap A k)

/-- Dependent boundary-representative equality transports an actual disk without changing its map. -/
def castDisk {K L : Representative} (h : K = L) (D : ImmersedDisk K) : ImmersedDisk L := h ▸ D

@[simp] theorem castDisk_map {K L : Representative} (h : K = L) (D : ImmersedDisk K) :
    (castDisk h D).map = D.map := by cases h; rfl

@[simp] theorem totalDoublePointCount_castDisk {K L : Representative} (h : K = L) (D : ImmersedDisk K) :
    totalDoublePointCount (castDisk h D) = totalDoublePointCount D := by cases h; rfl

/-- The actual old-family disk transports to the explicitly oriented family boundary. -/
def orientedDisk {m : ℕ} (D : ImmersedDisk (DoubleTwistEmbedding.actualRepresentative m)) :
    ImmersedDisk (OrientedDoubleTwistEmbedding.actualRepresentative m) :=
  castDisk (orientedRepresentative_eq_transport m) (transportDisk OrientedSphereTransport.ambientTransport D)

@[simp] theorem orientedDisk_map {m : ℕ} (D : ImmersedDisk (DoubleTwistEmbedding.actualRepresentative m)) :
    (orientedDisk D).map = OrientedSphereTransport.ambientTransport ∘ D.map := by
  simp only [orientedDisk, castDisk_map, transportDisk_map]

@[simp] theorem orientedDisk_totalDoublePointCount {m : ℕ}
    (D : ImmersedDisk (DoubleTwistEmbedding.actualRepresentative m)) :
    totalDoublePointCount (orientedDisk D) = totalDoublePointCount D := by
  rw [orientedDisk, totalDoublePointCount_castDisk, totalDoublePointCount_transportDisk]

/-- The new positive count needs no unproved sign for the old-to-new chart transport. -/
theorem orientedDisk_positive_le_old_total {m : ℕ}
    (D : ImmersedDisk (DoubleTwistEmbedding.actualRepresentative m)) :
    positiveDoublePointCount (orientedDisk D) ≤ totalDoublePointCount D :=
  (positiveDoublePointCount_le_total (orientedDisk D)).trans_eq (orientedDisk_totalDoublePointCount D)

/-- Any actually proved old total-count bound supplies a new positive-count bound. -/
theorem orientedDisk_positive_le_of_total_bound {m n : ℕ}
    (D : ImmersedDisk (DoubleTwistEmbedding.actualRepresentative m))
    (hD : totalDoublePointCount D ≤ n) : positiveDoublePointCount (orientedDisk D) ≤ n :=
  (orientedDisk_positive_le_old_total D).trans hD

/-- Actual unsigned collared cost is equal for the retained old and oriented families. -/
theorem oriented_actualKnot_collaredClaspCost (m : ℕ) :
    ClaspNumber.collaredClaspCost (OrientedDoubleTwistEmbedding.actualKnot m) =
      ClaspNumber.collaredClaspCost (DoubleTwistEmbedding.actualKnot m) := by
  rw [oriented_actualKnot_eq_map, collaredClaspCost_transport]

end KnotHolonomy.Geometry.OrthogonalDiskTransport


