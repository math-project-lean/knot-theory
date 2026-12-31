import KnotHolonomy.Dots.SharedGeometry

/-!
# The actual standard collared unknot disk

The map is the linear isometric inclusion `(x,y) ↦ (x,y,0,0)`.
Its boundary is exactly Tau Ceti's existing parametrized unknot.  All fields
of the shared actual immersed-disk structure are proved from this map;
its actual double-image sets are empty.
-/

noncomputable section
open Set Function
open scoped Manifold ContDiff EuclideanSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace KnotHolonomy.Family.StandardUnknotDisk
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- The actual first-coordinate-plane linear isometric inclusion. -/
def standardDiskInclusion : E2 →ₗᵢ[ℝ] E4 :=
  TauCeti.complexToEuclideanFour.comp
    Complex.orthonormalBasisOneI.repr.symm.toLinearIsometry

/-- Its literal ordered ambient-coordinate formula. -/
theorem standardDiskInclusion_apply (p : E2) :
    standardDiskInclusion p =
      p 0 • EuclideanSpace.single 0 1 + p 1 • EuclideanSpace.single 1 1 := by
  change TauCeti.complexToEuclideanFour
    (Complex.orthonormalBasisOneI.repr.symm p) = _
  rw [TauCeti.complexToEuclideanFour_apply,
    Complex.orthonormalBasisOneI_repr_symm_apply]
  simp

/-- The globally defined Euclidean extension of the standard disk. -/
def standardDiskMap : E2 → E4 := standardDiskInclusion

@[simp] theorem standardDiskMap_norm (p : E2) : ‖standardDiskMap p‖ = ‖p‖ :=
  standardDiskInclusion.norm_map p

/-- The actual extension is injective on all of real two-space. -/
theorem standardDiskMap_injective : Injective standardDiskMap :=
  standardDiskInclusion.injective

/-- A continuous linear map is globally smooth, with this actual linear differential. -/
theorem standardDiskMap_smooth : ContDiff ℝ ∞ standardDiskMap :=
  standardDiskInclusion.toContinuousLinearMap.contDiff

@[simp] theorem standardDiskMap_fderiv (p : E2) :
    fderiv ℝ standardDiskMap p = standardDiskInclusion.toContinuousLinearMap :=
  standardDiskInclusion.toContinuousLinearMap.hasFDerivAt.fderiv

/-- The differential is injective at every source point, including the closed disk. -/
theorem standardDiskMap_regular (p : E2) : Injective (fderiv ℝ standardDiskMap p) := by
  rw [standardDiskMap_fderiv]
  exact standardDiskInclusion.injective

/-- The circle boundary is literally the existing unknot parametrization. -/
theorem standardDiskMap_circlePoint (z : Circle) :
    standardDiskMap (circlePoint z) = ambientKnot unknotRepresentative z := by
  change TauCeti.complexToEuclideanFour
    (Complex.orthonormalBasisOneI.repr.symm
      (Complex.orthonormalBasisOneI.repr (z : ℂ))) = (TauCeti.unknot z : E4)
  rw [Complex.orthonormalBasisOneI.repr.symm_apply_apply]
  exact (TauCeti.SmoothCircleEmbedding.coe_greatCircle_apply
    (n := 3) TauCeti.complexToEuclideanFour z).symm

/-- Linearity proves the literal radial collar formula at every real radius. -/
theorem standardDiskMap_radial (r : ℝ) (z : Circle) :
    standardDiskMap (r • circlePoint z) = r • ambientKnot unknotRepresentative z := by
  change standardDiskInclusion (r • circlePoint z) = _
  rw [map_smul, ← standardDiskMap_circlePoint z]
  rfl

/-- Interior points map strictly inside the actual unit four-ball. -/
theorem standardDiskMap_interior_mem (p : E2) (hp : p ∈ interiorD2) :
    ‖standardDiskMap p‖ < 1 := by
  rw [standardDiskMap_norm]
  simpa only [interiorD2, Metric.mem_ball, dist_zero_right] using hp

/-- The actual double-image set is empty by global injectivity. -/
theorem standardDiskMap_doubleImages_eq_empty : doubleImages standardDiskMap = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨p, hp, q, hq, hpq, hpx, hqx⟩
  exact hpq (standardDiskMap_injective (hpx.trans hqx.symm))

/-- The actual positive-double-image set is also empty. -/
theorem standardDiskMap_positiveDoubleImages_eq_empty :
    positiveDoubleImages standardDiskMap = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have := positiveDoubleImages_subset standardDiskMap hx
  rw [standardDiskMap_doubleImages_eq_empty] at this
  exact this

/-- The actual tangent matrix has equal first-sheet and second-sheet columns. -/
theorem standardDiskMap_doublePointMatrix_columns (p q : E2) (i : Fin 4) :
    doublePointMatrix standardDiskMap p q i 0 =
      doublePointMatrix standardDiskMap p q i 2 := by
  simp [doublePointMatrix]

/-- Any two source points yield determinant zero for this single fixed tangent plane.
There are no distinct equal-image points, so the transversality obligation is vacuous. -/
theorem standardDiskMap_doublePointDeterminant (p q : E2) :
    doublePointDeterminant standardDiskMap p q = 0 := by
  apply Matrix.det_zero_of_column_eq (i := (0 : Fin 4)) (j := 2) (by decide)
  exact standardDiskMap_doublePointMatrix_columns p q

/-- An explicit actual collared immersed disk spanning the existing unknot.
The concrete collar width is `1/2`; no nonempty disk class is assumed. -/
def standardUnknotDisk : ImmersedDisk unknotRepresentative where
  map := standardDiskMap
  smooth := standardDiskMap_smooth
  regular := fun p _ => standardDiskMap_regular p
  interior_mem := standardDiskMap_interior_mem
  collarWidth := 1 / 2
  collarWidth_pos := by norm_num
  collarWidth_lt_one := by norm_num
  collar_eq := fun r _ z => standardDiskMap_radial r z
  noTriple := fun p _ q _ r _ hpq _ => Or.inl (standardDiskMap_injective hpq)
  transverse := fun p _ q _ hpq heq => (hpq (standardDiskMap_injective heq)).elim
  finiteDoubleImages := by
    rw [standardDiskMap_doubleImages_eq_empty]
    exact Set.finite_empty

@[simp] theorem standardUnknotDisk_map : standardUnknotDisk.map = standardDiskMap := rfl

/-- The explicit actual standard disk has zero total double image points. -/
@[simp] theorem standardUnknotDisk_totalDoublePointCount :
    totalDoublePointCount standardUnknotDisk = 0 := by
  simp [totalDoublePointCount, standardUnknotDisk_map,
    standardDiskMap_doubleImages_eq_empty]

/-- The explicit actual standard disk has zero positive double image points. -/
@[simp] theorem standardUnknotDisk_positiveDoublePointCount :
    positiveDoublePointCount standardUnknotDisk = 0 := by
  simp [positiveDoublePointCount, standardUnknotDisk_map,
    standardDiskMap_positiveDoubleImages_eq_empty]

end KnotHolonomy.Family.StandardUnknotDisk