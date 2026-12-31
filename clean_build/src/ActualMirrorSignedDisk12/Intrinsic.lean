import ActualMirrorSignedDisk12.Neighborhood
import KnotHolonomy.Geometry.IntrinsicNeatClaspNumber

/-! Native intrinsic reflection uses the actual constructed neighborhood bridge.
It agrees pointwise with literal reflection and normalizes every tangent derivative. -/
noncomputable section
open Set Function
open scoped Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace ActualMirrorSignedDisk12
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open StandardDiskManifold StandardDiskAmbientSmooth IntrinsicImmersedDisk
open NeighborhoodImmersedDisk NeighborhoodNeatClaspNumber IntrinsicNeatClaspNumber
open ActualTranEqualBoxAmbient12
attribute [local instance] diskChartedSpace disk_isManifold diskCompactSpace diskPathConnectedSpace

/-- Actual native reflection constructed through the already proved global extension. -/
def reflectedIntrinsicProper {K : Representative} (D : IntrinsicProperImmersedDisk K) :
    IntrinsicProperImmersedDisk (mirrorRepresentative K) :=
  IntrinsicProperImmersedDisk.ofNeighborhood (reflectedNeighborhoodProper D.toNeighborhood)

@[simp] theorem reflectedIntrinsicProper_values {K : Representative} (D : IntrinsicProperImmersedDisk K)
    (p : Disk) : (reflectedIntrinsicProper D).map p=reflection (D.map p) := by
  change reflection (D.toNeighborhood.map (p : E2))=reflection (D.map p)
  rw [D.toNeighborhood_values]

theorem reflectedIntrinsicProper_map {K : Representative} (D : IntrinsicProperImmersedDisk K) :
    (reflectedIntrinsicProper D).map=reflection ∘ D.map :=
  funext (reflectedIntrinsicProper_values D)

/-- Exact native tangent derivative, including genuine boundary tangents. -/
theorem reflectedIntrinsicProper_derivative {K : Representative} (D : IntrinsicProperImmersedDisk K)
    (p : Disk) : canonicalDerivative (reflectedIntrinsicProper D).map p=
      reflection.toContinuousLinearEquiv.toContinuousLinearMap.comp (canonicalDerivative D.map p) := by
  rw [reflectedIntrinsicProper,IntrinsicProperImmersedDisk.ofNeighborhood_derivative,
    reflectedNeighborhoodProper_derivative _ _ p.property,D.toNeighborhood_derivative]

/-- Native neat reflection retains the actual normal inequality by orthogonality. -/
def reflectedIntrinsicNeat {K : Representative} (D : IntrinsicNeatImmersedDisk K) :
    IntrinsicNeatImmersedDisk (mirrorRepresentative K) :=
  IntrinsicNeatImmersedDisk.ofNeighborhood (reflectedNeighborhoodNeat D.toNeighborhood)

@[simp] theorem reflectedIntrinsicNeat_values {K : Representative} (D : IntrinsicNeatImmersedDisk K)
    (p : Disk) : (reflectedIntrinsicNeat D).map p=reflection (D.map p) :=
  reflectedIntrinsicProper_values D.toIntrinsicProperImmersedDisk p

theorem reflectedIntrinsicNeat_derivative {K : Representative} (D : IntrinsicNeatImmersedDisk K)
    (p : Disk) : canonicalDerivative (reflectedIntrinsicNeat D).map p=
      reflection.toContinuousLinearEquiv.toContinuousLinearMap.comp (canonicalDerivative D.map p) :=
  reflectedIntrinsicProper_derivative D.toIntrinsicProperImmersedDisk p

/-- Auxiliary native negative images reuse the same exact interior value adapter. -/
def intrinsicNegativeDoubleImages (h : Disk → E4) : Set E4 := negativeDoubleImages (diskValueMap h)

theorem intrinsicNegativeImages_eq_of_disk_values (h : Disk → E4) (F : E2 → E4)
    (hEq : ∀ p : Disk, F (p : E2)=h p) :
    intrinsicNegativeDoubleImages h=negativeDoubleImages F := by
  have hv : EqOn (diskValueMap h) F closedD2 := fun p hp =>
    (diskValueMap_values h (⟨p,hp⟩ : Disk)).trans (hEq ⟨p,hp⟩).symm
  exact negativeDoubleImages_eq_of_eqOn_interiorD2 (hv.mono interiorD2_subset_closedD2)
    (fun p hp => (diskValueMap_eventuallyEq h F hEq p hp).fderiv_eq)

theorem intrinsic_toNeighborhood_negativeImages {K : Representative} (D : IntrinsicProperImmersedDisk K) :
    intrinsicNegativeDoubleImages D.map=negativeDoubleImages D.toNeighborhood.map :=
  intrinsicNegativeImages_eq_of_disk_values D.map D.toNeighborhood.map D.toNeighborhood_values

theorem intrinsic_ofNeighborhood_negativeImages {K : Representative} (D : NeighborhoodProperImmersedDisk K) :
    intrinsicNegativeDoubleImages (IntrinsicProperImmersedDisk.ofNeighborhood D).map=negativeDoubleImages D.map :=
  intrinsicNegativeImages_eq_of_disk_values _ D.map (fun _ => rfl)

def intrinsicNegativeDoublePointCount {K : Representative} (D : IntrinsicProperImmersedDisk K) : ℕ :=
  (intrinsicNegativeDoubleImages D.map).ncard

def intrinsicNeatNegativeDoublePointCount {K : Representative} (D : IntrinsicNeatImmersedDisk K) : ℕ :=
  intrinsicNegativeDoublePointCount D.toIntrinsicProperImmersedDisk

theorem intrinsic_negativeImages_finite {K : Representative} (D : IntrinsicProperImmersedDisk K) :
    (intrinsicNegativeDoubleImages D.map).Finite :=
  D.doubleImages_finite.subset (negativeDoubleImages_subset _)

theorem intrinsic_total_eq_positive_add_negative {K : Representative} (D : IntrinsicProperImmersedDisk K) :
    intrinsicTotalDoublePointCount D=intrinsicPositiveDoublePointCount D+intrinsicNegativeDoublePointCount D := by
  change (intrinsicDoubleImages D.map).ncard=(intrinsicPositiveDoubleImages D.map).ncard+
    (intrinsicNegativeDoubleImages D.map).ncard
  rw [D.toNeighborhood_images.1,D.toNeighborhood_images.2,intrinsic_toNeighborhood_negativeImages]
  apply signedImages_ncard _ D.toNeighborhood.noTriple (neighborhood_transverse_det D.toNeighborhood)
  rw [← D.toNeighborhood_images.1]
  exact D.doubleImages_finite

/-- Exact native determinant negation at every two interior source points. -/
theorem reflectedIntrinsicProper_determinant {K : Representative} (D : IntrinsicProperImmersedDisk K)
    (p q : Disk) (hp : (p : E2)∈interiorD2) (hq : (q : E2)∈interiorD2) :
    doublePointDeterminant (diskValueMap (reflectedIntrinsicProper D).map) (p : E2) (q : E2)=
      -doublePointDeterminant (diskValueMap D.map) (p : E2) (q : E2) := by
  have hv : ∀ r : Disk, (reflection ∘ D.toNeighborhood.map) (r : E2)=(reflectedIntrinsicProper D).map r := by
    intro r
    simp only [comp_apply,D.toNeighborhood_values,reflectedIntrinsicProper_values]
  have hn := doublePointDeterminant_eq_of_fderiv_eq
    (diskValueMap_eventuallyEq _ _ hv (p : E2) hp).fderiv_eq
    (diskValueMap_eventuallyEq _ _ hv (q : E2) hq).fderiv_eq
  have ho := doublePointDeterminant_eq_of_fderiv_eq
    (diskValueMap_eventuallyEq _ _ D.toNeighborhood_values (p : E2) hp).fderiv_eq
    (diskValueMap_eventuallyEq _ _ D.toNeighborhood_values (q : E2) hq).fderiv_eq
  rw [hn,reflection_determinant_map _ D.toNeighborhood_smooth,ho]

theorem reflectedIntrinsic_positiveImages {K : Representative} (D : IntrinsicProperImmersedDisk K) :
    intrinsicPositiveDoubleImages (reflectedIntrinsicProper D).map=reflection '' intrinsicNegativeDoubleImages D.map := by
  rw [reflectedIntrinsicProper,(IntrinsicProperImmersedDisk.ofNeighborhood_images _).2,
    reflectedNeighborhood_positiveImages,← intrinsic_toNeighborhood_negativeImages]

theorem reflectedIntrinsic_negativeImages {K : Representative} (D : IntrinsicProperImmersedDisk K) :
    intrinsicNegativeDoubleImages (reflectedIntrinsicProper D).map=reflection '' intrinsicPositiveDoubleImages D.map := by
  rw [reflectedIntrinsicProper,intrinsic_ofNeighborhood_negativeImages,
    reflectedNeighborhood_negativeImages,← D.toNeighborhood_images.2]

theorem reflectedIntrinsic_doubleImages {K : Representative} (D : IntrinsicProperImmersedDisk K) :
    intrinsicDoubleImages (reflectedIntrinsicProper D).map=reflection '' intrinsicDoubleImages D.map := by
  rw [reflectedIntrinsicProper,(IntrinsicProperImmersedDisk.ofNeighborhood_images _).1,
    reflectedNeighborhood_doubleImages,← D.toNeighborhood_images.1]

@[simp] theorem reflectedIntrinsic_positive {K : Representative} (D : IntrinsicProperImmersedDisk K) :
    intrinsicPositiveDoublePointCount (reflectedIntrinsicProper D)=intrinsicNegativeDoublePointCount D := by
  unfold intrinsicPositiveDoublePointCount intrinsicNegativeDoublePointCount
  rw [reflectedIntrinsic_positiveImages,Set.ncard_image_of_injective _ reflection.injective]

@[simp] theorem reflectedIntrinsic_negative {K : Representative} (D : IntrinsicProperImmersedDisk K) :
    intrinsicNegativeDoublePointCount (reflectedIntrinsicProper D)=intrinsicPositiveDoublePointCount D := by
  unfold intrinsicPositiveDoublePointCount intrinsicNegativeDoublePointCount
  rw [reflectedIntrinsic_negativeImages,Set.ncard_image_of_injective _ reflection.injective]

@[simp] theorem reflectedIntrinsic_total {K : Representative} (D : IntrinsicProperImmersedDisk K) :
    intrinsicTotalDoublePointCount (reflectedIntrinsicProper D)=intrinsicTotalDoublePointCount D := by
  unfold intrinsicTotalDoublePointCount
  rw [reflectedIntrinsic_doubleImages,Set.ncard_image_of_injective _ reflection.injective]

@[simp] theorem toNeighborhood_negative_count {K : Representative} (D : IntrinsicNeatImmersedDisk K) :
    neatNegativeDoublePointCount D.toNeighborhood=intrinsicNeatNegativeDoublePointCount D :=
  congrArg Set.ncard (intrinsic_toNeighborhood_negativeImages D.toIntrinsicProperImmersedDisk).symm

@[simp] theorem ofNeighborhood_negative_count {K : Representative} (D : NeighborhoodNeatImmersedDisk K) :
    intrinsicNeatNegativeDoublePointCount (IntrinsicNeatImmersedDisk.ofNeighborhood D)=neatNegativeDoublePointCount D :=
  congrArg Set.ncard (intrinsic_ofNeighborhood_negativeImages D.toNeighborhoodProperImmersedDisk)

@[simp] theorem reflectedIntrinsicNeat_positive {K : Representative} (D : IntrinsicNeatImmersedDisk K) :
    intrinsicNeatPositiveDoublePointCount (reflectedIntrinsicNeat D)=intrinsicNeatNegativeDoublePointCount D :=
  reflectedIntrinsic_positive D.toIntrinsicProperImmersedDisk

@[simp] theorem reflectedIntrinsicNeat_negative {K : Representative} (D : IntrinsicNeatImmersedDisk K) :
    intrinsicNeatNegativeDoublePointCount (reflectedIntrinsicNeat D)=intrinsicNeatPositiveDoublePointCount D :=
  reflectedIntrinsic_negative D.toIntrinsicProperImmersedDisk

@[simp] theorem reflectedIntrinsicNeat_total {K : Representative} (D : IntrinsicNeatImmersedDisk K) :
    intrinsicNeatTotalDoublePointCount (reflectedIntrinsicNeat D)=intrinsicNeatTotalDoublePointCount D :=
  reflectedIntrinsic_total D.toIntrinsicProperImmersedDisk

/-- Literal native restriction commutes with reflection. -/
theorem intrinsic_ofNeighborhood_reflection_values {K : Representative} (D : NeighborhoodNeatImmersedDisk K)
    (p : Disk) : (IntrinsicNeatImmersedDisk.ofNeighborhood (reflectedNeighborhoodNeat D)).map p=
      (reflectedIntrinsicNeat (IntrinsicNeatImmersedDisk.ofNeighborhood D)).map p := by
  rw [reflectedIntrinsicNeat_values]
  rfl

/-- The constructed ambient extension commutes with reflection on every disk value. -/
theorem intrinsic_toNeighborhood_reflection_values {K : Representative} (D : IntrinsicNeatImmersedDisk K)
    (p : Disk) : (reflectedIntrinsicNeat D).toNeighborhood.map (p : E2)=
      (reflectedNeighborhoodNeat D.toNeighborhood).map (p : E2) := by
  rw [(reflectedIntrinsicNeat D).toNeighborhood_values,reflectedIntrinsicNeat_values]
  change reflection (D.map p)=reflection (D.toNeighborhood.map (p : E2))
  rw [D.toNeighborhood_values]

/-- Every actual first jet, including the boundary normal, also commutes. -/
theorem intrinsic_toNeighborhood_reflection_derivative {K : Representative} (D : IntrinsicNeatImmersedDisk K)
    (p : Disk) : fderiv ℝ (reflectedIntrinsicNeat D).toNeighborhood.map (p : E2)=
      fderiv ℝ (reflectedNeighborhoodNeat D.toNeighborhood).map (p : E2) := by
  rw [(reflectedIntrinsicNeat D).toNeighborhood_derivative,reflectedIntrinsicNeat_derivative]
  change reflection.toContinuousLinearEquiv.toContinuousLinearMap.comp (canonicalDerivative D.map p)=
    fderiv ℝ (reflection ∘ D.toNeighborhood.map) (p : E2)
  rw [reflection_fderiv_at D.toNeighborhood.map (p : E2)
    (neighborhood_differentiableAt D.toNeighborhood.toNeighborhoodProperImmersedDisk _ p.property),
    D.toNeighborhood_derivative]

end ActualMirrorSignedDisk12