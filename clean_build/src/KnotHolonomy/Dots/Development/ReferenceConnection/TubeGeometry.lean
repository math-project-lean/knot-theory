import KnotHolonomy.Dots.Development.ReferenceConnection.Cutoff

/-! The existing actual tube inverse restricted to the fixed open complement.
All regularity statements use its proved open target and the removed zero section. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Function Filter Set Topology Manifold

namespace KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotComplement

/-- The actual part of the open complement lying in the proved tube image. -/
def puncturedTube (K : Representative) : Set (Complement K) :=
  ((↑) : Complement K → S3) ⁻¹' (tubeImageOpen K : Set S3)

theorem puncturedTube_isOpen (K : Representative) : IsOpen (puncturedTube K) :=
  (tubeImageOpen K).isOpen.preimage continuous_subtype_val

/-- The smaller closed tube viewed inside the complement; compactness is not claimed here. -/
def cutoffRegion (K : Representative) : Set (Complement K) :=
  ((↑) : Complement K → S3) ⁻¹' cutoffTube K

theorem cutoffRegion_isClosed (K : Representative) : IsClosed (cutoffRegion K) :=
  (cutoffTube_isClosed K).preimage continuous_subtype_val

theorem cutoffRegion_subset_puncturedTube (K : Representative) :
    cutoffRegion K ⊆ puncturedTube K := fun _ h => cutoffTube_subset_tubeImage K h

/-- The already proved global tube inverse composed with the actual complement inclusion.
Its totalized values outside the tube are not asserted to be smooth. -/
def tubeInverse (K : Representative) (p : Complement K) : Source :=
  (tubularHomeomorph K).symm (p : S3)

/-- The actual inverse equation holds on the genuine punctured tube. -/
theorem tubeInverse_right_inv (K : Representative) {p : Complement K}
    (hp : p ∈ puncturedTube K) : tubeMap K (tubeInverse K p) = (p : S3) :=
  (tubularHomeomorph K).right_inv hp

theorem tubeInverse_mem_domain (K : Representative) {p : Complement K}
    (hp : p ∈ puncturedTube K) : tubeInverse K p ∈ (tubeDomainOpen K : Set Source) :=
  (tubularHomeomorph K).map_target hp

/-- Removing the actual knot removes exactly the zero normal vector from the inverse tube coordinates. -/
theorem tubeInverse_normal_ne_zero (K : Representative) {p : Complement K}
    (hp : p ∈ puncturedTube K) : (tubeInverse K p).2 ≠ 0 := by
  intro hz
  apply p.property
  refine ⟨(tubeInverse K p).1, ?_⟩
  calc
    K (tubeInverse K p).1 = tubeMap K ((tubeInverse K p).1, 0) := (tubeMap_zero _ _).symm
    _ = tubeMap K (tubeInverse K p) := congrArg (tubeMap K) (Prod.ext rfl hz.symm)
    _ = (p : S3) := tubeInverse_right_inv K hp

/-- Genuine smoothness on the actual open punctured tube. -/
theorem tubeInverse_contMDiffOn (K : Representative) :
    ContMDiffOn (𝓡 3) sourceModel ∞ (tubeInverse K) (puncturedTube K) :=
  (tubularHomeomorph_contMDiffOn_symm K).comp contMDiff_subtype_val.contMDiffOn
    (fun _ h => h)

theorem tubeInverse_contMDiffAt (K : Representative) {p : Complement K}
    (hp : p ∈ puncturedTube K) : ContMDiffAt (𝓡 3) sourceModel ∞ (tubeInverse K) p :=
  (tubeInverse_contMDiffOn K p hp).contMDiffAt ((puncturedTube_isOpen K).mem_nhds hp)

/-- Wherever a point of the tube is outside the smaller closed cutoff region,
the actual radial coefficient is zero. -/
theorem radialCutoff_tubeInverse_eq_zero (K : Representative) {p : Complement K}
    (hp : p ∈ puncturedTube K) (hc : p ∉ cutoffRegion K) :
    radialCutoff K (tubeInverse K p).2 = 0 := by
  apply radialCutoff_eq_zero K
  by_contra h
  apply hc
  refine ⟨tubeInverse K p, ?_, tubeInverse_right_inv K hp⟩
  exact (lt_of_not_ge h).le

end KnotHolonomy.Dots.Development.ReferenceConnection
