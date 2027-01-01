import KnotHolonomy.ContractRevision20261109.SourceActualCapOpenNormalTube
import KnotHolonomy.ContractRevision20261109.SourceActualCapNativeUnitaryTransition

/-!
Actual pair data for the two excisions and product Thom route: the zero
section is closed and lies in G; the original whole cap is closed in the
same ball and lies in W; the generated homeomorphism identifies their
complements. A common positive fiber radius is supplied from compactness.
On the original boundary its fiber map is the SAME knot tube composed with
a unitary, positive native rotation, retaining any longitudinal winding.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapNormalTubePair
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry
open SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapUniformInjectivity SourceActualCapRelativeNormalMap
open SourceActualCapIntrinsicCollar SourceActualCapNativeBoundaryGerm
open SourceActualCapBoundaryNormal SourceActualCapBoundaryNormalTrivialization
open SourceActualCapPositiveNormalCoordinates SourceActualCapOpenNormalTube
open SourceActualCapNativeNormalFrame SourceActualCapNativeUnitaryTransition

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capZeroNormalSection : Set (CapNormalSource x) := {q | q.2=0}

theorem capZeroNormalSection_isClosed : IsClosed (capZeroNormalSection x) :=
  isClosed_singleton.preimage continuous_snd

theorem capZeroNormalSection_subset_positiveDomain :
    capZeroNormalSection x ⊆ capPositiveOpenNormalDomain x d := by
  rintro ⟨p,z⟩ hz
  change z=0 at hz
  subst z
  exact capPositiveOpenNormalDomain_zero x d p

def capDivisorInBall : Set ClosedBall4 := {y | y.val∈sourceCapDivisor x d}

theorem capDivisorInBall_isClosed : IsClosed (capDivisorInBall x d) :=
  (sourceCap x d).isClosedEmbedding.isClosed_range.preimage continuous_subtype_val

theorem capDivisorInBall_subset_openImage : capDivisorInBall x d ⊆ capOpenNormalImage x d :=
  capOpenNormalImage_contains_cap x d

theorem capPositiveNormalTube_pair (q : capPositiveOpenNormalDomain x d) :
    (capPositiveOpenNormalHomeomorph x d q).val∈capDivisorInBall x d ↔
      q.val∈capZeroNormalSection x :=
  capPositiveOpenNormalTube_divisor_iff x d q

def capNormalTubeComplementHomeomorph :
    {q : capPositiveOpenNormalDomain x d // q.val∉capZeroNormalSection x} ≃ₜ
      {y : capOpenNormalImage x d // y.val∉capDivisorInBall x d} :=
  (capPositiveOpenNormalHomeomorph x d).subtype (fun q => (not_congr (capPositiveNormalTube_pair x d q)).symm)

theorem capPositiveNormalTube_exists_common_radius :
    ∃ r : ℝ, 0<r ∧ ∀ p : CapSurface x, ∀ z : ℝ × ℝ,
      ‖z‖≤r → (p,z)∈capPositiveOpenNormalDomain x d :=
  compact_base_uniform_closed_radius (capPositiveOpenNormalDomain x d)
    (capPositiveOpenNormalDomain_isOpen x d) (capPositiveOpenNormalDomain_zero x d)

def capPositiveTubeRadius : ℝ := (capPositiveNormalTube_exists_common_radius x d).choose

theorem capPositiveTubeRadius_pos : 0<capPositiveTubeRadius x d :=
  (capPositiveNormalTube_exists_common_radius x d).choose_spec.1

theorem capPositiveTubeRadius_mem (p : CapSurface x) (z : ℝ × ℝ)
    (hz : ‖z‖≤capPositiveTubeRadius x d) : (p,z)∈capPositiveOpenNormalDomain x d :=
  (capPositiveNormalTube_exists_common_radius x d).choose_spec.2 p z hz

def capNativeBoundaryBase (k : Circle) : CapSurface x :=
  capCollarParameter x d (k,⟨0,le_rfl,(capCollarWidth_pos x d).le⟩)

def capNativeBoundaryPoint (k : Circle) : CapNativeClosedCollar x d :=
  (k,⟨0,le_rfl,(capNativeCollarWidth_pos x d).le⟩)

def capPositiveBoundaryNormal (k : Circle) : (ℝ × ℝ) →L[ℝ] NormalE2 :=
  (capBoundaryNormalTransition x d (capNativeBoundaryBase x d k)).comp
    (capPositiveNormalFrame x d (capNativeBoundaryBase x d k))

def capBoundaryUnitaryScalar (k : Circle) : ℂ :=
  capNativeUnitaryScalar x d (capNativeBoundaryPoint x d k)

theorem capBoundaryUnitaryScalar_norm (k : Circle) : ‖capBoundaryUnitaryScalar x d k‖=1 :=
  capNativeUnitaryScalar_norm x d (capNativeBoundaryPoint x d k)

theorem capPositiveBoundaryNormal_complex (k : Circle) (z : ℝ × ℝ) :
    normalComplexCLM (capPositiveBoundaryNormal x d k z)=
      capBoundaryUnitaryScalar x d k*((z.1 : ℂ)+(z.2 : ℂ)*Complex.I) :=
  capPositiveNormalFrame_original_complex x d (capNativeBoundaryPoint x d k) z

/-- The prescribed boundary tube is literal, not an unidentified normal tube. -/
theorem capPositiveRelativeNormal_boundary (k : Circle) (z : ℝ × ℝ) :
    capRelativeNormalMap x d (capNativeBoundaryBase x d k)
      (capPositiveNormalFrame x d (capNativeBoundaryBase x d k) z)=
      (KnotTubeMap.tubeMap d.representative (k,capPositiveBoundaryNormal x d k z) : E4) := by
  have h := capRelativeNormalMap_nativeBoundary_zero x d k (capPositiveBoundaryNormal x d k z)
  change capRelativeNormalMap x d (capNativeBoundaryBase x d k)
    (capBoundaryNormalInverse x d (capNativeBoundaryBase x d k)
      (capBoundaryNormalTransition x d (capNativeBoundaryBase x d k)
        (capPositiveNormalFrame x d (capNativeBoundaryBase x d k) z)))=_ at h
  rw [capBoundaryNormalInverse_left x d (capNativeBoundaryBase x d k)
    (capCollarParameter_mem_region x d _)] at h
  exact h

theorem capPositiveOpenNormalTube_boundary (k : Circle) (z : ℝ × ℝ)
    (h : (capNativeBoundaryBase x d k,z)∈capPositiveOpenNormalDomain x d) :
    (capPositiveOpenNormalTube x d ⟨(capNativeBoundaryBase x d k,z),h⟩).val=
      (KnotTubeMap.tubeMap d.representative (k,capPositiveBoundaryNormal x d k z) : E4) := by
  rw [capPositiveOpenNormalTube_value]
  exact capPositiveRelativeNormal_boundary x d k z

#print axioms capNormalTubeComplementHomeomorph
#print axioms capPositiveNormalTube_exists_common_radius
#print axioms capPositiveOpenNormalTube_boundary
#print axioms capPositiveBoundaryNormal_complex
end KnotHolonomy.ContractRevision20261109.SourceActualCapNormalTubePair
