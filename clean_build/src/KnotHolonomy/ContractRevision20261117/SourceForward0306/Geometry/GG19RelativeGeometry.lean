import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.OpenExcision
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
open KnotHolonomy.Unknotting.KnotType
open DifferentialGeometry.Topology

abbrev relativeIntersection (K : Representative) : Set (TubeOpen K) :=
  subspaceIntersection (exteriorOpen K : Set S3) (tubularOpen K : Set S3)

def relativeOverlapHomeomorph (K : Representative) : Overlap K ≃ₜ ↑(relativeIntersection K) where
  toFun p := ⟨⟨p.val,p.property.2⟩,p.property.1⟩
  invFun p := ⟨p.val.val,⟨p.property,p.val.property⟩⟩
  left_inv p := rfl
  right_inv p := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

def relativeIntersectionToTube (K : Representative) : C(↑(relativeIntersection K),TubeOpen K) :=
  singularSubspaceInclusion (relativeIntersection K)
def relativeIntersectionToExterior (K : Representative) : C(↑(relativeIntersection K),ExteriorOpen K) :=
  ⟨fun p => ⟨p.val.val,p.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

def actualOpenExcision (K : Representative) (n : ℕ) :=
  integralRelativeOpenExcisionIso n (exteriorOpen K : Set S3) (tubularOpen K : Set S3)
    (exteriorOpen K).isOpen (tubularOpen K).isOpen (actual_open_cover K)

def actualExcisionLinearEquiv (K : Representative) (n : ℕ) :
    integralRelativeHomology n (relativeIntersection K) ≃ₗ[ℤ]
      integralRelativeHomology n (exteriorOpen K : Set S3) :=
  (actualOpenExcision K n).toLinearEquiv

theorem actual_relative_connecting_square (K : Representative) :
    (integralSingularHomologyMap 1 (relativeIntersectionToExterior K)).comp
      (integralRelativeConnecting 1 (relativeIntersection K)) =
    (integralRelativeConnecting 1 (exteriorOpen K : Set S3)).comp
      (actualExcisionLinearEquiv K 2).toLinearMap := by
  have h := integralRelativeConnecting_natural 1 (singularSubspaceInclusion (tubularOpen K : Set S3))
    (A := relativeIntersection K) (B := (exteriorOpen K : Set S3))
    (fun p hp => hp)
  have he := integralRelativeOpenExcisionIso_hom 2
    (exteriorOpen K : Set S3) (tubularOpen K : Set S3)
    (exteriorOpen K).isOpen (tubularOpen K).isOpen (actual_open_cover K)
  change (actualExcisionLinearEquiv K 2).toLinearMap = _ at he
  rw [he]
  exact h

theorem relativeOverlap_tube_readback (K : Representative) :
    (relativeIntersectionToTube K).comp ⟨relativeOverlapHomeomorph K,(relativeOverlapHomeomorph K).continuous⟩ = overlapToTube K := by
  apply ContinuousMap.ext
  intro p
  rfl

theorem relativeOverlap_exterior_readback (K : Representative) :
    (relativeIntersectionToExterior K).comp ⟨relativeOverlapHomeomorph K,(relativeOverlapHomeomorph K).continuous⟩ = overlapToExterior K := by
  apply ContinuousMap.ext
  intro p
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19.actual_relative_connecting_square
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19.relativeOverlap_exterior_readback
