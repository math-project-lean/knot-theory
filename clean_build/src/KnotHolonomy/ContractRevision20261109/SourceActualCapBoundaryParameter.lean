import KnotHolonomy.ContractRevision20261109.SourceActualSeifertCap

/-!
The boundary parametrization of the constructed SOURCE cap is obtained
from the actual two smooth circle embeddings with equal image. Both
smooth inverse directions are proved using their immersion charts.
This supplies a real circle diffeomorphism rather than adding one as
a premise. Its orientation sign and the cap collar are separate.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Manifold Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryParameter
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry KnotHolonomy.Family
open SourceEndpointContracts SourceRawComplementGeometry SourceActualSeifertCap
open SurfaceLocalGeometry

section CircleImage
variable (f g : Representative) (h : range f = range g)

include h in
private theorem leftWitness (z : Circle) : ∃ w, f w=g z := by
  change g z ∈ range f
  rw [h]
  exact mem_range_self z
include h in
private theorem rightWitness (z : Circle) : ∃ w, g w=f z := by
  change f z ∈ range g
  rw [←h]
  exact mem_range_self z

def sameImageCircleEquiv : Circle ≃ Circle where
  toFun z := Classical.choose (leftWitness f g h z)
  invFun z := Classical.choose (rightWitness f g h z)
  left_inv z := by
    apply g.isEmbedding.injective
    rw [Classical.choose_spec (rightWitness f g h _),
      Classical.choose_spec (leftWitness f g h z)]
  right_inv z := by
    apply f.isEmbedding.injective
    rw [Classical.choose_spec (leftWitness f g h _),
      Classical.choose_spec (rightWitness f g h z)]

theorem sameImageCircleEquiv_point (z : Circle) :
    f (sameImageCircleEquiv f g h z)=g z :=
  Classical.choose_spec (leftWitness f g h z)

theorem sameImageCircleEquiv_symm_point (z : Circle) :
    g ((sameImageCircleEquiv f g h).symm z)=f z :=
  Classical.choose_spec (rightWitness f g h z)

theorem sameImageCircleEquiv_contMDiff :
    ContMDiff (𝓡 1) (𝓡 1) ∞ (sameImageCircleEquiv f g h) := by
  have he : f ∘ sameImageCircleEquiv f g h = g :=
    funext (sameImageCircleEquiv_point f g h)
  have hc : Continuous (sameImageCircleEquiv f g h) :=
    f.isEmbedding.isInducing.continuous_iff.mpr (he.symm ▸ g.contMDiff.continuous)
  exact (ContMDiff.iff_comp_isImmersion f.isImmersion).mpr ⟨hc, he.symm ▸ g.contMDiff⟩

theorem sameImageCircleEquiv_symm_contMDiff :
    ContMDiff (𝓡 1) (𝓡 1) ∞ (sameImageCircleEquiv f g h).symm := by
  have he : g ∘ (sameImageCircleEquiv f g h).symm = f :=
    funext (sameImageCircleEquiv_symm_point f g h)
  have hc : Continuous (sameImageCircleEquiv f g h).symm :=
    g.isEmbedding.isInducing.continuous_iff.mpr (he.symm ▸ f.contMDiff.continuous)
  exact (ContMDiff.iff_comp_isImmersion g.isImmersion).mpr ⟨hc, he.symm ▸ f.contMDiff⟩

def sameImageCircleDiffeomorph : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle where
  toEquiv := sameImageCircleEquiv f g h
  contMDiff_toFun := sameImageCircleEquiv_contMDiff f g h
  contMDiff_invFun := sameImageCircleEquiv_symm_contMDiff f g h

end CircleImage

def sourceTransportedBoundary (x : TargetSpectralPoint) (d : SourceWorkingDisk x) : Representative :=
  (OrientedDoubleTwistEmbedding.actualRepresentative x.m).transDiffeomorph (actualSourceAmbient x d)

theorem sourceTransportedBoundary_range (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    range (sourceTransportedBoundary x d)=range d.representative := by
  ext q
  constructor
  · rintro ⟨z,rfl⟩
    exact actualSourceAmbient_range x d ▸
      ⟨OrientedDoubleTwistEmbedding.actualRepresentative x.m z,mem_range_self z,rfl⟩
  · intro hq
    have hq' : q ∈ actualSourceAmbient x d ''
        range (OrientedDoubleTwistEmbedding.actualRepresentative x.m) :=
      (actualSourceAmbient_range x d).symm ▸ hq
    obtain ⟨y,⟨z,rfl⟩,hz⟩ := hq'
    exact ⟨z,hz⟩

/-- Chosen from the existing geometry; no supplied boundary diffeomorphism. -/
def sourceCapBoundaryParameter (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle :=
  sameImageCircleDiffeomorph (sourceTransportedBoundary x d) d.representative
    (sourceTransportedBoundary_range x d)

/-- The same native surface boundary, reparametrized to the literal d.knot. -/
def sourceCapBoundaryMap (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    TauCeti.SmoothCircleEmbedding boundaryModel (sourceCapSurface x).core.carrier :=
  (sourceCapSurface x).boundary.map.compDiffeomorph (sourceCapBoundaryParameter x d)

theorem sourceCapBoundaryMap_whole_range (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    range (sourceCapBoundaryMap x d)=boundaryModel.boundary (sourceCapSurface x).core.carrier := by
  rw [sourceCapBoundaryMap, TauCeti.SmoothEmbedding.range_compDiffeomorph]
  exact (sourceCapSurface x).boundary.wholeBoundary

theorem sourceCapBoundaryMap_sphere_value (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (z : Circle) : sourceCapSphereEmbedding x d (sourceCapBoundaryMap x d z)=d.representative z := by
  change sourceCapSphereEmbedding x d
    ((sourceCapSurface x).boundary.map (sourceCapBoundaryParameter x d z)) = _
  rw [sourceCapSphereEmbedding_boundary_point]
  exact sameImageCircleEquiv_point (sourceTransportedBoundary x d) d.representative
    (sourceTransportedBoundary_range x d) z

theorem sourceCapBoundaryMap_cap_value (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (z : Circle) : (sourceCap x d).map (sourceCapBoundaryMap x d z)=ambientKnot d.representative z := by
  exact ((sourceCap x d).preserves_knot_boundary d.representative
    (sourceCapBoundaryMap x d).toContMDiffMap
    (sourceCapBoundaryMap_whole_range x d) (sourceCapBoundaryMap_sphere_value x d)).1 z

#print axioms sameImageCircleDiffeomorph
#print axioms sourceCapBoundaryMap_cap_value
end KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryParameter
