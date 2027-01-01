import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20ActualCapCharacter
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapPositiveMeridian SourceActualCapNormalTubePair
open KnotHolonomy.Family KnotTubularNeighborhood KnotTubeMap KnotBoundaryTorus
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def actualCapMeridianTubeSource (k c : Circle) : ↑(tubeDomainOpen d.representative) :=
  ⟨(k,capPositiveBoundaryNormal x d k (capMeridianCoordinates x d c)),by
    change ‖capPositiveBoundaryNormal x d k (capMeridianCoordinates x d c)‖ < tubeRadius d.representative
    rw [capPositiveMeridian_native_radius]
    exact capMeridianRadius_lt_native x d⟩

def actualCapMeridianOverlap (k : Circle) : C(Circle,Overlap d.representative) where
  toFun c := ⟨(capNativeMeridian x d k c).val, (capNativeMeridian x d k c).property,by
    have h := ((tubeHomeomorph d.representative) (actualCapMeridianTubeSource x d k c)).property
    rw [tubeHomeomorph_apply] at h
    exact h⟩
  continuous_toFun := (continuous_subtype_val.comp (capNativeMeridian x d k).continuous).subtype_mk _

theorem actualCapMeridianOverlap_original (k : Circle) :
    (overlapToComplement d.representative).comp (actualCapMeridianOverlap x d k)=capNativeMeridian x d k := by
  apply ContinuousMap.ext
  intro c
  rfl

theorem actualCapMeridianOverlap_coordinates (k c : Circle) :
    overlapCoordinates d.representative (actualCapMeridianOverlap x d k c)=
      (k,capPositiveBoundaryNormal x d k (capMeridianCoordinates x d c)) := by
  have he : overlapToTube d.representative (actualCapMeridianOverlap x d k c)=
      (tubeHomeomorph d.representative) (actualCapMeridianTubeSource x d k c) := by
    apply Subtype.ext
    have hv : (overlapToTube d.representative (actualCapMeridianOverlap x d k c)).val =
        tubeMap d.representative (actualCapMeridianTubeSource x d k c).val := rfl
    exact hv.trans (tubeHomeomorph_apply d.representative (actualCapMeridianTubeSource x d k c)).symm
  unfold overlapCoordinates
  rw [he]
  unfold tubeCoordinates
  rw [Homeomorph.symm_apply_apply]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.actualCapMeridianOverlap
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.actualCapMeridianOverlap_coordinates
