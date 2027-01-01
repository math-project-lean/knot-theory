import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentSpherePositiveGenerator
import KnotHolonomy.ContractRevision20261109.SourcePositiveCircleRationalClass001
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open KnotHolonomy.ContractRevision20261109
open CurrentSphereGeometry CurrentSphereCycle CurrentSphereMVBoundary CurrentEquatorGeometry
def originalPositiveOverlapIso : rationalCoefficient ≅ H1Object SphereOverlap :=
  SourcePositiveCircleRationalClass001.positiveCircleH1Iso ≪≫ currentActualEquatorH1Iso ≪≫
    H1Functor.mapIso (TopCat.isoOfHomeo (X := TopCat.of currentDoublePuncturedSphere)
      (Y := TopCat.of SphereOverlap) overlapHomeomorph)
theorem originalPositiveOverlapIso_hom :
    originalPositiveOverlapIso.hom = loopClassMap positiveOverlapLoop := by
  let e : C(currentDoublePuncturedSphere,SphereOverlap) := ⟨overlapHomeomorph,overlapHomeomorph.continuous⟩
  change (SourcePositiveCircleRationalClass001.positiveCircleH1Iso.hom ≫ currentActualEquatorH1Iso.hom) ≫ H1Functor.map (TopCat.ofHom e) = _
  rw [currentActualEquatorH1Iso_hom,SourcePositiveCircleRationalClass001.positiveCircleH1Iso_actual_loop,loopClassMap_map,loopClassMap_map]
  rfl
/-- The literal MV map normalized by the restored historical circle coordinate, not by an
assumed labeling of sphere generators. Valid on every rational class. -/
def historicalCircleCoordinateOnSphere : (chainComplexQ Sphere2).homology 2 ≅ rationalCoefficient := by
  letI := currentSphereMVδ_isIso
  exact asIso currentSphereMVδ ≪≫ originalPositiveOverlapIso.symm
theorem historicalCircleCoordinateOnSphere_positive :
    sphereMembraneClass ≫ historicalCircleCoordinateOnSphere.hom = 𝟙 rationalCoefficient := by
  change sphereMembraneClass ≫ currentSphereMVδ ≫ originalPositiveOverlapIso.inv = _
  rw [← Category.assoc,currentSphereMembraneClass_actual_boundary,←originalPositiveOverlapIso_hom, Iso.hom_inv_id]
#print axioms historicalCircleCoordinateOnSphere_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
