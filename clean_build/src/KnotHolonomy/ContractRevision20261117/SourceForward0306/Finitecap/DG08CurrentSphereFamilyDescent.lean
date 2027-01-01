import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentSphereClass

/-! Adapted from the geometric descent proof in archived SourceSphereCylinderHomotopy.
Reproved against the current quotient and signed cycle with no archival native import.
Exact endpoint-constant cylinder families descend to homotopies of
the SAME geometric two-sphere. The homology statement concerns the literal
root north-minus-south cycle and assumes no fundamental-class certificate. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function CategoryTheory Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentSphereInterpolation
open CurrentSphereGeometry CurrentSphereCycle
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopNaturality

variable {Y : Type} [TopologicalSpace Y]

def sphereCylinderFamilyProjection : C(I×(I×Circle),I×Sphere2) :=
  ⟨fun q=>(q.1,suspensionToSphere q.2),
    continuous_fst.prodMk (suspensionToSphere.continuous.comp continuous_snd)⟩

theorem sphereCylinderFamilyProjection_quotient : IsQuotientMap sphereCylinderFamilyProjection := by
  have hc:IsClosedMap sphereCylinderFamilyProjection:=by
    intro s hs
    exact (hs.isCompact.image sphereCylinderFamilyProjection.continuous).isClosed
  apply hc.isQuotientMap sphereCylinderFamilyProjection.continuous
  rintro ⟨s,z⟩
  obtain ⟨q,hq⟩:=suspensionToSphere_surjective z
  exact ⟨(s,q),Prod.ext rfl hq⟩

theorem cylinderFamily_factors_sphere (H : C(I×(I×Circle),Y)) (e f : Y)
    (h0 : ∀s z,H (s,(0,z))=e) (h1 : ∀s z,H (s,(1,z))=f) :
    Function.FactorsThrough H sphereCylinderFamilyProjection := by
  intro q q' he
  have hs:q.1=q'.1:=congrArg (fun z : I×Sphere2=>z.1) he
  have ht:suspensionToSphere q.2=suspensionToSphere q'.2:=congrArg Prod.snd he
  rcases eq_or_of_suspensionToSphere_eq ht with ht | ⟨h,h'⟩ | ⟨h,h'⟩
  · exact congrArg H (Prod.ext hs ht)
  · rcases q with ⟨s,t,z⟩;rcases q' with ⟨s',t',z'⟩
    dsimp at h h'
    subst t;subst t'
    rw [h0,h0]
  · rcases q with ⟨s,t,z⟩;rcases q' with ⟨s',t',z'⟩
    dsimp at h h'
    subst t;subst t'
    rw [h1,h1]

def cylinderFamilySphereMap (H : C(I×(I×Circle),Y)) (e f : Y)
    (h0 : ∀s z,H (s,(0,z))=e) (h1 : ∀s z,H (s,(1,z))=f) : C(I×Sphere2,Y) :=
  sphereCylinderFamilyProjection_quotient.lift H (cylinderFamily_factors_sphere H e f h0 h1)

theorem cylinderFamilySphereMap_suspension (H : C(I×(I×Circle),Y)) (e f : Y)
    (h0 : ∀s z,H (s,(0,z))=e) (h1 : ∀s z,H (s,(1,z))=f) (s : I) (q : I×Circle) :
    cylinderFamilySphereMap H e f h0 h1 (s,suspensionToSphere q)=H (s,q) :=
  DFunLike.congr_fun (sphereCylinderFamilyProjection_quotient.lift_comp H
    (cylinderFamily_factors_sphere H e f h0 h1)) (s,q)

theorem sphereMembraneClass_eq_of_homotopy {F G : C(Sphere2,Y)} (H : F.Homotopy G) :
    sphereMembraneClass ≫ HomologicalComplex.homologyMap (chainMap F) 2=
      sphereMembraneClass ≫ HomologicalComplex.homologyMap (chainMap G) 2 := by
  congr 1
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (C := ModuleCat.{0} ℚ) (X := TopCat.of Sphere2) (Y := TopCat.of Y)
    (f := TopCat.ofHom F) (g := TopCat.ofHom G) H rationalCoefficient 2

#print axioms cylinderFamilySphereMap_suspension
#print axioms sphereMembraneClass_eq_of_homotopy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentSphereInterpolation
