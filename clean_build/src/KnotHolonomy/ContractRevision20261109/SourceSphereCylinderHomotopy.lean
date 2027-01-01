import KnotHolonomy.ContractRevision20261109.SourceActualCapSphereClass001

/-! Exact endpoint-constant cylinder families descend to homotopies of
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
namespace KnotHolonomy.ContractRevision20261109.SourceSphereCylinderHomotopy
open SourceActualCapMembraneSphere001 SourceSphereMembraneCycle001
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopNaturality

variable {Y : Type} [TopologicalSpace Y]

theorem cylinder_factors_sphere (C : C(I×Circle,Y)) (e f : Y)
    (h0 : ∀z,C (0,z)=e) (h1 : ∀z,C (1,z)=f) :
    Function.FactorsThrough C TauCeti.suspensionToSphere := by
  intro q q' he
  rcases TauCeti.eq_or_of_suspensionToSphere_eq he with he | ⟨h,h'⟩ | ⟨h,h'⟩
  · exact congrArg C he
  · rcases q with ⟨t,z⟩;rcases q' with ⟨t',z'⟩
    dsimp at h h'
    subst t;subst t'
    rw [h0,h0]
  · rcases q with ⟨t,z⟩;rcases q' with ⟨t',z'⟩
    dsimp at h h'
    subst t;subst t'
    rw [h1,h1]

def cylinderSphereMap (C : C(I×Circle,Y)) (e f : Y)
    (h0 : ∀z,C (0,z)=e) (h1 : ∀z,C (1,z)=f) : C(TauCeti.Sphere2,Y) :=
  actualSphereSuspension_isQuotientMap.lift C (cylinder_factors_sphere C e f h0 h1)

theorem cylinderSphereMap_suspension (C : C(I×Circle,Y)) (e f : Y)
    (h0 : ∀z,C (0,z)=e) (h1 : ∀z,C (1,z)=f) (q : I×Circle) :
    cylinderSphereMap C e f h0 h1 (TauCeti.suspensionToSphere q)=C q :=
  DFunLike.congr_fun (actualSphereSuspension_isQuotientMap.lift_comp C
    (cylinder_factors_sphere C e f h0 h1)) q

def sphereCylinderFamilyProjection : C(I×(I×Circle),I×TauCeti.Sphere2) :=
  ⟨fun q=>(q.1,TauCeti.suspensionToSphere q.2),
    continuous_fst.prodMk (TauCeti.suspensionToSphere.continuous.comp continuous_snd)⟩

theorem sphereCylinderFamilyProjection_quotient : IsQuotientMap sphereCylinderFamilyProjection := by
  have hc:IsClosedMap sphereCylinderFamilyProjection:=by
    intro s hs
    exact (hs.isCompact.image sphereCylinderFamilyProjection.continuous).isClosed
  apply hc.isQuotientMap sphereCylinderFamilyProjection.continuous
  rintro ⟨s,z⟩
  obtain ⟨q,hq⟩:=TauCeti.suspensionToSphere_surjective z
  exact ⟨(s,q),Prod.ext rfl hq⟩

theorem cylinderFamily_factors_sphere (H : C(I×(I×Circle),Y)) (e f : Y)
    (h0 : ∀s z,H (s,(0,z))=e) (h1 : ∀s z,H (s,(1,z))=f) :
    Function.FactorsThrough H sphereCylinderFamilyProjection := by
  intro q q' he
  have hs:q.1=q'.1:=congrArg (fun z : I×TauCeti.Sphere2=>z.1) he
  have ht:TauCeti.suspensionToSphere q.2=TauCeti.suspensionToSphere q'.2:=congrArg Prod.snd he
  rcases TauCeti.eq_or_of_suspensionToSphere_eq ht with ht | ⟨h,h'⟩ | ⟨h,h'⟩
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
    (h0 : ∀s z,H (s,(0,z))=e) (h1 : ∀s z,H (s,(1,z))=f) : C(I×TauCeti.Sphere2,Y) :=
  sphereCylinderFamilyProjection_quotient.lift H (cylinderFamily_factors_sphere H e f h0 h1)

theorem cylinderFamilySphereMap_suspension (H : C(I×(I×Circle),Y)) (e f : Y)
    (h0 : ∀s z,H (s,(0,z))=e) (h1 : ∀s z,H (s,(1,z))=f) (s : I) (q : I×Circle) :
    cylinderFamilySphereMap H e f h0 h1 (s,TauCeti.suspensionToSphere q)=H (s,q) :=
  DFunLike.congr_fun (sphereCylinderFamilyProjection_quotient.lift_comp H
    (cylinderFamily_factors_sphere H e f h0 h1)) (s,q)

def cylinderFamilySlice (H : C(I×(I×Circle),Y)) (s : I) : C(I×Circle,Y) :=
  H.comp ⟨fun q=>(s,q),continuous_const.prodMk continuous_id⟩

def cylinderSphereHomotopy (H : C(I×(I×Circle),Y)) (e f : Y)
    (h0 : ∀s z,H (s,(0,z))=e) (h1 : ∀s z,H (s,(1,z))=f) :
    (cylinderSphereMap (cylinderFamilySlice H 0) e f (h0 0) (h1 0)).Homotopy
      (cylinderSphereMap (cylinderFamilySlice H 1) e f (h0 1) (h1 1)) where
  toFun:=cylinderFamilySphereMap H e f h0 h1
  continuous_toFun:=(cylinderFamilySphereMap H e f h0 h1).continuous
  map_zero_left:=by
    intro z
    obtain ⟨q,rfl⟩:=TauCeti.suspensionToSphere_surjective z
    rw [cylinderFamilySphereMap_suspension,cylinderSphereMap_suspension]
    rfl
  map_one_left:=by
    intro z
    obtain ⟨q,rfl⟩:=TauCeti.suspensionToSphere_surjective z
    rw [cylinderFamilySphereMap_suspension,cylinderSphereMap_suspension]
    rfl

theorem sphereMembraneClass_eq_of_homotopy {F G : C(TauCeti.Sphere2,Y)} (H : F.Homotopy G) :
    sphereMembraneClass ≫ HomologicalComplex.homologyMap (chainMap F) 2=
      sphereMembraneClass ≫ HomologicalComplex.homologyMap (chainMap G) 2 := by
  congr 1
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (C := ModuleCat.{0} ℚ) (X := TopCat.of TauCeti.Sphere2) (Y := TopCat.of Y)
    (f := TopCat.ofHom F) (g := TopCat.ofHom G) H rationalCoefficient 2

#print axioms cylinderSphereHomotopy
#print axioms sphereMembraneClass_eq_of_homotopy
end KnotHolonomy.ContractRevision20261109.SourceSphereCylinderHomotopy
