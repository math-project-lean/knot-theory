import KnotHolonomy.ContractRevision20261109.SourceSphereCylinderHomotopy

/-! Endpoint-fixed path homotopies in the space of actual circle maps
descend to homotopies of the same suspension sphere. The transported
homology class is the literal north-minus-south singular membrane cycle. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function CategoryTheory Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourcePathCylinderHomotopy
open SourceSphereCylinderHomotopy SourceSphereMembraneCycle001
open SourceActualCapMembraneSphere001
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopNaturality

variable {Y : Type} [TopologicalSpace Y] {e f : Y}

def pathCylinder (P : Path (ContinuousMap.const Circle e) (ContinuousMap.const Circle f)) :
    C(I×Circle,Y) := P.toContinuousMap.uncurry

theorem pathCylinder_zero (P : Path (ContinuousMap.const Circle e) (ContinuousMap.const Circle f))
    (z : Circle) : pathCylinder P (0,z)=e := by
  change P 0 z=e
  rw [P.source]
  rfl

theorem pathCylinder_one (P : Path (ContinuousMap.const Circle e) (ContinuousMap.const Circle f))
    (z : Circle) : pathCylinder P (1,z)=f := by
  change P 1 z=f
  rw [P.target]
  rfl

def pathSphereMap (P : Path (ContinuousMap.const Circle e) (ContinuousMap.const Circle f)) :
    C(TauCeti.Sphere2,Y) :=
  cylinderSphereMap (pathCylinder P) e f (pathCylinder_zero P) (pathCylinder_one P)

theorem pathSphereMap_suspension
    (P : Path (ContinuousMap.const Circle e) (ContinuousMap.const Circle f)) (q : I×Circle) :
    pathSphereMap P (TauCeti.suspensionToSphere q)=P q.1 q.2 :=
  cylinderSphereMap_suspension (pathCylinder P) e f (pathCylinder_zero P) (pathCylinder_one P) q

variable {P Q : Path (ContinuousMap.const Circle e) (ContinuousMap.const Circle f)}

def pathHomotopyCylinder (H : P.Homotopy Q) : C(I×(I×Circle),Y) :=
  H.toHomotopy.toContinuousMap.uncurry.comp
    ⟨fun q=>((q.1,q.2.1),q.2.2),
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)⟩

theorem pathHomotopyCylinder_zero (H : P.Homotopy Q) (s : I) (z : Circle) :
    pathHomotopyCylinder H (s,(0,z))=e := by
  change H (s,0) z=e
  rw [H.source]
  rfl

theorem pathHomotopyCylinder_one (H : P.Homotopy Q) (s : I) (z : Circle) :
    pathHomotopyCylinder H (s,(1,z))=f := by
  change H (s,1) z=f
  rw [H.target]
  rfl

def pathSphereHomotopy (H : P.Homotopy Q) : (pathSphereMap P).Homotopy (pathSphereMap Q) where
  toFun:=cylinderFamilySphereMap (pathHomotopyCylinder H) e f
    (pathHomotopyCylinder_zero H) (pathHomotopyCylinder_one H)
  continuous_toFun:=(cylinderFamilySphereMap (pathHomotopyCylinder H) e f
    (pathHomotopyCylinder_zero H) (pathHomotopyCylinder_one H)).continuous
  map_zero_left:=by
    intro z
    obtain ⟨q,rfl⟩:=TauCeti.suspensionToSphere_surjective z
    rw [cylinderFamilySphereMap_suspension,pathSphereMap_suspension]
    change H (0,q.1) q.2=P q.1 q.2
    exact DFunLike.congr_fun (H.map_zero_left q.1) q.2
  map_one_left:=by
    intro z
    obtain ⟨q,rfl⟩:=TauCeti.suspensionToSphere_surjective z
    rw [cylinderFamilySphereMap_suspension,pathSphereMap_suspension]
    change H (1,q.1) q.2=Q q.1 q.2
    exact DFunLike.congr_fun (H.map_one_left q.1) q.2

theorem pathSphereClass_eq (H : P.Homotopy Q) :
    sphereMembraneClass ≫ HomologicalComplex.homologyMap (chainMap (pathSphereMap P)) 2=
      sphereMembraneClass ≫ HomologicalComplex.homologyMap (chainMap (pathSphereMap Q)) 2 :=
  sphereMembraneClass_eq_of_homotopy (pathSphereHomotopy H)

#print axioms pathSphereHomotopy
#print axioms pathSphereClass_eq
end KnotHolonomy.ContractRevision20261109.SourcePathCylinderHomotopy
