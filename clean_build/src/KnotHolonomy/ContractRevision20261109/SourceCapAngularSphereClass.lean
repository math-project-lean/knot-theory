import KnotHolonomy.ContractRevision20261109.SourceCapAngularCylinderFamily
import KnotHolonomy.ContractRevision20261109.SourcePathCylinderHomotopy

/-! The actual finite outward angular representative has the SAME H2
class as the original radial membrane difference. The actual terminal
sheet is tau^(-k)e. All original loops are moved into the fixed interior
core by the already verified cap homotopy, without adding a core premise. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function CategoryTheory Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCapAngularSphereClass
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapAngularNormalBox SourceCapAngularBodyShrink SourceCapAngularShrinkEnds
open SourceCapCircularStripShrink SourceCapClockwiseDeck SourceCapAngularCylinderFamily
open SourceActualCapSlitSheets SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCapRadialFilledExtension SourceCapInteriorMembrane SourceLoopCircle001
open SourceSphereCylinderHomotopy SourcePathCylinderHomotopy SourceSphereMembraneCycle001
open SourceActualCapMembraneSphere001 SourceActualCapSphereClass001 SourceActualCapMembraneCycle

def circleFamilySlice {Y : Type} [TopologicalSpace Y] (s : I) :
    C(C(I×Circle,Y),C(Circle,Y)) :=
  (⟨fun q:C(I×Circle,Y)×Circle=>q.1 (s,q.2),
    continuous_eval.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))⟩ :
      C(C(I×Circle,Y)×Circle,Y)).curry

theorem circleFamilySlice_apply {Y : Type} [TopologicalSpace Y] (s : I)
    (F : C(I×Circle,Y)) (z : Circle) : circleFamilySlice s F z=F (s,z) := rfl

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable (n : ℕ) (hn : 0<n) (e : CapSlitCoverFiber x d n)
variable (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d)

def capAngularSlicePath (L : C(Circle,CapInteriorCore x d)) (s : I) :
    Path (ContinuousMap.const Circle (capCoverInclusion x d n e.val))
      (ContinuousMap.const Circle (capCoverInclusion x d n (capClockwiseSlitIndex x d n e).val)) :=
  (capAngularFamilyJoinedPath x d n hn e a ha haw L).map (circleFamilySlice s).continuous

theorem capAngularSlicePath_apply (L : C(Circle,CapInteriorCore x d)) (s t : I) (z : Circle) :
    capAngularSlicePath x d n hn e a ha haw L s t z=
      capAngularCylinderFamily x d n hn e a ha haw L (s,(t,z)) := rfl

theorem capAngularSliceSphere_eq (L : C(Circle,CapInteriorCore x d)) (s : I) :
    pathSphereMap (capAngularSlicePath x d n hn e a ha haw L s)=
      cylinderSphereMap (cylinderFamilySlice (capAngularCylinderFamily x d n hn e a ha haw L) s)
        (capCoverInclusion x d n e.val)
        (capCoverInclusion x d n (capClockwiseSlitIndex x d n e).val)
        (capAngularCylinderFamily_zero x d n hn e a ha haw L s)
        (capAngularCylinderFamily_one x d n hn e a ha haw L s) := by
  ext z
  obtain ⟨q,rfl⟩:=TauCeti.suspensionToSphere_surjective z
  rw [pathSphereMap_suspension,cylinderSphereMap_suspension]
  rfl

theorem capAngularSphereClass_amplitude (L : C(Circle,CapInteriorCore x d)) :
    sphereMembraneClass ≫ HomologicalComplex.homologyMap
      (chainMap (pathSphereMap (capAngularSlicePath x d n hn e a ha haw L 0))) 2=
    sphereMembraneClass ≫ HomologicalComplex.homologyMap
      (chainMap (pathSphereMap (capAngularSlicePath x d n hn e a ha haw L 1))) 2 := by
  rw [capAngularSliceSphere_eq,capAngularSliceSphere_eq]
  exact sphereMembraneClass_eq_of_homotopy (capAngularSphereHomotopy x d n hn e a ha haw L)

def capInteriorCoreCircle {p : CapSurface x} (γ : Path p p) : C(Circle,CapInteriorCore x d) where
  toFun z:=⟨capInteriorClamp x d (loopCircle γ z),capInteriorClamp_mem_core x d _⟩
  continuous_toFun:=((capInteriorClamp x d).continuous.comp (loopCircle γ).continuous).subtype_mk _

theorem capInteriorCoreCircle_value {p : CapSurface x} (γ : Path p p) (z : Circle) :
    (capInteriorCoreCircle x d γ z).val=loopCircle (capInteriorLoop x d γ) z := by
  obtain ⟨t,rfl⟩:=positiveCircleParam_surjective z
  change capInteriorClamp x d (loopCircle γ (positiveCircleParam t))=
    loopCircle (capInteriorLoop x d γ) (positiveCircleParam t)
  rw [loopCircle_param,loopCircle_param]
  rfl

theorem capAngularSlicePath_zero {p : CapSurface x} (γ : Path p p) :
    capAngularSlicePath x d n hn e a ha haw (capInteriorCoreCircle x d γ) 0=
      (capRadialCirclePath x d n hn e (capInteriorLoop x d γ)).trans
        ((Path.refl (capAxisCircle x d n hn (capInteriorLoop x d γ))).trans
          (capRadialCirclePath x d n hn (capClockwiseSlitIndex x d n e)
            (capInteriorLoop x d γ)).symm) := by
  ext t z
  change capAngularFamilyJoinedPath x d n hn e a ha haw
    (capInteriorCoreCircle x d γ) t (0,z)=_
  simp only [capAngularFamilyJoinedPath,Path.trans_apply]
  split_ifs
  · change capAngularBodyShrink x d a (positiveAngular_ribbon x d a ha haw) n e
      (0,((capInteriorCoreCircle x d γ z).val,_))=_
    rw [capAngularBodyShrink_original,capInteriorCoreCircle_value]
    rfl
  · change capCircularStripShrink x d a ha haw n e (0,(_,capInteriorCoreCircle x d γ z))=_
    rw [capCircularStripShrink_zero,capInteriorCoreCircle_value]
    rfl
  · change capAngularBodyShrink x d (-a) (negativeAngular_ribbon x d a ha haw) n
      (capClockwiseSlitIndex x d n e) (0,((capInteriorCoreCircle x d γ z).val,_))=_
    rw [capAngularBodyShrink_original,capInteriorCoreCircle_value]
    rfl

theorem pathSphereMap_original {p : CapSurface x} (γ : Path p p)
    (e f : CapSlitCoverFiber x d n) :
    pathSphereMap (capMembraneJoinedPath x d n hn e f γ)=capMembraneSphereMap x d n hn e f γ := by
  ext z
  obtain ⟨q,rfl⟩:=TauCeti.suspensionToSphere_surjective z
  rw [pathSphereMap_suspension,capMembraneSphereMap_suspension]
  rfl

def capFiniteAngularSphereMap {p : CapSurface x} (γ : Path p p) :
    C(TauCeti.Sphere2,CapFilledCarrier x d n) :=
  pathSphereMap (capAngularSlicePath x d n hn e a ha haw (capInteriorCoreCircle x d γ) 1)

theorem capFiniteAngularSphereClass_original {p : CapSurface x} (γ : Path p p) :
    sphereMembraneClass ≫ HomologicalComplex.homologyMap
      (chainMap (capFiniteAngularSphereMap x d n hn e a ha haw γ)) 2=
      capMembraneDifferenceClass x d n hn (capClockwiseSlitIndex x d n e) e γ := by
  change sphereMembraneClass ≫ HomologicalComplex.homologyMap
      (chainMap (pathSphereMap (capAngularSlicePath x d n hn e a ha haw
        (capInteriorCoreCircle x d γ) 1))) 2=_
  rw [←capAngularSphereClass_amplitude,capAngularSlicePath_zero]
  let P:=capRadialCirclePath x d n hn e (capInteriorLoop x d γ)
  let Q:=capRadialCirclePath x d n hn (capClockwiseSlitIndex x d n e) (capInteriorLoop x d γ)
  have H:(P.trans ((Path.refl _).trans Q.symm)).Homotopy (P.trans Q.symm):=
    (Path.Homotopy.refl P).hcomp (Path.Homotopy.reflTrans Q.symm)
  rw [pathSphereClass_eq H]
  change sphereMembraneClass ≫ HomologicalComplex.homologyMap
      (chainMap (pathSphereMap (capMembraneJoinedPath x d n hn
        (capClockwiseSlitIndex x d n e) e (capInteriorLoop x d γ)))) 2=_
  rw [pathSphereMap_original,actualSphere_class_pushforward,capInteriorLoop_membraneClass]

#print axioms capAngularSlicePath_zero
#print axioms capFiniteAngularSphereClass_original
end KnotHolonomy.ContractRevision20261109.SourceCapAngularSphereClass
