import KnotHolonomy.ContractRevision20261109.SourceActualCapMembraneCycle
import KnotHolonomy.ContractRevision20261109.SourceLoopCircle001
import TauCeti.Topology.Sphere.Suspension
import Mathlib.Topology.CompactOpen

/-!
An actual map of the standard geometric two-sphere into the SAME filled
cap, built from the SAME two radial membranes and original closed path.
For the original difference M_f-M_e, north is f and south is e. The
positive sphere cycle is north minus south. No singular cycle is given
an embedded normal bundle, and no fundamental-class identification is
assumed in this module.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Topology Metric
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapMembraneSphere001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCyclicCover SourceActualCapSlitSheets SourceCapBranchedCarrier
open SourceCapBranchedTopology SourceCapRadialFilledExtension SourceActualCapMembraneCycle
open SourceLoopCircle001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capAxisCircle (n : ℕ) (hn : 0<n) {p : CapSurface x} (γ : Path p p) :
    C(Circle, CapFilledCarrier x d n) :=
  (⟨capBranchInclusion x d n, capBranchInclusion_continuous x d n hn⟩ :
    C(CapSurface x, CapFilledCarrier x d n)).comp (loopCircle γ)

def capRadialCircleMap (n : ℕ) (hn : 0<n) (e : CapSlitCoverFiber x d n)
    {p : CapSurface x} (γ : Path p p) : C(unitInterval × Circle, CapFilledCarrier x d n) :=
  (capRadialFilledMap x d n hn e).comp
    ⟨fun q => (loopCircle γ q.2, q.1),
      ((loopCircle γ).continuous.comp continuous_snd).prodMk continuous_fst⟩

theorem capRadialCircleMap_zero (n : ℕ) (hn : 0<n) (e : CapSlitCoverFiber x d n)
    {p : CapSurface x} (γ : Path p p) (z : Circle) :
    capRadialCircleMap x d n hn e γ (0,z) = capCoverInclusion x d n e.val :=
  capRadialFilledMap_zero x d n hn e (loopCircle γ z)

theorem capRadialCircleMap_one (n : ℕ) (hn : 0<n) (e : CapSlitCoverFiber x d n)
    {p : CapSurface x} (γ : Path p p) (z : Circle) :
    capRadialCircleMap x d n hn e γ (1,z) = capAxisCircle x d n hn γ z :=
  capRadialFilledMap_axis x d n hn e (loopCircle γ z)

theorem capRadialCircleMap_param (n : ℕ) (hn : 0<n) (e : CapSlitCoverFiber x d n)
    {p : CapSurface x} (γ : Path p p) (a t : unitInterval) :
    capRadialCircleMap x d n hn e γ (a,positiveCircleParam t) =
      capLoopRadialSquare x d n hn e γ (a,t) := by
  change capRadialFilledMap x d n hn e (loopCircle γ (positiveCircleParam t),a) =
    capRadialFilledMap x d n hn e (γ t,a)
  rw [loopCircle_param]

def capRadialCirclePath (n : ℕ) (hn : 0<n) (e : CapSlitCoverFiber x d n)
    {p : CapSurface x} (γ : Path p p) :
    Path (ContinuousMap.const Circle (capCoverInclusion x d n e.val))
      (capAxisCircle x d n hn γ) where
  toFun := (capRadialCircleMap x d n hn e γ).curry
  continuous_toFun := (capRadialCircleMap x d n hn e γ).curry.continuous
  source' := by ext z; exact capRadialCircleMap_zero x d n hn e γ z
  target' := by ext z; exact capRadialCircleMap_one x d n hn e γ z

def capMembraneJoinedPath (n : ℕ) (hn : 0<n) (e f : CapSlitCoverFiber x d n)
    {p : CapSurface x} (γ : Path p p) :
    Path (ContinuousMap.const Circle (capCoverInclusion x d n f.val))
      (ContinuousMap.const Circle (capCoverInclusion x d n e.val)) :=
  (capRadialCirclePath x d n hn f γ).trans (capRadialCirclePath x d n hn e γ).symm

def capMembraneJoinedCylinder (n : ℕ) (hn : 0<n) (e f : CapSlitCoverFiber x d n)
    {p : CapSurface x} (γ : Path p p) : C(unitInterval × Circle, CapFilledCarrier x d n) :=
  (capMembraneJoinedPath x d n hn e f γ).toContinuousMap.uncurry

theorem capMembraneJoinedCylinder_zero (n : ℕ) (hn : 0<n)
    (e f : CapSlitCoverFiber x d n) {p : CapSurface x} (γ : Path p p) (z : Circle) :
    capMembraneJoinedCylinder x d n hn e f γ (0,z) = capCoverInclusion x d n f.val := by
  change capMembraneJoinedPath x d n hn e f γ 0 z = _
  rw [Path.source]
  rfl

theorem capMembraneJoinedCylinder_one (n : ℕ) (hn : 0<n)
    (e f : CapSlitCoverFiber x d n) {p : CapSurface x} (γ : Path p p) (z : Circle) :
    capMembraneJoinedCylinder x d n hn e f γ (1,z) = capCoverInclusion x d n e.val := by
  change capMembraneJoinedPath x d n hn e f γ 1 z = _
  rw [Path.target]
  rfl

theorem capMembraneJoinedCylinder_factors (n : ℕ) (hn : 0<n)
    (e f : CapSlitCoverFiber x d n) {p : CapSurface x} (γ : Path p p) :
    Function.FactorsThrough (capMembraneJoinedCylinder x d n hn e f γ)
      TauCeti.suspensionToSphere := by
  intro q q' heq
  rcases TauCeti.eq_or_of_suspensionToSphere_eq heq with he | ⟨h,h'⟩ | ⟨h,h'⟩
  · exact congrArg (capMembraneJoinedCylinder x d n hn e f γ) he
  · rcases q with ⟨a,z⟩; rcases q' with ⟨a',z'⟩
    dsimp at h h'
    subst a; subst a'
    rw [capMembraneJoinedCylinder_zero, capMembraneJoinedCylinder_zero]
  · rcases q with ⟨a,z⟩; rcases q' with ⟨a',z'⟩
    dsimp at h h'
    subst a; subst a'
    rw [capMembraneJoinedCylinder_one, capMembraneJoinedCylinder_one]

theorem actualSphereSuspension_isQuotientMap :
    IsQuotientMap TauCeti.suspensionToSphere := by
  have hclosed : IsClosedMap TauCeti.suspensionToSphere := by
    intro s hs
    exact (hs.isCompact.image TauCeti.suspensionToSphere.continuous).isClosed
  exact hclosed.isQuotientMap TauCeti.suspensionToSphere.continuous
    TauCeti.suspensionToSphere_surjective

def capMembraneSphereMap (n : ℕ) (hn : 0<n) (e f : CapSlitCoverFiber x d n)
    {p : CapSurface x} (γ : Path p p) : C(TauCeti.Sphere2, CapFilledCarrier x d n) :=
  actualSphereSuspension_isQuotientMap.lift
    (capMembraneJoinedCylinder x d n hn e f γ)
    (capMembraneJoinedCylinder_factors x d n hn e f γ)

theorem capMembraneSphereMap_suspension (n : ℕ) (hn : 0<n)
    (e f : CapSlitCoverFiber x d n) {p : CapSurface x} (γ : Path p p)
    (a : unitInterval) (z : Circle) :
    capMembraneSphereMap x d n hn e f γ (TauCeti.suspensionToSphere (a,z)) =
      capMembraneJoinedCylinder x d n hn e f γ (a,z) := by
  exact DFunLike.congr_fun (actualSphereSuspension_isQuotientMap.lift_comp
    (capMembraneJoinedCylinder x d n hn e f γ)
    (capMembraneJoinedCylinder_factors x d n hn e f γ)) (a,z)

theorem capMembraneSphereMap_north (n : ℕ) (hn : 0<n)
    (e f : CapSlitCoverFiber x d n) {p : CapSurface x} (γ : Path p p) :
    capMembraneSphereMap x d n hn e f γ TauCeti.Sphere2.north =
      capCoverInclusion x d n f.val := by
  rw [← (TauCeti.suspensionToSphere_eq_north_iff (0,1)).mpr rfl,
    capMembraneSphereMap_suspension, capMembraneJoinedCylinder_zero]

theorem capMembraneSphereMap_south (n : ℕ) (hn : 0<n)
    (e f : CapSlitCoverFiber x d n) {p : CapSurface x} (γ : Path p p) :
    capMembraneSphereMap x d n hn e f γ TauCeti.Sphere2.south =
      capCoverInclusion x d n e.val := by
  rw [← (TauCeti.suspensionToSphere_eq_south_iff (1,1)).mpr rfl,
    capMembraneSphereMap_suspension, capMembraneJoinedCylinder_one]

#print axioms capMembraneSphereMap_suspension
#print axioms capMembraneSphereMap_north
#print axioms capMembraneSphereMap_south
end KnotHolonomy.ContractRevision20261109.SourceActualCapMembraneSphere001
