import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentFilledRadialSheet
import Mathlib.Topology.CompactOpen
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Topology Metric
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapBranchedCarrier
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (e : CurrentRadialOriginFiber x d n)
variable (L : C(Circle,ActualInteriorMouthSource x d))

def currentRadialCircleMap :
    C(I × Circle,CapFilledCarrier x d n) :=
  (currentRadialFilledMap x d n hn e).comp
    ⟨fun q => ((L q.2).val,q.1),
      (continuous_subtype_val.comp (L.continuous.comp continuous_snd)).prodMk continuous_fst⟩

theorem currentRadialCircleMap_projection (q : I × Circle) :
    (capBranchedProjection x d n (currentRadialCircleMap x d n hn e L q)).val =
      (q.1.val : ℝ) • (sourceCap x d).map (L q.2).val := by
  change (capBranchedProjection x d n (currentRadialFilledMap x d n hn e ((L q.2).val,q.1))).val = _
  rw [currentRadialFilledMap_projection]
  rfl

theorem currentRadialCircleMap_projection_lt (q : I × Circle) :
    ‖(capBranchedProjection x d n (currentRadialCircleMap x d n hn e L q)).val‖ < 1 := by
  rw [currentRadialCircleMap_projection,norm_smul,Real.norm_eq_abs,abs_of_nonneg q.1.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) q.1.property.2).trans_lt (L q.2).property

def currentInteriorRadialCircleMap :
    C(I × Circle,ActualCapInterior x d n hn) :=
  factorThroughActualInteriorByProjection x d n hn (currentRadialCircleMap x d n hn e L)
    (currentRadialCircleMap_projection_lt x d n hn e L)

def currentInteriorPole : ActualCapInterior x d n hn :=
  ⟨capCoverInclusion x d n e.val,by
    apply actualInterior_of_projection_norm_lt_one x d n hn
    have h := currentRadialCircleMap_projection_lt x d n hn e L (0,1)
    change ‖(capBranchedProjection x d n (currentRadialFilled x d n e ((L 1).val,0))).val‖ < 1 at h
    rwa [currentRadialFilled_zero] at h⟩

def currentInteriorEquator : C(Circle,ActualCapInterior x d n hn) :=
  (actualInteriorBranchMouth x d n hn).comp L

theorem currentInteriorRadialCircleMap_zero (z : Circle) :
    currentInteriorRadialCircleMap x d n hn e L (0,z)=currentInteriorPole x d n hn e L := by
  apply Subtype.ext
  exact currentRadialFilled_zero x d n e (L z).val

theorem currentInteriorRadialCircleMap_one (z : Circle) :
    currentInteriorRadialCircleMap x d n hn e L (1,z)=currentInteriorEquator x d n hn L z := by
  apply Subtype.ext
  exact currentRadialFilled_axis x d n e (L z).val

def currentInteriorRadialPath :
    Path (ContinuousMap.const Circle (currentInteriorPole x d n hn e L))
      (currentInteriorEquator x d n hn L) where
  toFun := (currentInteriorRadialCircleMap x d n hn e L).curry
  continuous_toFun := (currentInteriorRadialCircleMap x d n hn e L).curry.continuous
  source' := ContinuousMap.ext (currentInteriorRadialCircleMap_zero x d n hn e L)
  target' := ContinuousMap.ext (currentInteriorRadialCircleMap_one x d n hn e L)

/-- North uses f and south uses e; matching boundaries are the literal
original branch mouth on L, already in the current actual interior. -/
def currentInteriorJoinedPath (f : CurrentRadialOriginFiber x d n) :
    Path (ContinuousMap.const Circle (currentInteriorPole x d n hn f L))
      (ContinuousMap.const Circle (currentInteriorPole x d n hn e L)) :=
  (currentInteriorRadialPath x d n hn f L).trans (currentInteriorRadialPath x d n hn e L).symm

def currentInteriorJoinedCylinder (f : CurrentRadialOriginFiber x d n) :
    C(I × Circle,ActualCapInterior x d n hn) :=
  (currentInteriorJoinedPath x d n hn e L f).toContinuousMap.uncurry

theorem currentInteriorJoinedCylinder_zero (f : CurrentRadialOriginFiber x d n) (z : Circle) :
    currentInteriorJoinedCylinder x d n hn e L f (0,z)=currentInteriorPole x d n hn f L := by
  change currentInteriorJoinedPath x d n hn e L f 0 z = _
  rw [Path.source]
  rfl

theorem currentInteriorJoinedCylinder_one (f : CurrentRadialOriginFiber x d n) (z : Circle) :
    currentInteriorJoinedCylinder x d n hn e L f (1,z)=currentInteriorPole x d n hn e L := by
  change currentInteriorJoinedPath x d n hn e L f 1 z = _
  rw [Path.target]
  rfl

#print axioms currentInteriorRadialCircleMap
#print axioms currentInteriorJoinedCylinder
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
