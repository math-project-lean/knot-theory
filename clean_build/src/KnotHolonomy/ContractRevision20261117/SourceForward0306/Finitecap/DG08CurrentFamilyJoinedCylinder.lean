import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentFilledRadialSheet
import Mathlib.Topology.CompactOpen
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentInteriorCylinder
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Topology Metric
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapBranchedCarrier
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (e : CurrentRadialOriginFiber x d n)
variable (L : C(I × Circle,ActualInteriorMouthSource x d))

def currentFamilyRadialCircleMap :
    C(I × (I × Circle),CapFilledCarrier x d n) :=
  (currentRadialFilledMap x d n hn e).comp
    ⟨fun q => ((L q.2).val,q.1),
      (continuous_subtype_val.comp (L.continuous.comp continuous_snd)).prodMk continuous_fst⟩

theorem currentFamilyRadialCircleMap_projection (q : I × (I × Circle)) :
    (capBranchedProjection x d n (currentFamilyRadialCircleMap x d n hn e L q)).val =
      (q.1.val : ℝ) • (sourceCap x d).map (L q.2).val := by
  change (capBranchedProjection x d n (currentRadialFilledMap x d n hn e ((L q.2).val,q.1))).val = _
  rw [currentRadialFilledMap_projection]
  rfl

theorem currentFamilyRadialCircleMap_projection_lt (q : I × (I × Circle)) :
    ‖(capBranchedProjection x d n (currentFamilyRadialCircleMap x d n hn e L q)).val‖ < 1 := by
  rw [currentFamilyRadialCircleMap_projection,norm_smul,Real.norm_eq_abs,abs_of_nonneg q.1.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) q.1.property.2).trans_lt (L q.2).property

def currentFamilyInteriorRadialCircleMap :
    C(I × (I × Circle),ActualCapInterior x d n hn) :=
  factorThroughActualInteriorByProjection x d n hn (currentFamilyRadialCircleMap x d n hn e L)
    (currentFamilyRadialCircleMap_projection_lt x d n hn e L)

def currentFamilyInteriorPole : ActualCapInterior x d n hn :=
  ⟨capCoverInclusion x d n e.val,by
    apply actualInterior_of_projection_norm_lt_one x d n hn
    have h := currentFamilyRadialCircleMap_projection_lt x d n hn e L (0,(0,1))
    change ‖(capBranchedProjection x d n (currentRadialFilled x d n e ((L (0,1)).val,0))).val‖ < 1 at h
    rwa [currentRadialFilled_zero] at h⟩

def currentFamilyInteriorEquator : C(I × Circle,ActualCapInterior x d n hn) :=
  (actualInteriorBranchMouth x d n hn).comp L

theorem currentFamilyInteriorRadialCircleMap_zero (z : I × Circle) :
    currentFamilyInteriorRadialCircleMap x d n hn e L (0,z)=currentFamilyInteriorPole x d n hn e L := by
  apply Subtype.ext
  exact currentRadialFilled_zero x d n e (L z).val

theorem currentFamilyInteriorRadialCircleMap_one (z : I × Circle) :
    currentFamilyInteriorRadialCircleMap x d n hn e L (1,z)=currentFamilyInteriorEquator x d n hn L z := by
  apply Subtype.ext
  exact currentRadialFilled_axis x d n e (L z).val

def currentFamilyInteriorRadialPath :
    Path (ContinuousMap.const (I × Circle) (currentFamilyInteriorPole x d n hn e L))
      (currentFamilyInteriorEquator x d n hn L) where
  toFun := (currentFamilyInteriorRadialCircleMap x d n hn e L).curry
  continuous_toFun := (currentFamilyInteriorRadialCircleMap x d n hn e L).curry.continuous
  source' := ContinuousMap.ext (currentFamilyInteriorRadialCircleMap_zero x d n hn e L)
  target' := ContinuousMap.ext (currentFamilyInteriorRadialCircleMap_one x d n hn e L)

/-- North uses f and south uses e; matching boundaries are the literal
original branch mouth on L, already in the current actual interior. -/
def currentFamilyInteriorJoinedPath (f : CurrentRadialOriginFiber x d n) :
    Path (ContinuousMap.const (I × Circle) (currentFamilyInteriorPole x d n hn f L))
      (ContinuousMap.const (I × Circle) (currentFamilyInteriorPole x d n hn e L)) :=
  (currentFamilyInteriorRadialPath x d n hn f L).trans (currentFamilyInteriorRadialPath x d n hn e L).symm

def currentFamilyInteriorJoinedCylinder (f : CurrentRadialOriginFiber x d n) :
    C(I × (I × Circle),ActualCapInterior x d n hn) :=
  (currentFamilyInteriorJoinedPath x d n hn e L f).toContinuousMap.uncurry

theorem currentFamilyInteriorJoinedCylinder_zero (f : CurrentRadialOriginFiber x d n) (z : I × Circle) :
    currentFamilyInteriorJoinedCylinder x d n hn e L f (0,z)=currentFamilyInteriorPole x d n hn f L := by
  change currentFamilyInteriorJoinedPath x d n hn e L f 0 z = _
  rw [Path.source]
  rfl

theorem currentFamilyInteriorJoinedCylinder_one (f : CurrentRadialOriginFiber x d n) (z : I × Circle) :
    currentFamilyInteriorJoinedCylinder x d n hn e L f (1,z)=currentFamilyInteriorPole x d n hn e L := by
  change currentFamilyInteriorJoinedPath x d n hn e L f 1 z = _
  rw [Path.target]
  rfl

#print axioms currentFamilyInteriorRadialCircleMap
#print axioms currentFamilyInteriorJoinedCylinder
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
