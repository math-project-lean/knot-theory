import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentSphereFilledReadback
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry KnotHolonomy.Handoff20261011
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open CurrentLoopCircle

theorem currentOriginalHomologyPositive (x : TargetSpectralPoint) : 0<x.m :=
  lt_of_lt_of_le (by decide : 0<(2:ℕ)) x.hm

/-- The literal base of the original ordered SOURCE loop. -/
def currentOriginalSurfaceBase (x : TargetSpectralPoint) : CapSurface x :=
  SeifertPositiveSurfaceSpine.surfaceBase x.m (currentOriginalHomologyPositive x)

/-- The original archived loop formula: actual carrierLoop, actual m, and
the same Fin 2 index. Reversing its band readback does not reverse the path. -/
def currentOriginalOrderedSurfaceLoop (x : TargetSpectralPoint) (i : Fin 2) :
    Path (currentOriginalSurfaceBase x) (currentOriginalSurfaceBase x) :=
  TargetSeifertPairing.carrierLoop x.m (currentOriginalHomologyPositive x) i

theorem currentOriginalOrderedSurfaceLoop_native_order (x : TargetSpectralPoint) (i : Fin 2) :
    currentOriginalOrderedSurfaceLoop x i =
      SeifertPositiveSurfaceSpine.physicalCoreLoop x.m (currentOriginalHomologyPositive x) (Fin.rev i) := rfl

def currentOriginalOrderedSurfaceBasis (x : TargetSpectralPoint) :
    Module.Basis (Fin 2) ℚ (H1Q (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.PositiveCarrier x.m (currentOriginalHomologyPositive x))) :=
  (SeifertPositiveSurfaceSpine.surfaceHomologyBasis x.m (currentOriginalHomologyPositive x)).reindex Fin.revPerm

theorem currentOriginalOrderedSurfaceBasis_actual_loop (x : TargetSpectralPoint) (i : Fin 2) :
    currentOriginalOrderedSurfaceBasis x i=loopClass (currentOriginalOrderedSurfaceLoop x i) := by
  let B := SeifertPositiveSurfaceSpine.surfaceHomologyBasis x.m (currentOriginalHomologyPositive x)
  have hb : (B.reindex Fin.revPerm) i = B (Fin.rev i) := by
    rw [Module.Basis.reindex_apply,Fin.revPerm_symm,Fin.revPerm_apply]
  exact hb.trans (SeifertPositiveSurfaceSpine.surfaceHomologyBasis_physicalCoreLoop x.m
    (currentOriginalHomologyPositive x) (Fin.rev i))

#print axioms currentOriginalOrderedSurfaceLoop_native_order
#print axioms currentOriginalOrderedSurfaceBasis_actual_loop
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
