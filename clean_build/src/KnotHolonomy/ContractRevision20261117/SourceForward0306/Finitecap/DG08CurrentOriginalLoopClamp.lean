import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentOrderedSurfaceLoop
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentClampHelpers
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Manifold
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapIntrinsicCollar
open CurrentCompactChartFamily CurrentIntervalClampHomotopy CurrentLoopCircle

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable (c : ℝ) (hc : c < capCollarWidth x d)

private def currentCapCoordinateClamp (s : ClampTime) (q : CapCollarSource x d) :
    CapCollarSource x d := coordinateClamp Circle (capCollarWidth x d) c hc.le s q

/-- The historical formula with its threshold made explicit, acting on the
actual current intrinsic collar. The historical threshold has not been
identified with any independently chosen value. -/
def currentIntrinsicCapClamp (s : ClampTime) (p : CapSurface x) : CapSurface x :=
  chartMapFamily (capIntrinsicCollar x d).toOpenPartialHomeomorph
    (currentCapCoordinateClamp x d c hc) s p

theorem currentIntrinsicCapClamp_continuous :
    Continuous (fun q : ClampTime × CapSurface x => currentIntrinsicCapClamp x d c hc q.1 q.2) := by
  let K : Set (CapCollarSource x d) := {q | q.2.val ≤ c}
  apply chartMapFamily_continuous (capIntrinsicCollar x d).toOpenPartialHomeomorph
    (currentCapCoordinateClamp x d c hc) (coordinateClamp_continuous Circle _ _ hc.le) K
  · exact (isClosed_Iic.preimage (continuous_subtype_val.comp continuous_snd)).isCompact
  · intro q hq
    exact lt_of_le_of_lt hq hc
  · intro s q hq
    exact coordinateClamp_fixed Circle _ _ _ s q (not_le.mp hq).le
  · intro s q hq
    exact clampInterval_lt hc s q.2 hq

theorem currentIntrinsicCapClamp_zero (p : CapSurface x) :
    currentIntrinsicCapClamp x d c hc 0 p = p :=
  chartMapFamily_identity (capIntrinsicCollar x d).toOpenPartialHomeomorph _ _
    (coordinateClamp_zero Circle _ _ _) p

theorem currentIntrinsicCapClamp_one_mem (hc0 : 0 < c) (p : CapSurface x) :
    currentIntrinsicCapClamp x d c hc 1 p ∈ ActualInteriorMouthSource x d := by
  apply ((sourceCap x d).norm_lt_one_iff _).mpr
  by_contra h
  have hb : boundaryModel.IsBoundaryPoint (currentIntrinsicCapClamp x d c hc 1 p) :=
    (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).mpr h
  by_cases hi : p ∈ capIntrinsicCollarRegion x d
  · let q := capIntrinsicCollarInverse x d p
    have hq : q.2.val < capCollarWidth x d := (capIntrinsicCollar x d).map_target hi
    have he : capCollarParameter x d q=p := capIntrinsicCollarInverse_right x d p hi
    have hsrc : currentIntrinsicCapClamp x d c hc 1 (capCollarParameter x d q) =
        capCollarParameter x d (currentCapCoordinateClamp x d c hc 1 q) :=
      chartMapFamily_source (capIntrinsicCollar x d).toOpenPartialHomeomorph _ 1 hq
    rw [←he,hsrc] at hb
    have hzero := (capCollarParameter_boundary_iff x d (currentCapCoordinateClamp x d c hc 1 q)).mp hb
    have hle := coordinateClamp_endpoint_ge Circle (capCollarWidth x d) c hc.le q
    have : (currentCapCoordinateClamp x d c hc 1 q).2.val=0 := hzero
    change c ≤ (currentCapCoordinateClamp x d c hc 1 q).2.val at hle
    linarith
  · have hfix : currentIntrinsicCapClamp x d c hc 1 p = p := by
      classical
      change (if p∈(capIntrinsicCollar x d).target then _ else p)=p
      exact if_neg hi
    rw [hfix] at hb
    exact hi (capIntrinsicCollarRegion_contains_boundary x d p hb)

def currentIntrinsicCapClampIntoInterior (hc0 : 0 < c) :
    C(CapSurface x,ActualInteriorMouthSource x d) where
  toFun p := ⟨currentIntrinsicCapClamp x d c hc 1 p,currentIntrinsicCapClamp_one_mem x d c hc hc0 p⟩
  continuous_toFun := ((currentIntrinsicCapClamp_continuous x d c hc).comp
    (continuous_const.prodMk continuous_id)).subtype_mk _

def currentClampedOriginalLoop (hc0 : 0 < c) (i : Fin 2) :
    Path (currentIntrinsicCapClampIntoInterior x d c hc hc0 (currentOriginalSurfaceBase x))
      (currentIntrinsicCapClampIntoInterior x d c hc hc0 (currentOriginalSurfaceBase x)) :=
  (currentOriginalOrderedSurfaceLoop x i).map (currentIntrinsicCapClampIntoInterior x d c hc hc0).continuous

def currentClampedOriginalCircle (hc0 : 0 < c) (i : Fin 2) :
    C(Circle,ActualInteriorMouthSource x d) :=
  loopCircle (currentClampedOriginalLoop x d c hc hc0 i)

#print axioms currentIntrinsicCapClamp_continuous
#print axioms currentClampedOriginalCircle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
