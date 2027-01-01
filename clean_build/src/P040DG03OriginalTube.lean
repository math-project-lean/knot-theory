import P040DG03ActualTube
import P040DG03DoubleOrientation

universe uRaw36

/-! The original full-double DG02 tube, built from the original GC02
smooth positive auxiliary metric with the same Raw retained unchanged. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG03
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open GC01 GC02 DG01 DG01.RationalCap PD07Reentry1056 DG07

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local instance originalTubeAtlas :
    ChartedSpace DoubleCoordinates (ActualAuxiliaryDouble x d n hn) :=
  (actualGC01Data x d n hn).atlas
local instance originalTubeManifold :
    IsManifold DoubleModel ∞ (ActualAuxiliaryDouble x d n hn) :=
  originalDoubleManifold x d n hn
local instance originalTubeCompact : CompactSpace (ActualAuxiliaryDouble x d n hn) :=
  actualAuxiliaryDouble_compact x d n hn
local instance originalTubeT2 : T2Space (ActualAuxiliaryDouble x d n hn) :=
  actualAuxiliaryDouble_hausdorff x d n hn

variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)

def originalTubeMetric :
    GC02Data (M:=ActualAuxiliaryDouble x d n hn) (B:=ActualAuxiliaryDouble x d n hn)
      DoubleModel DoubleModel none raw :=
  buildGC02 DoubleModel DoubleModel (Or.inr (by norm_num [DoubleCoordinates,Module.finrank_prod]))
    none raw

theorem originalTubeMetric_retains_raw :
    (originalTubeMetric x d n hn raw).retainedPhysical = raw :=
  (originalTubeMetric x d n hn raw).physical_unchanged

def originalClosedNativeCover :
    GC07Data DoubleModel 4 (originalTubeMetric x d n hn raw).metric
      univ univ ∅ (fun _ => 0) :=
  Classical.choice (closedNativeGC07 (by norm_num [DoubleCoordinates,Module.finrank_prod])
    (originalTubeMetric x d n hn raw).metric
    (originalTubeMetric x d n hn raw).metric_smooth
    (originalTubeMetric x d n hn raw).metric_symm
    (originalTubeMetric x d n hn raw).metric_pos)

def originalExponentialPair : DG02Data (originalClosedNativeCover x d n hn raw) :=
  Classical.choice (DG02.buildDG02 (originalClosedNativeCover x d n hn raw)
    (originalTubeMetric x d n hn raw).metric_smooth
    (originalTubeMetric x d n hn raw).metric_symm
    (originalTubeMetric x d n hn raw).metric_pos isCompact_univ)

def originalTube : Set (doubleTop x d n hn × doubleTop x d n hn) :=
  nativeTube (originalExponentialPair x d n hn raw)

theorem originalTube_open : IsOpen (originalTube x d n hn raw) :=
  nativeTube_open (originalExponentialPair x d n hn raw)

theorem originalTube_diagonal (p : doubleTop x d n hn) : (p,p) ∈ originalTube x d n hn raw :=
  nativeTube_contains (originalExponentialPair x d n hn raw) ⟨p,mem_univ p⟩

def originalTubeProjectionHomotopy :
    TopCat.Homotopy (tubeFirst (originalTube x d n hn raw))
      (tubeSecond (originalTube x d n hn raw)) :=
  nativeProjectionHomotopy (Y:=doubleTop x d n hn) (I:=DoubleModel)
    (originalExponentialPair x d n hn raw)
    (originalTubeMetric x d n hn raw).metric_smooth
    (originalTubeMetric x d n hn raw).metric_symm
    (originalTubeMetric x d n hn raw).metric_pos

def originalTubePositiveNormalGeometry :
    OriginalNormalFiberGeometry x d n hn (originalTube x d n hn raw) :=
  originalPositiveNormalGeometry x d n hn (originalTube x d n hn raw)
    (originalTube_open x d n hn raw) (originalTube_diagonal x d n hn raw)

theorem originalTube_compact_support (C : CompactSupportIndex (doubleTop x d n hn)) :
    ∃ Z : CompactSupportIndex (TopCat.of (doubleTop x d n hn × doubleTop x d n hn)),
      (fun p : doubleTop x d n hn => (p,p)) '' C.val ⊆ interior Z.val ∧
      Z.val ⊆ originalTube x d n hn raw :=
  compactDiagonalSupport (doubleTop x d n hn) (originalTube x d n hn raw)
    (originalTube_open x d n hn raw) (originalTube_diagonal x d n hn raw) C

#print axioms originalExponentialPair
#print axioms originalTubeProjectionHomotopy
#print axioms originalTubePositiveNormalGeometry
#print axioms originalTube_compact_support
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG03
