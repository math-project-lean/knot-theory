import P040DG03ActualTube
import P040ClosedXReceiver

universe uRaw36

/-! The original closed X with its actual GP02 quotient atlas and the
same Raw: GC02 metric, GC07 closed cover, and actual DG02 tangent tube. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8000
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110 SourceEndpointContracts
open SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open GC02 DG01 DG01.RationalCap DG07 P040DG03
attribute [local instance] GP031045V2.quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "XX" => ActualTwoCapAttachment x d raw.completion
local notation "I4" => 𝓘(ℝ,E4)

abbrev originalXTop : TopCat.{0} := TopCat.of XX
local instance : ChartedSpace E4 XX := (actualGP02 x d n raw).ordinaryCharts
local instance : IsManifold I4 ∞ XX := (actualGP02 x d n raw).ordinaryManifold
local instance : T2Space XX := (actualGP02 x d n raw).hausdorff
local instance : SecondCountableTopology XX := (actualGP02 x d n raw).secondCountable
local instance : CompactSpace XX := (actualGP02 x d n raw).compact

def originalXMetric : GC02Data (M:=XX) (B:=XX) I4 I4 none raw :=
  buildGC02 I4 I4 (Or.inr (by simp [E4])) none raw

theorem originalXMetric_retains_raw : (originalXMetric x d n raw).retainedPhysical = raw :=
  (originalXMetric x d n raw).physical_unchanged

def originalXClosedNativeCover : GC07Data I4 4 (originalXMetric x d n raw).metric
    univ univ ∅ (fun _ => 0) :=
  Classical.choice (closedNativeGC07 (by simp [E4])
    (originalXMetric x d n raw).metric (originalXMetric x d n raw).metric_smooth
    (originalXMetric x d n raw).metric_symm (originalXMetric x d n raw).metric_pos)

def originalXExponentialPair : DG02Data (originalXClosedNativeCover x d n raw) :=
  Classical.choice (DG02.buildDG02 (originalXClosedNativeCover x d n raw)
    (originalXMetric x d n raw).metric_smooth (originalXMetric x d n raw).metric_symm
    (originalXMetric x d n raw).metric_pos isCompact_univ)

def originalXTube : Set (originalXTop x d n raw × originalXTop x d n raw) :=
  nativeTube (originalXExponentialPair x d n raw)

theorem originalXTube_open : IsOpen (originalXTube x d n raw) :=
  nativeTube_open (originalXExponentialPair x d n raw)

theorem originalXTube_diagonal (p : originalXTop x d n raw) : (p,p) ∈ originalXTube x d n raw :=
  nativeTube_contains (originalXExponentialPair x d n raw) ⟨p,mem_univ p⟩

def originalXTubeProjectionHomotopy :
    TopCat.Homotopy (tubeFirst (originalXTube x d n raw)) (tubeSecond (originalXTube x d n raw)) :=
  nativeProjectionHomotopy (Y:=originalXTop x d n raw) (I:=I4)
    (originalXExponentialPair x d n raw) (originalXMetric x d n raw).metric_smooth
    (originalXMetric x d n raw).metric_symm (originalXMetric x d n raw).metric_pos

#print axioms originalXMetric_retains_raw
#print axioms originalXExponentialPair
#print axioms originalXTubeProjectionHomotopy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
