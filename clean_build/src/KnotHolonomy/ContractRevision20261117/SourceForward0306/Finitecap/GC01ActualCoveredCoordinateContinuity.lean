import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualFixedTubeCoordinates
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 300000
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel

def actualCoveredParameter (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) : capSmoothNativeSource x d :=
  capLocalNativeParameter x d p (capFullLocalProductCover x d n p a)

/-- The ORIGINAL product cover was already constructed as a ContinuousMap.
Its continuity, including the axis, is used without differentiating there. -/
theorem actualCoveredParameter_continuous (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (p : CapSurface x) :
    Continuous (actualCoveredParameter x d n p) := by
  have hq : Continuous (fun a : CapSmoothFullDomain x d p =>
      (capFullLocalProductCover x d n p a : CapSmoothFullDomain x d p)) :=
    (capFullLocalProductCover x d n p).continuous
  have hp : Continuous (fun a : CapSmoothFullDomain x d p =>
      (capLocalNativeParameter x d p a : capSmoothNativeSource x d)) :=
    (capLocalNativeParameter_smooth x d p).continuous
  exact hp.comp hq

def actualCoveredFixedJacobian (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (p : CapSurface x)
    (a₀ a : CapSmoothFullDomain x d p) : ℝ :=
  actualFixedTubeJacobian x d (actualCoveredParameter x d n p a₀)
    (actualCoveredParameter x d n p a)

/-- Actual fixed-coordinate canonical Jacobian field remains continuous at
every original full chart point, including the zero normal coordinate. -/
theorem actualCoveredFixedJacobian_continuousAt (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (p : CapSurface x)
    (a₀ : CapSmoothFullDomain x d p) :
    ContinuousAt (actualCoveredFixedJacobian x d n p a₀) a₀ :=
  (actualFixedTubeJacobian_continuousAt x d (actualCoveredParameter x d n p a₀)).comp
    (actualCoveredParameter_continuous x d n p).continuousAt

#print axioms actualCoveredParameter_continuous
#print axioms actualCoveredFixedJacobian_continuousAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
