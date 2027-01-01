import DG10R992GenericData
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R992
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01
open DG10R986 DG10R987 DG10R991
open KnotHolonomy.Dots.SharedGeometry

abbrev IC := modelWithCornersEuclideanHalfSpace 4

abbrev Schedule
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f0 g:C(Sphere2,ActualCapInterior x d n hn)) (N:ℕ) :=
 letI := capFilledChartedSpace x d n hn
 GenericSchedule (fun a:ActualCapInterior x d n hn=>a.val)
   (extChartAt IC) (actualBoundary x d n hn)
   (fun f:C(Sphere2,ActualCapInterior x d n hn)=>ContMDiff (𝓡 2) IC ∞ (fun a=>(f a).val)) f0 g N

abbrev CoreRegular
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 {f0 g:C(Sphere2,ActualCapInterior x d n hn)} {N:ℕ}
 (D:Schedule x d n hn f0 g N) (f:C(Sphere2,ActualCapInterior x d n hn)) (i:Fin N) :=
 GenericCoreRegular D f i

abbrev State
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 {f0 g:C(Sphere2,ActualCapInterior x d n hn)} {N:ℕ}
 (D:Schedule x d n hn f0 g N) (k:ℕ) := GenericState D k

abbrev initialState
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 {f0 g:C(Sphere2,ActualCapInterior x d n hn)} {N:ℕ}
 (D:Schedule x d n hn f0 g N) : State x d n hn D 0 := genericInitialState D
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R992
