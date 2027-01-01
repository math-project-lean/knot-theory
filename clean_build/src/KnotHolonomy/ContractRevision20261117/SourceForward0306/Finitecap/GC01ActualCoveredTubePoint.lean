import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualNativeTransitionFreeze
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
open SourceCapNativeTubeDiffeomorph SourceCapNativeChartSmoothTransition

/-- The actual two full-chart descriptions have exactly the same image in
the original ball, not merely an orientation-compatible abstract image. -/
theorem actualNativeTransition_coveredTube_eq (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p q : CapSurface x) (a : CapFullChartDomain x d p)
    (ha : a ∈ (capNativeChartTransition x d n hn p q).source) :
    capLocalNativeTube x d q (capFullLocalProductCover x d n q
      (capNativeChartTransition x d n hn p q a)) =
    capLocalNativeTube x d p (capFullLocalProductCover x d n p a) := by
  rw [← capBranchedProjection_chart x d n q,
    ← capBranchedProjection_chart x d n p,
    capNativeChartTransition_chart x d n hn p q a ha]

/-- Actual GLOBAL native tube injectivity identifies the covered pair itself.
This is the calibration evaluation point (u,q_n(v)); no axis derivative is used. -/
theorem actualNativeTransition_coveredParameter_eq (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p q : CapSurface x) (a : CapFullChartDomain x d p)
    (ha : a ∈ (capNativeChartTransition x d n hn p q).source) :
    capLocalNativeParameter x d q (capFullLocalProductCover x d n q
      (capNativeChartTransition x d n hn p q a)) =
    capLocalNativeParameter x d p (capFullLocalProductCover x d n p a) := by
  apply (capNativeTubeDiffeomorph x d).injective
  apply Subtype.ext
  exact actualNativeTransition_coveredTube_eq x d n hn p q a ha

theorem actualNativeTransition_coveredPair_eq (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p q : CapSurface x) (a : CapFullChartDomain x d p)
    (ha : a ∈ (capNativeChartTransition x d n hn p q).source) :
    ((capFullLocalProductCover x d n q
      (capNativeChartTransition x d n hn p q a)).1.val,
     (capFullLocalProductCover x d n q
      (capNativeChartTransition x d n hn p q a)).2.val) =
    ((capFullLocalProductCover x d n p a).1.val,
      (capFullLocalProductCover x d n p a).2.val) :=
  congrArg Subtype.val (actualNativeTransition_coveredParameter_eq x d n hn p q a ha)

#print axioms actualNativeTransition_coveredTube_eq
#print axioms actualNativeTransition_coveredParameter_eq
#print axioms actualNativeTransition_coveredPair_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
