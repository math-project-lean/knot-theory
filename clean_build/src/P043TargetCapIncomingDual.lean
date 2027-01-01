import P043TargetCapIncomingParts
/-! Preserved helper module: P043RotationIncomingTargetSelfDual. -/
section P043N04CapTargetAssemblyPart2


/-! Actual incoming target self-duality in the same-Q normalized SOURCE.
The old cap chart and the physical quotient radial chart agree on the
entire ball, including the ramification axis. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingTargetSelfDual
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037IncomingAuxiliary P037IncomingGeometry P037ActualNative P037OriginalFlat
open P037Hodge P037BandFields P037PairedSourceMetric P043RotationIncomingTargetSource
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hn : 0<n) (anchor : Circle) (w : P037SameWitness.Paired x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "CS" => P037IncomingShort.chartedSpace x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "C" => incomingMatchedCharts x d S anchor hn w.B
local notation "cover" => P037IncomingShort.charts_cover x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "L" => radialDiffeomorph x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "g" => P037IncomingMetric.nativeMetric x d n hn S anchor w.B hS
local notation "gq" => P043IncomingPhysicalMetric.metric x d n hn S anchor w.B hS

open P043RotationIncomingSourceMetric

variable (hAb : EndpointIndexContracts.AbelianBoundary S) (D26 : GG26Data x d S hS hAb anchor)
  (delta mu : ℝ)
local notation "Chan" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu
local notation "V" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor

theorem two_selfDual (s : (Chan).TargetCore) (a : incomingCapBall) (z : E4)
    (hz : z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl a))).domain) :
    calibratedHodge nativeBasis (sourceTensor x d n S hn anchor w hS (.inr (.inl a)) z) 1
      (two n x d S hS hAb anchor hn w D26 delta mu s a z)=
      two n x d S hS hAb anchor hn w D26 delta mu s a z := by
  rw [metric_read x d n S hS hn anchor w a z hz]
  have hs := s.2.property () z (mem_univ z)
  change P039CalibratedHodge.starOperator nativeBasis V ((gq).tensor () z)
      (s.2.val.val () z)=s.2.val.val () z at hs
  have hs :=
    (P039CalibratedHodge.starOperator_actual nativeBasis V ((gq).tensor () z)
      (s.2.val.val () z)).symm.trans hs
  have hr : two n x d S hS hAb anchor hn w D26 delta mu s a z=
      (initialFrame S hS hAb anchor).symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
        (s.2.val.val () z) := by
    apply ContinuousAlternatingMap.ext
    intro v
    exact two_all_slots n x d S hS hAb anchor hn w D26 delta mu s a z v
  have hpost := P043RotationHodgePostcompose.selfDual
    (E := E4) (W := AdjointModel)
    nativeBasis ((gq).tensor () z) 1
    (initialFrame S hS hAb anchor).symm.toContinuousLinearEquiv.toContinuousLinearMap
    (s.2.val.val () z) hs
  exact (congrArg (fun T : E4 [⋀^Fin 2]→L[ℝ]AdjointModel =>
    calibratedHodge nativeBasis ((gq).tensor () z) 1 T) hr).trans
    (hpost.trans hr.symm)

#print axioms two_selfDual
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingTargetSelfDual

end
end P043N04CapTargetAssemblyPart2

