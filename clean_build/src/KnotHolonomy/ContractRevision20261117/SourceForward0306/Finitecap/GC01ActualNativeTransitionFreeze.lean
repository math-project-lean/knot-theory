import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualTubeFrameTransition
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 200000
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier
open SourceActualCapNormalCharts SourceActualCapLocalNativeTube SourceCapNativeTubeDiffeomorph
open SourceActualCapNativeCoverTransition SourceCapFullDiskSmoothTransition
open SourceCapNativeChartSmoothTransition SourceCapHalfspaceModel

/-- SAME actual nonlinear full chart transition, on a neighborhood of every
point of its original overlap, is the base identity and one constant original
deck rotation. This includes the zero normal coordinate, without d pi there. -/
theorem actualNativeTransition_eventually_constant_rotation (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p q : CapSurface x) (a : CapFullChartDomain x d p)
    (ha : a ∈ (capNativeChartTransition x d n hn p q).source) :
    (fun b : CapFullChartDomain x d p =>
      ((capNativeChartTransition x d n hn p q b).1.val,
        (capNativeChartTransition x d n hn p q b).2.val)) =ᶠ[𝓝 a]
    (fun b : CapFullChartDomain x d p =>
      (b.1.val,nativeNormalRotation
        (capTransitionPhaseExtended x d n hn p q a.1.val) b.2.val)) := by
  have hu := capNativeChartTransition_overlap x d n hn p q a ha
  have hc : Continuous (fun b : CapFullChartDomain x d p => b.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have he := hc.continuousAt.eventually
    (capTransitionPhaseExtended_eventually_eq x d n hn p q a.1.val hu)
  filter_upwards [(capNativeChartTransition x d n hn p q).open_source.mem_nhds ha,he]
    with b hb hphase
  rw [capNativeChartTransition_raw x d n hn p q b hb]
  change (b.1.val,nativeNormalRotation
    (capTransitionPhaseExtended x d n hn p q b.1.val) b.2.val) = _
  rw [hphase]

/-- Actual unit-modulus certificate for precisely that local rotation. -/
theorem actualNativeTransition_phase_norm (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p q : CapSurface x) (a : CapFullChartDomain x d p)
    (ha : a ∈ (capNativeChartTransition x d n hn p q).source) :
    ‖capTransitionPhaseExtended x d n hn p q a.1.val‖ = 1 :=
  capTransitionPhaseExtended_norm x d n hn p q a.1.val
    (capNativeChartTransition_overlap x d n hn p q a ha)

#print axioms actualNativeTransition_eventually_constant_rotation
#print axioms actualNativeTransition_phase_norm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
