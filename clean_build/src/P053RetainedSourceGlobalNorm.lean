import P053RetainedSourceRawBounds
import P053E29RetainedI13
import P053RetainedNativeMeasure
import P053NativeChartMeasure
import P053RawChartGlobalNorm

/-! Exact retained stage norm in the original global physical completion.
The local form contains its one chart-order factor. Its density argument
is the raw metric Gram, whereas the Euclidean I06 map uses the normalized
square-root density. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
open Set Function MeasureTheory
open scoped Topology ContDiff ENNReal BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P002I02
open NativeFiniteJets NativeSobolevCompletion P038.Cutoffs
namespace P053.RetainedSourceLocalized
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) [T2Space (Completion.Ambient d)]
attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace

 theorem physicalInsertion_global_norm (i : (originalNativeAtlas S).Chart)
    (K : Set (NativeE 4)) (hK : IsCompact K) (hKU : K ⊆ (originalNativeAtlas S).domain i)
    (c : NativeCutoff (originalNativeAtlas S) i K) (m : ℕ) (a : Stage S i K) :
    ‖physicalInsertion S hS i K c m a‖ =
      ‖coreInsertion (E29RetainedI13.orderedForm S hS 1 m) a.val‖ := by
  letI := originalFullMeasure_finiteOnCompacts S hS
  exact RawChartGlobalNorm.physicalInsertion_global_norm (originalNativeAdjoint S)
    (RetainedPacket.ordered S 1) (originalNativeAtlas_lift_complete S)
    (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS) (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) m (originalFullMeasure S) i K hK hKU
    c.value (I06956.metricDensity (originalNativeMetric S hS) i)
    c.smooth.continuous (sourceCutoff_compact S c)
    (c.support_subset.trans c.carrier_subset) (fun z => (c.range z).1)
    (fun z hz => c.one z (c.contains hz))
    (I06956.metricDensity_smooth (originalNativeMetric S hS) i).continuousOn
    (I06956.metricDensity_positive (originalNativeMetric S hS) i)
    (RetainedMeasure.originalNativeChart_measure S hS i) a

#print axioms physicalInsertion_global_norm
end P053.RetainedSourceLocalized
