import P053RetainedSourceMatrices
import GeometryChartBoundsTransfer
/-! Actual retained full-axis packet construction. Original native compact
stages and genuine self-duality are retained, with all raw packet laws
constructed from the literal original geometry. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P002I02
open NativeCompactTestStages NativeFiniteJets NativeEuclideanL2 NativeCompactMultipliers NativeSobolevCompletion
open P038Geometry P038.Cutoffs
namespace P053.RetainedSourceLocalized
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) [T2Space (Completion.Ambient d)]
variable (i : (originalNativeAtlas S).Chart) (K : Set (NativeE 4)) (hK : IsCompact K) (hKU : K ⊆ (originalNativeAtlas S).domain i)
  (c : NativeCutoff (originalNativeAtlas S) i K) (m : ℕ)
local notation "J" => physicalInsertion S hS i K c m
local notation "T" => rawChart S hS i K hK hKU m
local notation "Rm" => matrix S hS i
local notation "Sm" => inverseMatrix S hS i
local notation "hRm" => matrix_smooth S hS i
local notation "hSm" => inverseMatrix_smooth S hS i

/-- Raw actual finite-jet completion comparison, before physical frame multiplication. -/
theorem raw_two_sided : ∃ Fwd Rev : ℝ, 0 < Fwd ∧ 0 < Rev ∧
    ∀ s : Stage S i K,
      ‖T s‖ ≤ Fwd * ‖J s‖ ∧ ‖J s‖ ≤ Rev * ‖T s‖ :=
  P038.RawChartNorms.core_two_sided (originalNativeAdjoint S) (originalNativeConnection S hS) (originalNativeConnection_colour_smooth S hS) (originalNativeConnection_tangent_smooth S hS) (originalNativeMetric S hS)
    i 1 12 m (RetainedPacket.ordered S 1) K hK hKU (fixedCoordinates S hS i)
    c.value ((I06956.metricDensity (originalNativeMetric S hS)) i) c.smooth.continuous (sourceCutoff_compact S c)
    (c.support_subset.trans c.carrier_subset) (fun z => (c.range z).1) ((fun j => (I06956.metricDensity_smooth (originalNativeMetric S hS) j).continuousOn) i) ((I06956.metricDensity_positive (originalNativeMetric S hS)) i)
    (fun z hz => c.one z (c.contains hz))

#print axioms raw_two_sided
end P053.RetainedSourceLocalized
