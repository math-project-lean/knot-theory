import P053RetainedSourcePhysicalFrames
import P053RetainedOrderedPackets
import GeometryChartMatrixTransport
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
def fixedCoordinates (i : ((originalNativeAtlas S)).Chart) : NativeOrdered 4 1 ((OriginalNativeColour S) i) ≃L[ℝ] NativeE 12 :=
  actualSourceFrame (originalNativeMetric S hS) (originalNativeAdjoint S) i 0

abbrev Stage (i : ((originalNativeAtlas S)).Chart) (K : Set (NativeE 4)) := P038.RawChartCore.Stage (RetainedPacket.ordered S 1) i K

theorem sourceCutoff_compact {i : ((originalNativeAtlas S)).Chart} {K : Set (NativeE 4)}
    (c : NativeCutoff (originalNativeAtlas S) i K) : HasCompactSupport c.value :=
  HasCompactSupport.intro c.compact_carrier (fun z hz =>
    P038.Cutoffs.cutoff_zero_of_out c.support_subset hz)

/-- The original I03 finite native source insertion, at this actual chart and
actual compact weight. The closed support stage inherits this completion's norm. -/
def physicalInsertion (i : ((originalNativeAtlas S)).Chart) (K : Set (NativeE 4)) (c : NativeCutoff (originalNativeAtlas S) i K) (m : ℕ) :=
  P038.RawChartNorms.physicalInsertion (originalNativeAdjoint S) (originalNativeConnection S hS) (originalNativeConnection_colour_smooth S hS) (originalNativeConnection_tangent_smooth S hS) (originalNativeMetric S hS) i 1 m (RetainedPacket.ordered S 1) K c.value ((I06956.metricDensity (originalNativeMetric S hS)) i)
    c.smooth.continuous (sourceCutoff_compact S c)
    (c.support_subset.trans c.carrier_subset) (fun z => (c.range z).1) ((fun j => (I06956.metricDensity_smooth (originalNativeMetric S hS) j).continuousOn) i) ((I06956.metricDensity_positive (originalNativeMetric S hS)) i)

def rawChart (i : ((originalNativeAtlas S)).Chart) (K : Set (NativeE 4)) (hK : IsCompact K)
    (hKU : K ⊆ ((originalNativeAtlas S)).domain i) (m : ℕ) : Stage S i K →ₗ[ℝ]
      SchwartzGraphCompletion 4 12 m :=
  P038.RawChartCore.graph (RetainedPacket.ordered S 1) i K hK hKU
    (fixedCoordinates S hS i) m

/-- Same physical half-density and genuine source frame, relative to a fixed
coordinate identification used only to build the original Schwartz insertion. -/
def matrix (i : ((originalNativeAtlas S)).Chart) (z : (NativeE 4)) : NativeE 12 →L[ℝ] NativeE 12 :=
  (RetainedFrame.originalPhysicalSource S hS i z).comp
    (fixedCoordinates S hS i).symm.toContinuousLinearMap

def inverseMatrix (i : ((originalNativeAtlas S)).Chart) (z : (NativeE 4)) : NativeE 12 →L[ℝ] NativeE 12 :=
  (fixedCoordinates S hS i).toContinuousLinearMap.comp
    (RetainedFrame.originalPhysicalSourceInverse S hS i z)

theorem matrix_smooth (i : ((originalNativeAtlas S)).Chart) :
    ContDiffOn ℝ ∞ (matrix S hS i) (((originalNativeAtlas S)).domain i) :=
  (RetainedFrame.originalPhysicalSource_smooth S hS i).clm_comp contDiffOn_const

theorem inverseMatrix_smooth (i : ((originalNativeAtlas S)).Chart) :
    ContDiffOn ℝ ∞ (inverseMatrix S hS i) (((originalNativeAtlas S)).domain i) :=
  contDiffOn_const.clm_comp
    (RetainedFrame.originalPhysicalSourceInverse_smooth S hS i)

theorem matrix_inverse (i : ((originalNativeAtlas S)).Chart) (z : (NativeE 4)) (hz : z ∈ ((originalNativeAtlas S)).domain i) (v : NativeE 12) :
    inverseMatrix S hS i z
      (matrix S hS i z v) = v := by
  change fixedCoordinates S hS i
    (RetainedFrame.originalPhysicalSourceInverse S hS i z
      (RetainedFrame.originalPhysicalSource S hS i z
        ((fixedCoordinates S hS i).symm v))) = v
  rw [RetainedFrame.originalPhysicalSource_inverse_source S hS i z hz]
  exact ContinuousLinearEquiv.apply_symm_apply _ _



#print axioms physicalInsertion
#print axioms matrix_inverse
end P053.RetainedSourceLocalized
