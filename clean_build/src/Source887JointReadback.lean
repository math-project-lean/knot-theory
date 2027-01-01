import Source887TwoPoint
import GC887Nonnegative
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeNormalCoverMetricRegularity
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open GC03 GC04 GC05 GC06 Geometry.GG02 Geometry.Native782
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (p : Completion.Surface d.disk)
local notation "g₈" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
variable (e : Coord 4 ≃L[ℝ] Model 4)
local notation "T₈" => fun q => tensorMatrix (originalTensor x d S p e q)


theorem source887_same_O_two_point_nonnegative (hS:S.GeometryConditions)
 (O:Set (Coord 4)) (oO:IsOpen O) (c:Coord 4) (hc:c∈O) :
 ∃A:Set (Coord 4),IsOpen A ∧ c∈A ∧ A⊆O ∧
 ∀u∈A,∀v∈A,
 (ambientIntrinsic 𝓘(ℝ,Model 4) g₈ (e '' O) (e u) (e v)=
  ENNReal.ofReal (intrinsicBoxDistance T₈ O u v)) ∧
  0 ≤ intrinsicBoxDistance T₈ O u v := by
 obtain ⟨A,oA,cA,ao,eq⟩:=source887_same_O_two_point x d S p e hS O oO c hc
 exact ⟨A,oA,cA,ao,fun u hu v hv=>⟨eq u hu v hv,gc887_intrinsic_nonneg T₈ O u v⟩⟩
#print axioms source887_same_O_two_point_nonnegative
end KnotHolonomy.ContractRevision20261117.SourceForward0306
