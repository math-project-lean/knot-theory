import Tri883ChartIsometry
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


theorem source887_same_O_two_point (hS:S.GeometryConditions)
 (O:Set (Coord 4)) (oO:IsOpen O) (c:Coord 4) (hc:c∈O) :
 ∃A:Set (Coord 4),IsOpen A ∧ c∈A ∧ A⊆O ∧
 ∀u∈A,∀v∈A,
 ambientIntrinsic 𝓘(ℝ,Model 4) g₈ (e '' O) (e u) (e v)=
 ENNReal.ofReal (intrinsicBoxDistance T₈ O u v) := by
 obtain ⟨K,cK,kO,ck⟩:=GC05.compact883_neighborhood O oO c hc
 obtain ⟨r,hr,law⟩:=source868_actual_full_chart_distance x d S p e hS K O cK kO oO
 let A:=interior K ∩ Metric.ball c (r/3)
 refine ⟨A,isOpen_interior.inter Metric.isOpen_ball,⟨ck,Metric.mem_ball_self (by positivity)⟩,
  fun _ h=>kO (interior_subset h.1),?_⟩
 intro u hu v hv
 apply law u (interior_subset hu.1) v
 have h1:dist v c<r/3:=hv.2
 have h2:dist c u<r/3:=by simpa only [Metric.mem_ball,dist_comm] using hu.2
 calc
  dist v u ≤ dist v c+dist c u:=dist_triangle _ _ _
  _ < r:=by linarith
#print axioms source887_same_O_two_point

end KnotHolonomy.ContractRevision20261117.SourceForward0306
