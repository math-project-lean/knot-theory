import P053E29OriginalIncomingPhysicalMetric
import P043IncomingPhysicalMetricProjection
import P043RotationMetricRechartIdentity
import P037IncomingPairedMetric
import P037TwoNativeSourceMetric

/-! Same-Q normalized incoming source metric equals the actual physical
radial quotient metric in both tangent slots, including the branch axis. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingSourceMetric
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037IncomingAuxiliary P037IncomingGeometry P037ActualNative P037OriginalFlat
open P037Hodge P037BandFields P037PairedSourceMetric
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

theorem radial_cap_metric (z : E4) (hz : z∈ballChart.target) (v t : E4) :
    (gq).tensor () z v t=(g).tensor (.inl ()) z v t := by
  letI := CS
  let i : P037IncomingGeometry.ChartIndex := .inl ()
  have hcap (y : E4) (hy : y∈(C i).target) : L ((C i).symm y)=y := by
    change L (capPoint x d (ballChart.symm y))=y
    exact (radialDiffeomorph_cap x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
      (ballChart.symm y)).trans (ballChart.right_inv hy)
  have h := P043RotationMetricRechartIdentity.tensor_of_chart_identity (𝓡 4) C cover g L i hcap z hz v t
  have hq := congrArg (fun T : E4→L[ℝ]E4→L[ℝ]ℝ=>T v t)
    (P043IncomingPhysicalMetricProjection.metric_tensor_read x d n hn S anchor w.B hS z)
  have hr := congrArg (fun T : E4→L[ℝ]E4→L[ℝ]ℝ=>T v t)
    (P043IncomingPhysicalMetricProjection.radial_tensor_read x d n hn S anchor w.B hS z)
  exact hq.trans (hr.trans h)

theorem metric_read (a : incomingCapBall) (z : E4)
    (hz : z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl a))).domain) :
    sourceTensor x d n S hn anchor w hS (.inr (.inl a)) z=(gq).tensor () z := by
  have hz' : z∈(P030ExactHodge.incomingOriginalChart a).source := hz
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro t
  exact (P037IncomingPaired.actual_own_cap_metric x d n S hn anchor w hS a z hz' v t).trans
    (radial_cap_metric x d n S hS hn anchor w z (P037IncomingPaired.ball_mem a z hz') v t).symm


#print axioms metric_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingSourceMetric
