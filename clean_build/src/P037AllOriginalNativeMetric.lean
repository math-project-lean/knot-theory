import P037AllOriginalNativeAtlas

/-! Actual prescribed metrics on auxiliary finite selections of the SAME
original normalized native chart family. Old selected charts retain exactly
their old metric; extra charts use the actual original D5 and physical tuple.
No metric equality, orientation or Hodge result is an input premise. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Set Function Filter Topology MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037AllNativeMetric
open Geometry.GG02.NormalizedFamily809 Geometry.GG41Original Geometry.GG02 Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapComplement
open SourceActualTwoCapMetricPieces001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

def metricForAtlas (D : GG07Data x d n S hn) (hb : D.charts.beta=B.gamma) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  have hr : ActualSameCapMetricRestrictions x d n S hn B.g D.charts.beta B.gX :=
    Eq.ndrec (motive := fun β => ActualSameCapMetricRestrictions x d n S hn B.g β B.gX)
      B.restrictions hb.symm
  exact GG08Data.ofSameWitness x d n S hn hS anchor B.g B.sigma B.nu B.W B.V B.physical
    D B.gX hr

#print axioms metricForAtlas

def metric (j k : Normalized809Index x d n S) :=
  metricForAtlas x d n S hn anchor B hS
    (atlas x d n S hn anchor B j k) B.same_beta

#print axioms metric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037AllNativeMetric
