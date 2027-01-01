import MetricDen036
import EntryCharts036
import TopLocal036
import ChartFinite036
import IncomingVolume036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry


open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open P037NativeAtlas P037ActualNative P037OriginalFlat P037IncomingGeometry P037IncomingAuxiliary
open Geometry.GG41Original GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P053 SourcePositiveMetricGram
open Manifold
open scoped Manifold
open P037IncomingShort P037Postings Geometry.GG26CanonicalFibre P036OriginalTargetDensity
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
open P037SameWitness Knot036.Neck
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local notation "c₁" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "μ₁" => P037IncomingMeasure.nativeMeasure x d n hn S hS
local instance : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩

local notation "g₁" => P043IncomingPhysicalMetric.metric x d n hn S anchor B hS
local notation "L" => radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "smoothI" => P037IncomingShort.smoothManifold x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "ic" => fun _ : Unit => (L).toPartialDiffeomorph
local notation "Iρ" => fun (i : Unit) (z : Plane) => density4 ((g₁).tensor i z)

theorem entry_positive : letI := c₁; letI := smoothI
    positive_coords (ic) (Iρ) := by
  letI := c₁
  letI := smoothI
  refine ⟨fun p => ⟨(),mem_univ _⟩,fun i => density4_cont.comp_continuousOn ((g₁).smooth i).continuousOn,
    fun i z hz => density4_pos _ ((g₁).symmetric i z hz) ((g₁).positive i z hz),?_⟩
  intro i j e z hz
  have he : ⇑e = id := funext (fun z => (L).apply_symm_apply z)
  have hid : (ContinuousLinearMap.id ℝ Plane).det = 1 := LinearMap.det_id
  cases i; cases j
  rw [he,fderiv_id,hid,one_mul]
  rfl

theorem entry_volume : letI := c₁
    volume_charts (ic) (Iρ) (μ₁) := by
  letI := c₁
  intro i
  cases i
  have he : ⇑(radialHomeomorph x d).symm = ⇑(L).symm := by
    funext z
    apply (L).injective
    exact ((radialHomeomorph x d).apply_symm_apply z).trans ((L).apply_symm_apply z).symm
  have h := radial_native x d n hn S hS anchor B
  rw [he] at h
  change Measure.map (L).symm (metricVolume ((g₁).tensor ()) univ) = (μ₁).restrict univ
  rwa [Measure.restrict_univ]

#print axioms entry_positive
#print axioms entry_volume
end Knot036.Tail
end
