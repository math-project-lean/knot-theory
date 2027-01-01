import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualCrossChartFrameGram
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG22 GG24 GG01 GG13CoverNative
universe u


open GG13 GG14
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk)
local notation "N" => normalUniformizingCoordinates n
set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
local notation "m(" p ")" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
open MeasureTheory
open GG26CanonicalFibre KnotHolonomy.FullContracts20261013.ASDNormalConventions
variable (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)
variable {a : axisPlane} {r : ℝ} (f : C(axisBox a r,Model 4)) (post : axisBoxPosting x d S p₁ p₂ f)




open GG21AdjointConjugation
local instance factoryGramNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance factoryGramNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance factoryOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance factoryOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
def outgoing_seed_domain (p : Completion.Surface d.disk) :=
  OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart ∩
    (uniformizingMap S.completion n (S.atlas.charts p).chart) ⁻¹' (actualEndOpen S.completion true)
theorem outgoing_seed_domain_open (p : Completion.Surface d.disk) : IsOpen (outgoing_seed_domain x d S p) := by
  apply ContinuousOn.isOpen_inter_preimage _ (S.atlas.charts p).offAxis_open (actualEndOpen S.completion true).isOpen
  apply continuousOn_of_forall_continuousAt; intro y hy
  exact (((S.atlas.charts p).chart.chart.continuousOn.continuousAt ((S.atlas.charts p).chart.chart.open_source.mem_nhds hy.1)).comp
    (normalUniformizingCoordinates_continuous n).continuousAt)
def seeded_original_chart (p : Completion.Surface d.disk) (c : Model 4) (hc : c∈actualStrictTail S p)
    (y : Model 4) (hy : y∈outgoing_seed_domain x d S p) (fy : y∈fixedNativeBox c (actualFlatMetricRadius S hS hAb p c hc)) :
    OriginalColumnSeed x d S hS hAb p :=
  ⟨outgoing_seed_domain x d S p,outgoing_seed_domain_open x d S p,y,hy,fun _ h=>h.1,fun z=>z.property.2,c,hc,y,fy⟩
#print axioms seeded_original_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
