import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ConnectedSeedTransport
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
local instance maxSeedCompGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance maxSeedCompGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance maxSeedCompGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance maxSeedCompGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open GG13StrictEndLocation
variable {p : Completion.Surface d.disk}
def seedComponent (A : OriginalColumnSeed x d S hS hAb p) := connectedComponentIn (seedRegion x d S hS hAb A) A.seed
theorem seedRegion_open (A : OriginalColumnSeed x d S hS hAb p) : IsOpen (seedRegion x d S hS hAb A) :=
  ((actualNativeCoordinateDomain_open x d S p A.U A.op A.z A.zin A.off A.out).inter (fixedNativeBox_isOpen _ _)).inter (actualStrictTail_open S p)
theorem seed_component_in (A : OriginalColumnSeed x d S hS hAb p) : seedComponent x d S hS hAb A ⊆ seedRegion x d S hS hAb A :=
  connectedComponentIn_subset _ _
include hPositive D20 in
theorem full_frame_independent_of_seed_on_component (A : OriginalColumnSeed x d S hS hAb p)
    (b : Model 4) (hb : b∈seedComponent x d S hS hAb A) :
    ∀ y∈seedBox x d S hS hAb A, ∀ l, originalCol x d S hS hAb anchor A l y =
      originalCol x d S hS hAb anchor (moveSeed x d S hS hAb A b ((seed_component_in x d S hS hAb A hb).1.2)) l y := by
  have ha : A.seed∈seedRegion x d S hS hAb A := by
    by_contra h; have empty := connectedComponentIn_eq_empty h; exact (show b∉(∅ : Set (Model 4)) from fun t=>t) (empty ▸ hb)
  exact genuine_connected_seed_transport x d S hS hAb hPositive anchor D20 A _ ((seedRegion_open x d S hS hAb A).connectedComponentIn)
    (isPreconnected_connectedComponentIn) (seed_component_in x d S hS hAb A) (mem_connectedComponentIn ha) b hb
#print axioms full_frame_independent_of_seed_on_component
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
