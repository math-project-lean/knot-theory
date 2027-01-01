import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25SignedFullFrameBallEquality
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25PhysicalSeedFactory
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
local instance puncSeedGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance puncSeedGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance puncSeedGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance puncSeedGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open GG13StrictEndLocation
def MatchesOriginalAtSeed {p : Completion.Surface d.disk} (A : OriginalColumnSeed x d S hS hAb p) : Prop :=
  ∃ r : ℝ, 0<r ∧ Metric.ball A.seed r ⊆ actualNativeCoordinateDomain x d S p A.U A.z A.zin A.off A.out ∧
    ∀ l, EqOn (actualNativeCoordinateColumn x d S hS hAb anchor p A.U A.z A.zin A.off A.out l)
      (originalCol x d S hS hAb anchor A l) (Metric.ball A.seed r)
include hPositive D20 in
theorem actual_seed_global_readback {p : Completion.Surface d.disk} (A : OriginalColumnSeed x d S hS hAb p)
    (az : A.seed=A.z) (hs : A.seed∈actualStrictTail S p) : MatchesOriginalAtSeed x d S hS hAb anchor A := by
  let D := actualNativeCoordinateDomain x d S p A.U A.z A.zin A.off A.out
  have od : IsOpen D := actualNativeCoordinateDomain_open x d S p A.U A.op A.z A.zin A.off A.out
  have sd : A.seed∈D := az ▸ actualNativeCoordinateDomain_center x d S p A.U A.z A.zin A.off A.out
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp ((od.inter (fixedNativeBox_isOpen A.c _)).inter (actualStrictTail_open S p)) A.seed ⟨⟨sd,A.within⟩,hs⟩
  refine ⟨r,hr,fun _ hy => (sub hy).1.1,?_⟩; intro l
  exact actualCanonicalFullBoxColumn_matches_global x d S hS hAb hPositive anchor D20 p A.U A.op A.z A.zin A.off A.out A.c A.strict A.seed A.within
    _ Metric.isOpen_ball (convex_ball _ _).isPreconnected (fun _ hy => (sub hy).1.1) (fun _ hy => (sub hy).1.2)
    (fun y hy => actualStrictTail_coverPoint_time S p ⟨y,A.off (sub hy).1.1.1⟩ (sub hy).2) (Metric.mem_ball_self hr) l
#print axioms actual_seed_global_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
