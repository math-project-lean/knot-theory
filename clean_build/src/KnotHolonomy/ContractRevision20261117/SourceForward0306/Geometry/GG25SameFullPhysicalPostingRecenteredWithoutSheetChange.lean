import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25RecenterTrueFullAndPuncturedNormalPosting
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25OpenNormalizedFrameAtEachRealDivisor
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
local instance literalRestrictedPostGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance literalRestrictedPostGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance literalRestrictedPostGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance literalRestrictedPostGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism
variable [NeZero n] {p : Completion.Surface d.disk} {a b : axisPlane}
def restrictionOfOriginalFullPosting (X : FullClockedPosting x d n (NeZero.pos n) S p a) {s : ℝ} (sp : 0<s)
    (ball : Metric.ball b s ⊆ Metric.ball a X.r) (le : s≤X.r) :
    FullClockedPosting x d n (NeZero.pos n) S p b := by
  let bR := ball.trans (Metric.ball_subset_ball X.le)
  let lR := le.trans X.le
  let i := recenterPunct bR lR
  let post := fun q : punctBox (a:=b) (R:=s)=>(X.H (i q)).val
  have em : _root_.Topology.IsOpenEmbedding post :=
    X.isOpen_range.isOpenEmbedding_subtypeVal.comp (X.H.isOpenEmbedding.comp (recenterPunct_isOpenEmbedding bR lR))
  let H := em.isEmbedding.toHomeomorph
  let F := X.F.comp ⟨recenterFull ball le,recenterFull_cont ball le⟩
  let L := X.lift.comp ⟨i,(recenterPunct_isOpenEmbedding bR lR).continuous⟩
  refine ⟨s,sp,range post,em.isOpen_range,H,L,?_,?_,?_,?_,s,sp,le_refl _,F,?_,?_,?_⟩
  · exact fun q=>X.lift_read (i q)
  · exact fun q=>X.off_axis (i q)
  · intro q; exact X.regular (i q)
  · intro q; exact X.clock (i q)
  · intro q; exact X.agrees (recenterPunct ball le q)
  · exact fun q=>X.physical (recenterFull ball le q)
  · exact fun q=>X.branch (recenterFull ball le q)
#print axioms restrictionOfOriginalFullPosting
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
