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
local instance registeredFullChartGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance registeredFullChartGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance registeredFullChartGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance registeredFullChartGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism
variable [NeZero n]
structure TruePhysicalFrameChart where
  p : Completion.Surface d.disk
  a : axisPlane
  strict : a.val∈actualStrictTail S p
  X : FullClockedPosting x d n (NeZero.pos n) S p a
  A : ChartFrameDatum x d S hS hAb anchor p a strict X
  embedding : _root_.Topology.IsOpenEmbedding (X.F ∘ boxIncl (a:=a) A.le)
  outbound : uniformizingMap S.completion n (S.atlas.charts p).chart a.val∈actualEndOpen S.completion true
def restrictPhysicalDatum {p : Completion.Surface d.disk} {a : axisPlane} {ha : a.val∈actualStrictTail S p}
    {X : FullClockedPosting x d n (NeZero.pos n) S p a} (A : ChartFrameDatum x d S hS hAb anchor p a ha X)
    {r : ℝ} (hr : 0<r) (le : r≤A.r) : ChartFrameDatum x d S hS hAb anchor p a ha X where
  r := r
  hr := hr
  le := le.trans A.le
  inside q := A.inside (boxIncl le q)
  seedIso := A.seedIso
  bracket := A.bracket
  physical q v := A.physical (punctResize le q) v
variable (T : TruePhysicalFrameChart x d S hS hAb anchor)
def registeredFilled := T.X.F ∘ boxIncl (a:=T.a) T.A.le
def registeredCenter := registeredFilled x d S hS hAb anchor T (boxCenter T.a T.A.hr)
def registeredFrameAtCenter := fullRealPostingFrame x d S hS hAb anchor T.A (boxCenter T.a T.A.hr)
include hPositive D20 in
theorem original_divisor_covered_by_registered_frame (z : ActualOutgoingFilledSeam x d n)
    (branch : z.val.2∈range (capBranchInclusion x d n)) :
    ∃ T : TruePhysicalFrameChart x d S hS hAb anchor,registeredCenter x d S hS hAb anchor T=z := by
  obtain ⟨p,a,ha,X,A,r,hr,le,op,e,out⟩ := original_branch_full_signed_open_frame_chart x d S hS hAb hPositive anchor D20 z branch
  let B := restrictPhysicalDatum x d S hS hAb anchor A hr le
  exact ⟨⟨p,a,ha,X,B,op,out⟩,e⟩
#print axioms original_divisor_covered_by_registered_frame
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
