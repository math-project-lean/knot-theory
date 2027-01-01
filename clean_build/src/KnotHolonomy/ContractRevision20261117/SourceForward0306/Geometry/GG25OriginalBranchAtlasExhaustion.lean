import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25UnconditionalIndependentSeedWindows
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
local instance realCenterCoverGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance realCenterCoverGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance realCenterCoverGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance realCenterCoverGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism
theorem true_outgoing_axis_centres_cover_every_branch (z : ActualOutgoingFilledSeam x d n)
    (branch : z.val.2∈range (capBranchInclusion x d n)) :
    ∃ (p : Completion.Surface d.disk) (a : axisPlane),
    a.val∈actualStrictTail S p ∧ uniformizingMap S.completion n (S.atlas.charts p).chart a.val =
      (actualOutgoingFilledOriginal x d S.completion n z).val ∧
      uniformizingMap S.completion n (S.atlas.charts p).chart a.val∈actualEndOpen S.completion true ∧
      (S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion true z.val.1 := by
  let y := (actualOutgoingFilledOriginal x d S.completion n z).val
  obtain ⟨p,hp⟩ := (actualOutgoingFilledOriginal_axis_iff x d S.completion n z).mpr branch
  let C := (S.atlas.charts p).chart
  have hp' : Completion.surfaceMap d.disk p=y := hp
  have ht : y∈C.chart.target := hp' ▸ S.atlas.covers_surface p
  let v := C.chart.symm y
  have vs : v∈C.chart.source := C.chart.map_target ht
  have vy : C.chart v=y := C.chart.right_inv ht
  have zero : normalProjection v=0 := (normalProjection_eq_zero_iff v).mpr ((C.surface_iff v vs).mp (vy ▸ ⟨p,hp⟩))
  let a : axisPlane := ⟨v,zero⟩
  have nf := normalUniformizingCoordinates_eq_self_of_axis n v zero
  have uv : uniformizingMap S.completion n C a.val=y := by change C.chart (normalUniformizingCoordinates n v)=y; rw [nf,vy]
  have tv : 1<actualAttachedTime d.disk y := by
    change 1 < actualAttachedTime d.disk (openEndMap (d:=d.disk) true (z.val.1.1,capAttachmentShift x d z.val.1.2))
    rw [actualAttachedTime_openEnd_all]; change 1<2+z.val.1.2.val; linarith [z.val.1.2.property.1]
  have vs' : a.val∈uniformizingSource S.completion n C := by change normalUniformizingCoordinates n v∈C.chart.source; rwa [nf]
  have out : y∈actualEndOpen S.completion true := (actualEndDiffeomorph S.completion true (z.val.1.1,capAttachmentShift x d z.val.1.2)).property
  exact ⟨p,a,⟨vs',uv ▸ tv⟩,uv,uv ▸ out,vy⟩
#print axioms true_outgoing_axis_centres_cover_every_branch
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
