import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualFullRankThreeSignedParallelFrame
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
local instance postingContinuityGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance postingContinuityGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance postingContinuityGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance postingContinuityGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism


open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeDiskPositiveLift SourceCapLocalNativeLift GG15Transport




theorem true_normal_puncture_dense {a : axisPlane} {r : ℝ} : DenseRange (incDiskBox (a:=a) (R:=r)) := by
  have od : IsOpen {z : E2 | ‖z‖<r} := isOpen_lt continuous_norm continuous_const
  have hd : Dense {v : fullDisk r | v.val≠0} := (dense_compl_singleton (0:E2)).preimage od.isOpenEmbedding_subtypeVal.isOpenMap
  have h := (dense_univ : Dense (univ : Set (Metric.ball a r))).prod hd
  have eq : range (incDiskBox (a:=a) (R:=r))=(univ : Set (Metric.ball a r)) ×ˢ {v : fullDisk r | v.val≠0} := by
    ext q; constructor
    · rintro ⟨u,rfl⟩; exact ⟨trivial,u.2.property.1⟩
    · rintro ⟨_,u⟩; exact ⟨(q.1,⟨q.2.val,u,q.2.property⟩),rfl⟩
  intro x; rw [eq]; exact h x
variable [NeZero n] {p : Completion.Surface d.disk} {a : axisPlane} {ht : a.val∈actualStrictTail S p}
  {M : FullClockedPosting x d n (NeZero.pos n) S p a} (A : ChartFrameDatum x d S hS hAb anchor p a ht M)
theorem true_full_boxPost_cont {b : axisPlane} {r : ℝ} : Continuous (boxPost (a:=b) (R:=r)) :=
  (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).add (normalInclusion.continuous.comp (continuous_subtype_val.comp continuous_snd))
theorem fullRealPostingFrame_cont (v : V S hS hAb anchor) :
    Continuous (fun q : axisBox a A.r=>fullRealPostingFrame x d S hS hAb anchor A q v) := by
  apply continuous_iff_continuousAt.mpr; intro q
  exact (((fullRealPostingFrame_smooth x d S hS hAb anchor A v).continuousOn.continuousAt
    ((fixedNativeBox_isOpen _ _).mem_nhds (A.inside q).1)).comp true_full_boxPost_cont.continuousAt)
#print axioms true_normal_puncture_dense
#print axioms fullRealPostingFrame_cont
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
