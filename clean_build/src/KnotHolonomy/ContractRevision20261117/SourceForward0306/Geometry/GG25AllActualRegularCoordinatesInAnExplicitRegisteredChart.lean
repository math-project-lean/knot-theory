import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25OriginalTwoStrataEquivalenceHasExactFibreValues
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualNormalizedRegistrationAtEveryPointOfTheOldAxis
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
local instance originalPuncturedRepGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance originalPuncturedRepGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance originalPuncturedRepGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance originalPuncturedRepGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism
variable [NeZero n]
local notation "TC" => TruePhysicalFrameChart x d S hS hAb anchor
include hPositive D20 in
theorem original_smooth_colour_represents_single_frame_off_divisor (T : TC) (z : ActualOutgoingFilledSeam x d n)
    (q : punctBox (a:=T.a) (R:=T.A.r)) (v : V S hS hAb anchor)
    (eq : T.X.F (boxIncl T.A.le (incDiskBox q))=z) :
    HEq (actualFullPhysicalFrame x d S hS hAb hPositive anchor D20 z v)
      (((S.atlas.charts T.p).fiberIsometry ⟨origPunctPos q,T.X.off_axis (punctResize (T.A.le.trans T.X.le) q)⟩).symm
        (actualLocalColourField S hS T.p T.a.val (origPunctPos q) (T.A.seedIso v))) := by
  obtain ⟨b,pb,lift⟩ := T.X.regular (punctResize (T.A.le.trans T.X.le) q)
  have bz : b.val=z := pb.trans ((T.X.agrees (punctResize T.A.le q)).symm.trans eq)
  have reg : z.val.1.1∉range d.representative := bz ▸ b.property
  have bq : (⟨z,reg⟩ : regularInterior x d n)=b := Subtype.ext bz.symm
  have ph := one_actual_frame_regular_readback x d S hS hAb hPositive anchor D20 z reg v
  have e := (congrArg (actualGG24FromRegularSeam x d n S.completion) bq).trans lift
  have it : HEq (actualCanonicalPhysicalFrame x d S hS hAb anchor (actualGG24FromRegularSeam x d n S.completion ⟨z,reg⟩) v)
      (actualCanonicalPhysicalFrame x d S hS hAb anchor (T.X.lift (punctResize (T.A.le.trans T.X.le) q)) v) := by rw [e]
  exact (ph.trans it).trans (T.A.physical q v).symm
#print axioms original_smooth_colour_represents_single_frame_off_divisor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
