import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25SingleCapResidueOnWholeOverlap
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
local instance readPairedSheetNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance readPairedSheetNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance readPairedSheetOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance readPairedSheetOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
variable {p : Completion.Surface d.disk}

theorem actual_posted_GG24_deck_relation [NeZero n] (u v : regularInterior x d n) (i : ℕ)
    (h : (actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[i] u.val=v.val) :
    (actualOutgoingPositiveDeck x d S.completion n)^[i] (actualGG24FromRegularSeam x d n S.completion u)=actualGG24FromRegularSeam x d n S.completion v := by
  let f := actualGG24FromRegularSeam x d n S.completion
  have sf : Semiconj f (trueRegularDeck x d n (NeZero.pos n)) (actualOutgoingPositiveDeck x d S.completion n) := actualGG24FromRegularSeam_fullClock x d n S.completion (NeZero.pos n)
  have sv : Semiconj (Subtype.val : regularInterior x d n → ActualOutgoingFilledSeam x d n)
    (trueRegularDeck x d n (NeZero.pos n)) (actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n)) := fun _=>rfl
  exact (sf.iterate_right i u).symm.trans (congrArg f (Subtype.ext ((sv.iterate_right i u).trans h)))
include hPositive D20 in
theorem actual_signed_posted_column_comparison [NeZero n] (u v : regularInterior x d n) (i : ℕ)
    (h : (actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[i] u.val=v.val)
    (z : OffAxisSource n C₁) (w : OffAxisSource n C₂) (cp : coverPoint n C₁ z=coverPoint n C₂ w)
    (s : V S hS hAb anchor) (l m : AdjointModel)
    (hl : HEq (((S.atlas.charts p₁).fiberIsometry z).symm l) (actualCanonicalPhysicalFrame x d S hS hAb anchor (actualGG24FromRegularSeam x d n S.completion u) s))
    (hm : HEq (((S.atlas.charts p₂).fiberIsometry w).symm m) (actualCanonicalPhysicalFrame x d S hS hAb anchor (actualGG24FromRegularSeam x d n S.completion v) (rho S hS hAb anchor (i:ZMod n) s))) :
    nativePhysicalChange x d S p₁ p₂ z w cp l=m := by
  have eq := actual_posted_GG24_deck_relation x d S u v i h
  have lie := actualFrame_iterate_signedForward x d S hS hAb hPositive anchor D20 i (actualGG24FromRegularSeam x d n S.completion u) s
  rw [eq] at lie
  exact change_of_heq x d S p₁ p₂ z w cp l m (hl.trans (lie.symm.trans hm.symm))
#print axioms actual_signed_posted_column_comparison
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
