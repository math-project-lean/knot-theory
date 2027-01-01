import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25OriginalFiniteClockActsOnTrueNormalizedDivisorFrame
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25AllActualDivisorCoordinatesInAnExplicitRegisteredChart
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25AllActualRegularCoordinatesInAnExplicitRegisteredChart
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
local instance certifiedGlobalDeckInitialGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance certifiedGlobalDeckInitialGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance certifiedGlobalDeckInitialGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance certifiedGlobalDeckInitialGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism
variable [NeZero n]
local notation "TC" => TruePhysicalFrameChart x d S hS hAb anchor
open GG21PhysicalCoefficient
include hPositive D20 in
theorem global_full_frame_regular_clock (b : regularInterior x d n) (v : V S hS hAb anchor) :
    HEq (actualFullPhysicalFrame x d S hS hAb hPositive anchor D20
        (actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n) b.val) (rho S hS hAb anchor 1 v))
      (actualFullPhysicalFrame x d S hS hAb hPositive anchor D20 b.val v) := by
  let b' : regularInterior x d n := ⟨actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n) b.val,b.property⟩
  let e := actualGG24FromRegularSeam x d n S.completion b
  have posting :=  actualGG24FromRegularSeam_fullClock x d n S.completion (NeZero.pos n) b
  have left := one_actual_frame_regular_readback x d S hS hAb hPositive anchor D20 b'.val b'.property (rho S hS hAb anchor 1 v)
  have changeF : HEq (actualCanonicalPhysicalFrame x d S hS hAb anchor (actualGG24FromRegularSeam x d n S.completion b') (rho S hS hAb anchor 1 v))
      (actualCanonicalPhysicalFrame x d S hS hAb anchor (actualOutgoingPositiveDeck x d S.completion n e) (rho S hS hAb anchor 1 v)) := by
    change actualGG24FromRegularSeam x d n S.completion b'=actualOutgoingPositiveDeck x d S.completion n e at posting
    rw [posting]
  have phys := actualCanonicalPhysicalFrame_positiveDeck x d S hS hAb hPositive anchor D20 e v
  exact (((left.trans changeF).trans (heq_of_eq phys)).trans (one_actual_frame_regular_readback x d S hS hAb hPositive anchor D20 b.val b.property v).symm)
include hPositive D20 in
theorem global_full_frame_regular_initial (b : regularInterior x d n) (v : AdjointModel) :
    let e := actualGG24FromRegularSeam x d n S.completion b
    HEq (actualFullPhysicalFrame x d S hS hAb hPositive anchor D20 b.val (initialFrame S hS hAb anchor v))
      ((originalAdjointEndFrame S.bundle true e.val.2.val e.val.2.property).symm
        (actualChosenCoverModelFrame x d S hAb e.val.1 (actualBoundaryPathAction x d S hAb (actualInitialBoundaryPath x d S hS hAb anchor)
          (actualInitialToEndTransition x d S hS hAb anchor v)))) := by
  let e := actualGG24FromRegularSeam x d n S.completion b
  have eq := actualCanonicalPhysicalFrame_initial_normalization x d S hS hAb anchor e v
  have k := congrArg (fun z=>(originalAdjointEndFrame S.bundle true e.val.2.val e.val.2.property).symm z) eq
  simp only [LinearIsometryEquiv.symm_apply_apply] at k
  exact (one_actual_frame_regular_readback x d S hS hAb hPositive anchor D20 b.val b.property _).trans (heq_of_eq k)
#print axioms global_full_frame_regular_clock
#print axioms global_full_frame_regular_initial
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
