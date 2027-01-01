import P015FixedMetricSmooth
import P015IncomingBoundaryCovariance
import P015CylinderData
import P015SameWitnessCylinder

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Topology MeasureTheory
open scoped ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure
open Geometry.GG41IncomingMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

universe u
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0 < n} {anchor : Circle}
local instance : MeasurableSpace (OutgoingBoundary x d n) := borel _
local instance : BorelSpace (OutgoingBoundary x d n) := ⟨rfl⟩
local instance : MeasurableSpace IncomingBoundary := borel _
local instance : BorelSpace IncomingBoundary := ⟨rfl⟩

/-- The full outgoing cylinder, built from this one original physical tuple. -/
def GG41OriginalSelection.outgoing (B : GG41OriginalSelection x d n S hn anchor) :
    FullCylinderGeometry (OutgoingBoundary x d n) (OutgoingChartIndex x d n hn) where
  boundaryChart := outgoingFixedBoundaryChart x d n hn
  cover := outgoingFixedBoundaryChart_cover x d n hn
  overlap_smooth := fun i j => outgoingBoundaryChart_transition_smooth x d n hn i.val j.val
  boundaryMetric := outgoingFixedBoundaryForm x d n hn B.g
  smooth := outgoingFixedBoundaryForm_smooth x d n hn B.g B.cap_symmetric B.cap_quadratic_smooth
  symmetric := outgoingFixedBoundaryForm_symmetric x d n hn B.g B.cap_symmetric
  positive := outgoingFixedBoundaryForm_positive_on_target x d n hn B.g B.cap_positive
  covariant := outgoingFixedBoundaryForm_transition x d n hn B.g
  boundaryMeasure := B.outgoingVolume
  finite := B.outgoingVolume_finite
  absolute_chart := outgoingBoundaryMeasure_fixedChart_gram_all x d n hn B.g
    B.cap_symmetric B.cap_positive B.cap_quadratic_smooth

/-- The full incoming cylinder uses the original native UnitS3 upstairs. -/
def incomingFullCylinder (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (hn : 0 < n) :
    FullCylinderGeometry IncomingBoundary IncomingChartIndex where
  boundaryChart := incomingFixedBoundaryChart
  cover := incomingFixedBoundaryChart_cover
  overlap_smooth := fun i j => incomingBoundaryChart_transition_smooth i.val j.val
  boundaryMetric := incomingFixedBoundaryForm x d S hn
  smooth := incomingFixedBoundaryForm_smooth x d n hn S hS
  symmetric := incomingFixedBoundaryForm_symmetric x d S hn
  positive := incomingFixedBoundaryForm_positive x d S hn
  covariant := fun i j p u v hp => (Geometry.GG41.incomingFixedBoundaryForm_covariance x d S hn i j p u v hp).symm
  boundaryMeasure := incomingBoundaryMeasure x d S hS hn
  finite := incomingBoundaryMeasure_finite x d S hS hn
  absolute_chart := incomingBoundaryMeasure_fixedChart_gram_all x d S hS hn

namespace GG41OriginalSelection
variable (B : GG41OriginalSelection x d n S hn anchor)

theorem outgoing_actual_chart (i : OutgoingChartIndex x d n hn) (a : ℝ) :
    B.outgoing.translatedChart i a = outgoingCylinderChart x d n hn i a := rfl

theorem outgoing_actual_metric (i : OutgoingChartIndex x d n hn) (p u v : Model) :
    B.outgoing.metric i p u v =
      B.g (outgoingBoundaryParameter x d n hn i p.1)
        (outgoingBoundaryParameterTangent x d n hn i p.1 u.1)
        (outgoingBoundaryParameterTangent x d n hn i p.1 v.1) + u.2*v.2 := rfl

theorem outgoing_actual_measure : B.outgoing.measure = B.outgoingProductVolume := rfl

end GG41OriginalSelection

theorem incomingFullCylinder_actual_chart (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n : ℕ} (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (hn : 0<n)
    (i : IncomingChartIndex) (a : ℝ) :
    (incomingFullCylinder x d S hS hn).translatedChart i a = incomingCylinderChart i a := rfl

theorem incomingFullCylinder_actual_metric (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n : ℕ} (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (hn : 0<n)
    (i : IncomingChartIndex) (p u v : Model) :
    (incomingFullCylinder x d S hS hn).metric i p u v =
      Geometry.GG41.incomingNativeBoundaryTensor x d S hn ((incomingFixedBoundaryChart i).symm p.1)
        (incomingFixedBoundaryTangent i p.1 u.1)
        (incomingFixedBoundaryTangent i p.1 v.1) + u.2*v.2 := rfl

#print axioms GG41OriginalSelection.outgoing
#print axioms incomingFullCylinder
end KnotHolonomy.ContractRevision20261117.SourceForward0306
