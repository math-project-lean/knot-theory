import P015SameWitness
import P015OutgoingBoundaryTransport
import P015IncomingProductMeasure
import P015OriginalRawClock
import P015FixedProductGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Topology MeasureTheory
open scoped ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry Geometry.GG02 Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold

universe u
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0 < n} {anchor : Circle}

open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
local instance : MeasurableSpace (OutgoingBoundary x d n) := borel _
local instance : BorelSpace (OutgoingBoundary x d n) := ⟨rfl⟩
local instance (G : Completion.Geometry d.disk) : TopologicalSpace
    (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G

namespace GG41OriginalSelection
variable (B : GG41OriginalSelection x d n S hn anchor)

/-- The boundary metric inherits both original physical cap slots. -/
theorem cap_symmetric (p : CapFilledCarrier x d n) (u v : E4) :
    B.g p u v = B.g p v u := B.physical.1 p u v

theorem cap_positive (p : CapFilledCarrier x d n) (u : E4) (hu : u ≠ 0) :
    0 < B.g p u u := B.physical.2.1 p u hu

theorem cap_quadratic_smooth :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiff (modelWithCornersEuclideanHalfSpace 4).tangent
      (modelWithCornersSelf ℝ ℝ) ∞
      (fun z : TangentBundle (modelWithCornersEuclideanHalfSpace 4) (CapFilledCarrier x d n) =>
        B.g z.proj z.snd z.snd) := B.physical.2.2.1

/-- Literal original outgoing boundary metric, without another metric choice. -/
def outgoingMetric := outgoingBoundaryMetric x d n hn B.g

def outgoingFixedMetric (i : OutgoingChartIndex x d n hn) :=
  outgoingProductMetric x d n hn B.g i

def outgoingVolume : Measure (OutgoingBoundary x d n) :=
  outgoingBoundaryMeasure x d n hn B.g B.cap_symmetric B.cap_positive B.cap_quadratic_smooth

def outgoingProductVolume : Measure (OutgoingCylinder x d n) :=
  outgoingCylinderMeasure x d n hn B.g B.cap_symmetric B.cap_positive B.cap_quadratic_smooth

theorem outgoingVolume_finite : IsFiniteMeasure B.outgoingVolume :=
  outgoingBoundaryMeasure_finite x d n hn B.g B.cap_symmetric B.cap_positive B.cap_quadratic_smooth

theorem outgoingProductVolume_literal :
    B.outgoingProductVolume = B.outgoingVolume.prod (volume : Measure ℝ) := rfl

theorem outgoingProductVolume_translation (a : ℝ) :
    MeasurePreserving (rawTranslate a : OutgoingCylinder x d n → OutgoingCylinder x d n)
      B.outgoingProductVolume B.outgoingProductVolume := by
  letI := B.outgoingVolume_finite
  exact rawTranslate_measurePreserving B.outgoingVolume a

theorem actual_accepted_clock : B.D.charts.beta = B.gamma := B.same_beta

theorem actual_accepted_D5 : GG05Data x d n S hn B.g B.D.charts.beta := B.sameD5

#print axioms cap_quadratic_smooth
#print axioms outgoingProductVolume_translation
end GG41OriginalSelection
end KnotHolonomy.ContractRevision20261117.SourceForward0306
