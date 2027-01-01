import P026GG29OrdinaryBundle
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G


open Geometry.GG02 SourceActualCapEvenlyCovered
open scoped ENNReal
open SourceActualIncomingBallNative001
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩


open GG09Selected1061
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809

open SourceCornerChartMeasure

open GG08Reentry1031

open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry987
open Geometry.GG02.OriginalBeta809 GG08Reentry1029

open Geometry.GG02.Reentry996 Geometry.GG13 Geometry.GG17
open KnotHolonomy.ContractRevision20261109 SourceFiniteFourier SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)





set_option maxRecDepth 4096





namespace P026GG29Ordinary
open P026FullFamilyGroupoid GG28Construction GG29Construction Filter
variable {x d n S} {hn : 0 < n} {D7 : GG07Data x d n S hn}
  (D : Family x d n S hn D7.charts.beta)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle)

/-- The true differential of the actual inverse ordinary dictionary. -/
def coordinateDerivative (P : Patch D7)
    (y : ActualTwoCapComplement x d S.completion) (hy : y ∈ P.map.target) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    E4 ≃L[ℝ] E4 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ P.map.symm hy).mfderivToContinuousLinearEquiv (by simp)

def orderedReadout (r : ℕ) (P : Patch D7)
    (y : ActualTwoCapComplement x d S.completion) (hy : y ∈ P.map.target) :
    NativeOrdered 4 r (selectedFibre x d n S hS hAb anchor hn D7 P.index) ≃L[ℝ]
      NativeOrdered 4 r ((ordinaryCore D).Fiber y) :=
  orderedTransport r (coordinateDerivative P y hy).symm
    (fibreReadout D hS hAb anchor P y).toContinuousLinearEquiv

def alternatingReadout (r : ℕ) (P : Patch D7)
    (y : ActualTwoCapComplement x d S.completion) (hy : y ∈ P.map.target) :
    NativeAlternating 4 r (selectedFibre x d n S hS hAb anchor hn D7 P.index) →L[ℝ]
      NativeAlternating 4 r ((ordinaryCore D).Fiber y) :=
  alternatingTransport r (coordinateDerivative P y hy).symm
    (fibreReadout D hS hAb anchor P y).toContinuousLinearEquiv

theorem orderedReadout_apply (r : ℕ) (P : Patch D7)
    (y : ActualTwoCapComplement x d S.completion) (hy : y ∈ P.map.target)
    (T : NativeOrdered 4 r (selectedFibre x d n S hS hAb anchor hn D7 P.index))
    (v : Fin r → E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    orderedReadout D hS hAb anchor r P y hy T v =
      fibreReadout D hS hAb anchor P y (T (fun j => mfderiv (𝓡 4) (𝓡 4) P.map.symm y (v j))) := rfl

theorem alternatingReadout_apply (r : ℕ) (P : Patch D7)
    (y : ActualTwoCapComplement x d S.completion) (hy : y ∈ P.map.target)
    (T : NativeAlternating 4 r (selectedFibre x d n S hS hAb anchor hn D7 P.index))
    (v : Fin r → E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    alternatingReadout D hS hAb anchor r P y hy T v =
      fibreReadout D hS hAb anchor P y (T (fun j => mfderiv (𝓡 4) (𝓡 4) P.map.symm y (v j))) := rfl

theorem coordinateDerivative_left (P : Patch D7) (u : E4) (hu : u ∈ P.map.source) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (mfderiv (𝓡 4) (𝓡 4) P.map.symm (P.map u)).comp
      (mfderiv (𝓡 4) (𝓡 4) P.map u) = ContinuousLinearMap.id ℝ E4 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have he : (P.map.symm ∘ P.map) =ᶠ[𝓝 u] id :=
    P.map.toOpenPartialHomeomorph.eventually_left_inverse hu
  have hd := he.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
  rw [mfderiv_comp u (P.map.symm.mdifferentiableAt (by simp) (P.map.map_source hu))
    (P.map.mdifferentiableAt (by simp) hu), mfderiv_id] at hd
  exact hd

/-- Ordinary tensor readout uses the actual dictionary derivative in EACH
slot; degree zero is the same actual ordinary fibre isometry. -/
theorem orderedReadout_true_slots (r : ℕ) (P : Patch D7) (u : E4) (hu : u ∈ P.map.source)
    (T : NativeOrdered 4 r (selectedFibre x d n S hS hAb anchor hn D7 P.index))
    (v : Fin r → E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    orderedReadout D hS hAb anchor r P (P.map u) (P.map.map_source hu) T
      (fun j => mfderiv (𝓡 4) (𝓡 4) P.map u (v j)) =
      fibreReadout D hS hAb anchor P (P.map u) (T v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  rw [orderedReadout_apply]
  have he : (fun j => mfderiv (𝓡 4) (𝓡 4) P.map.symm (P.map u)
      (mfderiv (𝓡 4) (𝓡 4) P.map u (v j))) = v := by
    funext j
    have h := congrArg (fun L : E4 →L[ℝ] E4 => L (v j)) (coordinateDerivative_left P u hu)
    exact h
  exact congrArg (fun w : Fin r → E4 => fibreReadout D hS hAb anchor P (P.map u) (T w)) he

theorem alternatingReadout_true_slots (r : ℕ) (P : Patch D7) (u : E4) (hu : u ∈ P.map.source)
    (T : NativeAlternating 4 r (selectedFibre x d n S hS hAb anchor hn D7 P.index))
    (v : Fin r → E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    alternatingReadout D hS hAb anchor r P (P.map u) (P.map.map_source hu) T
      (fun j => mfderiv (𝓡 4) (𝓡 4) P.map u (v j)) =
      fibreReadout D hS hAb anchor P (P.map u) (T v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  rw [alternatingReadout_apply]
  have he : (fun j => mfderiv (𝓡 4) (𝓡 4) P.map.symm (P.map u)
      (mfderiv (𝓡 4) (𝓡 4) P.map u (v j))) = v := by
    funext j
    have h := congrArg (fun L : E4 →L[ℝ] E4 => L (v j)) (coordinateDerivative_left P u hu)
    exact h
  exact congrArg (fun w : Fin r → E4 => fibreReadout D hS hAb anchor P (P.map u) (T w)) he

#print axioms orderedReadout_true_slots
#print axioms alternatingReadout_true_slots
end P026GG29Ordinary
end KnotHolonomy.ContractRevision20261117.SourceForward0306
