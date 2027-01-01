import P026GG29OrdinaryPatches
import Mathlib.Geometry.Manifold.VectorBundle.Basic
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
open P026FullBundle P026FullFamilyGroupoid Geometry.GG02.NormalizedFamily809 GG28Construction
variable {x d n S} {hn : 0 < n} {D7 : GG07Data x d n S hn}
  (D : Family x d n S hn D7.charts.beta)

def coordinateChange (P Q : Patch D7) (y : ActualTwoCapComplement x d S.completion) :
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel := D.E (P.overlap Q) (P.map.symm y)

theorem coordinateChange_smooth (P Q : Patch D7) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiffOn (𝓡 4) 𝓘(ℝ, AdjointModel →L[ℝ] AdjointModel) ∞
      (fun y => (coordinateChange D P Q y).toContinuousLinearEquiv.toContinuousLinearMap)
      (P.map.target ∩ Q.map.target) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (D.smooth (P.overlap Q)).contMDiffOn.comp
    (P.map.symm.contMDiffOn.mono inter_subset_left)
    (fun y hy => P.overlap_mem Q y hy.1 hy.2)

theorem coordinateChange_self (P : Patch D7)
    (y : ActualTwoCapComplement x d S.completion) (hy : y ∈ P.map.target) :
    coordinateChange D P P y = LinearIsometryEquiv.refl ℝ _ :=
  D.identity (P.overlap P) P.overlap_self (P.map.symm y) (P.overlap_mem P y hy hy)

theorem coordinateChange_comp (P Q R : Patch D7)
    (y : ActualTwoCapComplement x d S.completion)
    (hyP : y ∈ P.map.target) (hyQ : y ∈ Q.map.target) (hyR : y ∈ R.map.target) :
    coordinateChange D P R y =
      (coordinateChange D P Q y).trans (coordinateChange D Q R y) := by
  have h := D.compose (P.overlap Q) (Q.overlap R) (P.overlap R) (P.overlap_comp Q R)
    (P.map.symm y) (P.overlap_mem R y hyP hyR) (P.overlap_mem Q y hyP hyQ)
    (by rw [P.overlap_apply Q y hyP]; exact Q.overlap_mem R y hyQ hyR)
  rw [P.overlap_apply Q y hyP] at h
  exact h

/-- The actual ordinary vector-bundle core, constructed from original
uniformizers and the proved actual full fibre transitions.  This core is a
bundle atlas, not the analytic compact-support test-section core. -/
def ordinaryCore : VectorBundleCore ℝ (ActualTwoCapComplement x d S.completion)
    AdjointModel (Patch D7) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact {
  baseSet P := P.map.target
  isOpen_baseSet P := P.map.open_target
  indexAt y := (patch_covers (D7 := D7) y).choose
  mem_baseSet_at y := (patch_covers (D7 := D7) y).choose_spec
  coordChange P Q y := (coordinateChange D P Q y).toContinuousLinearEquiv.toContinuousLinearMap
  coordChange_self P y hy v := by
    rw [coordinateChange_self D P y hy]
    rfl
  continuousOn_coordChange P Q := (coordinateChange_smooth D P Q).continuousOn
  coordChange_comp P Q R y hy v := by
    change coordinateChange D Q R y (coordinateChange D P Q y v) = coordinateChange D P R y v
    rw [coordinateChange_comp D P Q R y hy.1.1 hy.1.2 hy.2]
    rfl }

theorem ordinaryCore_smooth :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (ordinaryCore D).IsContMDiff (𝓡 4) ∞ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact ⟨coordinateChange_smooth D⟩

/-- A genuine local trivialization of the constructed ordinary bundle. -/
abbrev ordinaryTrivialization (P : Patch D7) := (ordinaryCore D).localTriv P

theorem ordinaryTrivialization_change (P Q : Patch D7)
    (y : ActualTwoCapComplement x d S.completion)
    (hyP : y ∈ P.map.target) (hyQ : y ∈ Q.map.target) (v : AdjointModel) :
    ((ordinaryTrivialization D P).coordChangeL ℝ (ordinaryTrivialization D Q) y) v =
      D.E (P.overlap Q) (P.map.symm y) v :=
  (ordinaryCore D).localTriv_coordChange_eq P Q ⟨hyP,hyQ⟩ v

instance ordinaryFibreNorm (y : ActualTwoCapComplement x d S.completion) :
    NormedAddCommGroup ((ordinaryCore D).Fiber y) := inferInstanceAs (NormedAddCommGroup AdjointModel)
instance ordinaryFibreInner (y : ActualTwoCapComplement x d S.completion) :
    InnerProductSpace ℝ ((ordinaryCore D).Fiber y) := inferInstanceAs (InnerProductSpace ℝ AdjointModel)

variable (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle)

/-- Every original selected local fibre is genuinely isometric to the
ordinary descended fibre in this local branch. Caps keep the same V. -/
def fibreReadout (P : Patch D7) (y : ActualTwoCapComplement x d S.completion) :
    selectedFibre x d n S hS hAb anchor hn D7 P.index ≃ₗᵢ[ℝ] (ordinaryCore D).Fiber y :=
  (selectedCoordinates x d n S hS hAb anchor hn D7 P.index).trans
    (coordinateChange D P ((ordinaryCore D).indexAt y) y)

theorem fibreReadout_coordinates (P : Patch D7)
    (y : ActualTwoCapComplement x d S.completion) (hy : y ∈ P.map.target)
    (v : selectedFibre x d n S hS hAb anchor hn D7 P.index) :
    ((ordinaryTrivialization D P) ⟨y, fibreReadout D hS hAb anchor P y v⟩).2 =
      selectedCoordinates x d n S hS hAb anchor hn D7 P.index v := by
  change coordinateChange D ((ordinaryCore D).indexAt y) P y
    (coordinateChange D P ((ordinaryCore D).indexAt y) y
      (selectedCoordinates x d n S hS hAb anchor hn D7 P.index v)) = _
  have h := congrArg (fun e : AdjointModel ≃ₗᵢ[ℝ] AdjointModel =>
    e (selectedCoordinates x d n S hS hAb anchor hn D7 P.index v))
    (coordinateChange_comp D P ((ordinaryCore D).indexAt y) P y hy
      ((ordinaryCore D).mem_baseSet_at y) hy)
  rw [coordinateChange_self D P y hy] at h
  exact h.symm

def patchFibreTransition (P Q : Patch D7) (y : ActualTwoCapComplement x d S.completion) :
    selectedFibre x d n S hS hAb anchor hn D7 P.index ≃ₗᵢ[ℝ]
      selectedFibre x d n S hS hAb anchor hn D7 Q.index :=
  ((selectedCoordinates x d n S hS hAb anchor hn D7 P.index).trans
    (coordinateChange D P Q y)).trans
    (selectedCoordinates x d n S hS hAb anchor hn D7 Q.index).symm

/-- All ordinary local fibre readouts identify the same descended vector;
their change is precisely the already constructed actual fibre arrow. -/
theorem fibreReadout_compatible (P Q : Patch D7)
    (y : ActualTwoCapComplement x d S.completion)
    (hyP : y ∈ P.map.target) (hyQ : y ∈ Q.map.target)
    (v : selectedFibre x d n S hS hAb anchor hn D7 P.index) :
    fibreReadout D hS hAb anchor Q y (patchFibreTransition D hS hAb anchor P Q y v) =
      fibreReadout D hS hAb anchor P y v := by
  change coordinateChange D Q ((ordinaryCore D).indexAt y) y
    ((selectedCoordinates x d n S hS hAb anchor hn D7 Q.index)
      ((selectedCoordinates x d n S hS hAb anchor hn D7 Q.index).symm
        (coordinateChange D P Q y
          (selectedCoordinates x d n S hS hAb anchor hn D7 P.index v)))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (congrArg (fun e : AdjointModel ≃ₗᵢ[ℝ] AdjointModel =>
    e (selectedCoordinates x d n S hS hAb anchor hn D7 P.index v))
    (coordinateChange_comp D P Q ((ordinaryCore D).indexAt y) y hyP hyQ
      ((ordinaryCore D).mem_baseSet_at y))).symm

#print axioms ordinaryCore
#print axioms ordinaryCore_smooth
#print axioms fibreReadout_compatible
end P026GG29Ordinary
end KnotHolonomy.ContractRevision20261117.SourceForward0306
