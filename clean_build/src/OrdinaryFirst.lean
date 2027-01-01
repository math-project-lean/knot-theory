import TailEntry
import WeightedMass
import SevenErrors
import TwoEndTests
import ChartGradient
import NaturalLine
import CoreArrow
import CalibratedInverse
import MetricSymbol
import P043WeightedCapCylinderMatching
import P043WeightedCompactCapGeometry
import OriginalTargetTail
import RecoverAlternating
import NativePairNorm
import K036SourceInverse
import CylinderTravelEscape
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxRecDepth 12288
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000

open Set Function Filter Topology MeasureTheory Manifold
open scoped Topology ContDiff Manifold

namespace Knot036.Added

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
  SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG06.Rescue809
open Geometry.GG41Original GG28Construction P026Connection P026Ordinary
open NativeFiniteJets P043NativeTensorAlgebra

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : P037SameWitness.Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

local notation "D7" j:arg => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j:arg => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j
local notation "D28" j:arg => P043GlobalAddedChartData.D28 x d n S hn anchor w hS hAb pos hR j
local notation "D31" j:arg => P043GlobalAddedChartData.D31 x d n S hn anchor w hS hAb pos hR j
local notation "FA" j:arg => selectedFibre x d n S hS hAb anchor hn (D7 j)
local notation "CA" j:arg => D01NativeCore.originalCoefficients (D7 j).native (D8 j).metric (FA j)
  (selectedCoefficients x d S hS hAb anchor hn (D7 j))

variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1) (s : OriginalCore S 1 R1)
  (q : capAttachmentOriginalPiece x d S.completion)
  (a : (retained949RegularChart x d n S q).domain)

local notation "j₀" => (.inr ⟨q, a⟩ : P026NoncapBundle.Index x d n S)
local notation "j" => (.inr (.inr (j₀)) : Normalized809Index x d n S)
local notation "i₀" => (0 : Fin (w.Q.D7.charts.finite.size + 1))
local notation "U" => (D7 j).native.domain (i₀)
local notation "rawAt" => P043GlobalNoncapMultiplier.raw x d n S hS hAb anchor hn (D7 j)
  R1 s (i₀) (j₀)
local notation "P" => ordinaryPoint x d S q a
local notation "L" => selectedCoordinates x d n S hS hAb anchor hn (D7 j) (i₀)
local notation "T" => (⟨physicalTensor S R1 s, physicalTensor_smooth S R1 s⟩ :
  KnotHolonomy.P036OriginalAllJets.SmoothTensor S 1)


include pos hR in
theorem ordinary_first (z : E4) (hz : z ∈ U) (v : Fin 2 → E4) :
    L (P043NativeTensorAlgebra.jet ((CA j).christoffel (i₀)) ((CA j).coefficient (i₀))
      rawAt 1 z v) =
      KnotHolonomy.P043OriginalRegularTensor.value S
        (KnotHolonomy.P036OriginalAllJets.jet S T 1).val P z v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  have hIndex : (D7 j).charts.finite.index (i₀) = j := rfl
  have hOpen : IsOpen U := (D7 j).native.domain_open (i₀)
  have hSub : U ⊆ (D7 j).native.domain (i₀) := Subset.refl _
  have hSmooth := P043GlobalNoncapMultiplier.raw_smooth x d n S hS hAb anchor hn (D7 j)
    R1 s (i₀) (j₀) hIndex
  have hRead (y : E4) (_hy : y ∈ U) (b : Fin 1 → E4) :
      L (rawAt y b) = (actualOriginalFrame S.bundle (P y)).symm
        (physicalTensor S R1 s (P y) (fun k => mfderiv (𝓡 4) (𝓡 4) P y (b k))) := by
    have hRaw := P043GlobalNoncapMultiplier.raw_read x d n S hS hAb anchor hn (D7 j)
      R1 s (i₀) (j₀) y b
    have hOrdinary := P043RotationOrdinary.ordered_slots x d n S R1 s q a y b
    k036_done hRaw.trans hOrdinary
  k036_bind (P043GlobalOrdinaryMultiplier.raw_all_jets x d n S hS hAb anchor hn
    (D7 j) w.Q.g (D8 j) (D28 j).model (D31 j) (i₀) q a hIndex R1 s) from_slots
      [rawAt, U, hOpen, hSub, hSmooth, (1 : ℕ), z, hz, v, hRead]


include pos hR in
theorem ordinary_value (z : E4) (hz : z ∈ U) :
    jetEnergy ((CA j).christoffel (i₀)) ((CA j).coefficient (i₀)) rawAt 0
      (Geometry.GG37.nativeMetricFrame (D7 j).native (D8 j).metric (i₀) z) z =
      P043OriginalEnergyReadback.energy S hS R1 0 s (P z).val := by
  have hIndex : (D7 j).charts.finite.index (i₀) = j := rfl
  k036_done P043GlobalNoncapMultiplier.raw_energy x d n S hS hAb anchor hn (D7 j)
    R1 s w.Q.g (D8 j) (D28 j).model (D31 j) (i₀) (j₀) hIndex 0 z hz

#print axioms ordinary_first
#print axioms ordinary_value

end Knot036.Added
end
