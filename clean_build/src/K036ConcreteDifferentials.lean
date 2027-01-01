import P053OrientedChartMeasure
import P053RefinedSignedCore
import P053RefinedCoarseSquare
import P053N12OriginalActualDifferentials
import K036TargetOutgoing
import K036TargetIncoming
import OriginalProductInstances
import K036ForwardSource
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.A12
import Lean.Elab.BuiltinCommand
import Lean.Elab.Term
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Defs
import Mathlib.MeasureTheory.Measure.Map
import P037OriginalCalibratedCopyData
import P053IncomingBallChartMeasure
import P053IncomingCylinderOrientation
import P053N12CompactWeightSameQReadbacks
import P053N12OriginalActualWeightMatching
import P053ProductCoefficientReadback
import P053RefinedHodgeDescent
import P053TailChartMeasure
import K036TargetCompact

set_option linter.unusedSectionVars false
set_option quotPrecheck false

/-! The full original N10/N11 core defect as an actual value. Both source
and target rotations contain all six original forward columns. The minus
core uses the retained physical reference differential and both actual
caps; the plus core uses actual closed C and both cylinders. Therefore no
free Ecore or arbitrary local matrix is accepted at this boundary. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053N12OriginalCoreDefect
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037SameWitness P043OriginalProductCores P043NativeChannelCores P036OriginalTargetDensity
open KnotHolonomy.ContractRevision20261030.ActualRegularBackgroundDifference
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData KnotHolonomy.P043OriginalWeight
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (D26 : GG26Data x d S hS hAb anchor)
  {reducible : Bool→Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool→ℝ)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
local instance k036CoreDiffTopology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "Cap" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=reducible) (mu:=mu)
local notation "C" => P043N01ActualChannels.compact (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w)
  (hphi:=hphi) (mu:=mu) (pos:=pos) (hReduction:=hR)
local notation "D" => P043N01ActualChannels.cylinders (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (hphi:=hphi) (mu:=mu)


local notation "imE" => P043OriginalProductCores.sourceInsertion S hS R1 Cap
local notation "ipE" => plusSourceInsertion S.order C D
local notation "imF" => P043OriginalProductCores.targetInsertion S hS R0 Ra R2 Cap
local notation "ipF" => plusTargetInsertion (S.order-1) C D


local notation "capBL" => P053N12OriginalActualDifferentials.capLaws
  x d n S hS hAb anchor hn w D26 mu
local notation "closedBL" => P053N12OriginalActualDifferentials.closedLaws
  x d n S hS hAb pos anchor hn w hR hphi mu
local notation "cylBL" => P053N12OriginalActualDifferentials.cylinderLaws
  x d n S hS hAb anchor hn w D26 hphi mu
local notation "capCore" side:arg => P053N12OriginalChannelDifferential.nativeCore (Cap side) (capBL side)
local notation "cylCore" side:arg => P053N12OriginalChannelDifferential.nativeCore (D side) (cylBL side)
local notation "closedCore" => P053N12OriginalChannelDifferential.nativeCore C closedBL
local notation "retainedCore" => KnotHolonomy.P036OriginalDifferentialCore.operatorCore
  S hS R0 R1 R2 Ra (originalBaseWeight S hphi)

/- The exact three-minus analytic core differential. -/
def minusCore : MinusSourceCore S R1 Cap →ₗ[ℝ] MinusTargetCore S hS R0 Ra Cap where
  toFun a := by
    refine ⟨retainedCore a.1, ?_⟩
    intro i
    exact (capCore i) (a.2 i)
  map_add' a b := Prod.ext ((retainedCore).map_add a.1 b.1)
    (funext fun side => (capCore side).map_add (a.2 side) (b.2 side))
  map_smul' c a := Prod.ext ((retainedCore).map_smul c a.1)
    (funext fun side => (capCore side).map_smul c (a.2 side))

/- The exact closed/incoming-cylinder/outgoing-cylinder analytic core. -/
def plusCore : PlusSourceCore C D →ₗ[ℝ] PlusTargetCore C D where
  toFun a := by
    refine ⟨closedCore a.1, ?_⟩
    intro i
    exact (cylCore i) (a.2 i)
  map_add' a b := Prod.ext ((closedCore).map_add a.1 b.1)
    (funext fun side => (cylCore side).map_add (a.2 side) (b.2 side))
  map_smul' c a := Prod.ext ((closedCore).map_smul c a.1)
    (funext fun side => (cylCore side).map_smul c (a.2 side))

/- Entire original graph realization fixes its value at every unchanged
    retained full-native compact core. No new core-value assumption. -/
theorem retained_D0_core
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S 0 D0) (a : OriginalCore S 1 R1) :
    D0 (retainedSourceCoreMap S hS R1 a) =
      Analytic.A07.coreMap S hS R0 Ra R2 (retainedCore a) :=
  Analytic.A12.every_realizing_operator_core_value
    S hS R0 R1 R2 Ra (originalBaseWeight S hphi)
    (originalBaseWeight_readback S hphi) D0 hD0 a

#print axioms minusCore
#print axioms plusCore
#print axioms retained_D0_core
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053N12OriginalCoreDefect
