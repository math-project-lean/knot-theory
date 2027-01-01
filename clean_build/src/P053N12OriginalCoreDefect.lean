import K036ForwardSource
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.A12
import Lean.Elab.BuiltinCommand
import Lean.Elab.Term
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Defs
import Mathlib.MeasureTheory.Measure.Map
import P053FirstJetCoercivity
import P053IncomingAdjointReadback
import P053N12OriginalNativeCompleteness
import P053OutgoingAdjointReadback
import P037OriginalCalibratedCopyData
import P037OutgoingSourceOrientation
import P053IncomingBallChartMeasure
import P053IncomingCylinderOrientation
import P053N12CompactWeightSameQReadbacks
import P053N12OriginalActualWeightMatching
import P053ProductCoefficientReadback
import P053RefinedHodgeDescent
import P053TailChartMeasure
import P043RotationWholeTargetMapsTail
import P053OrientedChartMeasure
import P053RefinedCoarseSquare
import P053RefinedSignedCore
import K036ConcreteDifferentials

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
local instance k036CoreGapTopology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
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


local notation "R" => P043RotationWholeSource.R x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R1
local notation "RF" => P043RotationWholeTarget.R_F x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R0 Ra R2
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

local notation "PMcore" => minusCore x d n S hS hAb anchor hn w D26 hphi mu R1 R0 Ra R2
local notation "PPcore" => plusCore x d n S hS hAb pos anchor hn w hR D26 hphi mu

section
variable {Eminus : Type*} {Eplus : Type*} {Fminus : Type*} {Fplus : Type*}
  [AddCommMonoid Eminus] [Module ℝ Eminus]
  [AddCommMonoid Eplus] [Module ℝ Eplus]
  [AddCommMonoid Fminus] [Module ℝ Fminus]
  [AddCommGroup Fplus] [Module ℝ Fplus]

private def actualGap (pp : Eplus →ₗ[ℝ] Fplus) (rs : Eminus →ₗ[ℝ] Eplus)
    (rt : Fminus →ₗ[ℝ] Fplus) (pm : Eminus →ₗ[ℝ] Fminus) : Eminus →ₗ[ℝ] Fplus :=
  pp.comp rs - rt.comp pm

private theorem actualGap_apply (pp : Eplus →ₗ[ℝ] Fplus) (rs : Eminus →ₗ[ℝ] Eplus)
    (rt : Fminus →ₗ[ℝ] Fplus) (pm : Eminus →ₗ[ℝ] Fminus) (a : Eminus) :
    actualGap pp rs rt pm a = pp (rs a) - rt (pm a) := rfl
end

/- Literal full core difference. The original signed df/dg matrix is the
    N10 readback of this actual value, not an arbitrary replacement field. -/
def Ecore : MinusSourceCore S R1 Cap →ₗ[ℝ] PlusTargetCore C D := by
  p053_kernel_application (actualGap
    (Eminus := MinusSourceCore S R1 Cap) (Eplus := PlusSourceCore C D)
    (Fminus := MinusTargetCore S hS R0 Ra Cap) (Fplus := PlusTargetCore C D))
    [PPcore, R, RF, PMcore]

theorem Ecore_value (a : MinusSourceCore S R1 Cap) :
    Ecore x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R1 R0 Ra R2 a =
      (PPcore) ((R) a) - (RF) ((PMcore) a) := by
  p053_kernel_application (actualGap_apply
    (Eminus := MinusSourceCore S R1 Cap) (Eplus := PlusSourceCore C D)
    (Fminus := MinusTargetCore S hS R0 Ra Cap) (Fplus := PlusTargetCore C D))
    [PPcore, R, RF, PMcore, a]


#print axioms Ecore
#print axioms Ecore_value
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053N12OriginalCoreDefect
