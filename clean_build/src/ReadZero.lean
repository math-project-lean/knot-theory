import K036WholeSourceBlock
import FastBound
import Surgery
import P043OriginalProductOrders
import P053N12OriginalActualDifferentials
import K036TargetOutgoing
import K036TargetIncoming
import RetainedLowCores
import K036ForwardSource
import Lean.Elab.BuiltinCommand
import Lean.Elab.Term
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Defs
import Mathlib.MeasureTheory.Measure.Map
import NativePiece
import K036CapDiagonalIncoming
import K036OutgoingTangentAddition
import K036OutgoingTangentSquare
import K036SourceExtensionality
import P043RotationWholeSourceMaps
import K036IncomingZeroPhysical
import K036IncomingNativeBand
import K036TargetCompact
import K036OutgoingDeep
import K036MixedPairAlgebra
import K036PhysicalPairs
import K036OriginalDiagonal
import K036OutgoingKnownCap
import K036IncomingFieldCores
import K036CompactDiagonal
/-! Actual six pieces in the low graph presentation. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 12288
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000
set_option linter.unusedSectionVars false
namespace Knot036.Neck
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.P043OriginalWeight
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure
open ActualReferencePairClosure ActualReferencePairFredholm
open P036OriginalTargetDensity P043OriginalProductCores
attribute [local instance] originalA07Add originalA07Module

open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037SameWitness P043NativeChannelCores
open Excision Excision.Piece
attribute [local instance] originalSourceAdd originalSourceModule originalTargetAdd originalTargetModule
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (D26 : GG26Data x d S hS hAb anchor)
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True))
  (mu : Bool → ℝ)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
  (hD : actualGraphRealizes S 0 D0)


open P043OriginalProductOrders KnotHolonomy.P036OriginalPhysicalFiniteCore
open KnotHolonomy.P036OriginalTargetSpace
open KnotHolonomy.P036OriginalGlobalNormalization
attribute [local instance] NativeSobolevCompletion.completedCoreNormedGroup


theorem zero_source (a : OriginalCore S 1 R1) :
    ‖actualReferencePairValue S D0 (Retained.src S hS R1 D0 a)‖ =
      ‖originalOrderedCoreMap S hS 1 0 R1 a‖ := by
  have h := actualReferenceSourceZeroReadout_norm S (retainedSourceCoreMap S hS R1 a)
  have t := actualOriginalOrderZero_norm S 1 (originalOrderedCoreMap S hS 1 0 R1 a)
  k036_done h.trans t.symm

local notation "Hodge" => KnotHolonomy.P036OriginalNativeHodgeData.hodge S hS
local notation "incl" => OriginalActualQuotients.orderedSelfDualInclusion S Ra R2 Hodge
local notation "raw" => KnotHolonomy.P036OriginalGlobalNormalization.toRaw S R0 Ra Hodge

local instance zeroGroup :
    NormedAddCommGroup (targetSobolev S hS 0 R0 Ra R2 Hodge) :=
  NativeSobolevCompletion.completedCoreNormedGroup (targetForm S hS 0 R0 Ra R2 Hodge)


private theorem target_read_sq (a : Analytic.A07.targetCore S hS R0 Ra) :
    ‖Retained.tgt S hS R0 Ra R2 a‖ ^ 2 =
      ‖physicalJetMapLinear S hS R0 0 (raw a).1‖ ^ 2 +
        ‖physicalJetMapLinear S hS R2 0 (incl (raw a).2)‖ ^ 2 := by
  have h := WithLp.prod_norm_sq_eq_of_L2
    (actualTargetZeroJetReadout S (Analytic.A07.coreMap S hS R0 Ra R2 a))
  have h₁ := actualOriginalOrderZero_norm S 0
    (originalOrderedCoreMap S hS 0 0 R0 (raw a).1)
  have h₂ := actualOriginalOrderZero_norm S 2
    (originalOrderedCoreMap S hS 2 0 R2 (incl (raw a).2))
  have hp := congrArg₂ (fun x y : ℝ => x^2 + y^2) h₁ h₂
  k036_done h.trans hp.symm


theorem zero_target (a : Analytic.A07.targetCore S hS R0 Ra) :
    ‖Retained.tgt S hS R0 Ra R2 a‖ =
      ‖completionInsertion S hS 0 R0 Ra R2 Hodge a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := target_read_sq x d n S hS R0 Ra R2 a
  have hp := congrArg₂ (fun u v : ℝ => u + v)
    (physicalJetMapLinear_norm_sq S hS R0 0 (raw a).1)
    (physicalJetMapLinear_norm_sq S hS R2 0 (incl (raw a).2))
  have hr := KnotHolonomy.P036OriginalGlobalNormalization.original_global_energy
    S hS 0 R0 Ra R2 Hodge a
  have hf := completionInsertion_norm_sq S hS 0 R0 Ra R2 Hodge a
  k036_done ((h.trans hp).trans hr).trans hf.symm

#print axioms zero_source
#print axioms zero_target
end Knot036.Neck
end
