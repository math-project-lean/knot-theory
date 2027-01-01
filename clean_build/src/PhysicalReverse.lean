import K036ExplicitApplication
import ByColumns
import PhysicalMixed
import PhysicalTests
import RetainedBackEnergy
import IncomingBackEnergy
import OutgoingBackEnergy
import LeftBackEnergy
import RightIntegral
import RightBackEnergy
import ReverseCapBound
import TargetBackBound
/-! Actual six pieces in the low graph presentation. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 12288
set_option maxHeartbeats 3900000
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
open P037SameWitness P043NativeChannelCores P053N12OriginalCoreDefect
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

local notation "rate" => effectiveRate (reducible:=fun _ => True) (delta:=S.delta)
local notation "μ₀" => (fun side : Bool => -rate side)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "Cap" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=fun _ => True) (mu:=μ₀)
local notation "C" => P043N01ActualChannels.compact (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w)
  (hphi:=hphi) (mu:=μ₀) (pos:=pos) (hReduction:=hR)
local notation "D" => P043N01ActualChannels.cylinders (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (hphi:=hphi) (mu:=μ₀)
local notation "R" => P043RotationWholeSource.R x d n S hS hAb pos anchor hn w hR tau D26 hphi μ₀ R1
local notation "RF" => P043RotationWholeTarget.R_F x d n S hS hAb pos anchor hn w hR tau D26 hphi μ₀ R0 Ra R2
local notation "capBL" => P053N12OriginalActualDifferentials.capLaws
  x d n S hS hAb anchor hn w D26 (reducible := fun _ => True) μ₀
local notation "closedBL" => P053N12OriginalActualDifferentials.closedLaws
  x d n S hS hAb pos anchor hn w hR hphi μ₀
local notation "cylBL" => P053N12OriginalActualDifferentials.cylinderLaws
  x d n S hS hAb anchor hn w D26 hphi μ₀
local notation "A" => Retained.piece x d n S hS hphi R0 R1 Ra R2 D0 hD
local notation "B" => NativeGraph.piece C closedBL
local notation "Caps" => (fun s : Bool => NativeGraph.piece (Cap s) (capBL s))
local notation "Cyl" => (fun s : Bool => NativeGraph.piece (D s) (cylBL s))
local notation "P" => assemble (A) (Caps)
local notation "Q" => assemble (B) (Cyl)
local notation "Err" => Ecore x d n S hS hAb pos anchor hn w hR tau D26 hphi μ₀ R1 R0 Ra R2

open P043OriginalProductOrders
attribute [local instance] zeroGroup minusGroup
local notation "T" => surgery x d n S hS hAb pos anchor hn w hR tau D26 hphi μ₀ R1 R0 Ra R2 D0 hD

local notation "RI" => P043RotationWholeSource.Rinv x d n S hS hAb pos anchor hn w hR tau D26 hphi μ₀ R1


open Function
local notation "aTarget" => MinusTargetCore S hS R0 Ra Cap
local notation "aSource" => MinusSourceCore S R1 Cap
local notation "bTarget" => PlusTargetCore C D


local notation "W" => targetBack x d n S hS hAb pos anchor hn w hR tau D26 hphi R0 Ra R2
theorem actual_target_reverse : (T).TargetReverse := by
  have h := k036_call (physical_tests x d n S) [hS, hAb, pos, anchor, hn, w, hR, tau, D26, hphi, R0, Ra, R2]
  have hv := k036_call (target_upper x d n S) [hS, hAb, pos, anchor, hn, w, hR, tau, D26, hphi, μ₀, R1, R0, Ra, R2, D0, hD]
  have hw := k036_call (targetBack_bound x d n S) [hS, hAb, pos, anchor, hn, w, hR, tau, D26, hphi, R0, Ra, R2, R1, D0, hD]
  k036_bind (Surgery.reverse_of_tests (T)) from_slots [(W),h,hv,hw]

theorem actual_three_columns
    (ha : (actualReferencePairOutput S D0).IsFredholm)
    (hb : (B).D.IsFredholm)
    (hcompact : IsCompactOperator (B).J)
    (herr : (T).SingleEstimate) :
    (∀ i, Bijective ((Cyl) i).D ∧ ((Cyl) i).D.index = 0) ∧
    (∀ i, ((Caps) i).D.IsFredholm) ∧
    (B).D.index = (actualReferencePairOutput S D0).index +
      (((Caps) false).D.index + ((Caps) true).D.index) := by
  have hf := k036_call (Retained.fredholm x d n S) [hS, hphi, R0, R1, Ra, R2, D0, hD, ha]
  have hu := k036_call (source_both x d n S) [hS, hAb, pos, anchor, hn, w, hR, tau, D26, hphi, μ₀, R1, R0, Ra, R2, D0, hD]
  have hv := k036_call (target_upper x d n S) [hS, hAb, pos, anchor, hn, w, hR, tau, D26, hphi, μ₀, R1, R0, Ra, R2, D0, hD]
  have hr := k036_call (actual_target_reverse x d n S) [hS, hAb, pos, anchor, hn, w, hR, tau, D26, hphi, R1, R0, Ra, R2, D0, hD]
  have he := k036_call (physical_escapes x d n S) [hS, hAb, pos, anchor, hn, w, hR, tau, D26, hphi, R1, R0, Ra, R2, D0, hD]
  k036_bind (Surgery.by_columns (T)) from_slots [hf,hb,hcompact,hu,hv,hr,herr,he]

#print axioms actual_three_columns
#print axioms actual_target_reverse
end Knot036.Neck
end
