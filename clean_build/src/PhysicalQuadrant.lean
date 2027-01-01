import FrameTransfer
import NativePairNorm
import K036SourceInverse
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
set_option maxRecDepth 9600
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open Set
namespace Knot036.Quadrant

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open Geometry.GG41Original Geometry.GG41Product Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open GG39bOriginalNative GG39bOriginalTails GG39bOriginalNativeProduct GG39bOriginalEnds
open GG39bNativeCapScalar GG39bOriginalSeam
open P037IncomingAuxiliary P037IncomingGeometry P037IncomingShort P037Postings P037OutgoingOriginalCap
open P043RotationPhysicalCutoff

theorem entries (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    entryF t ∈ Icc (0 : ℝ) 1 ∧ entryG t ∈ Icc (0 : ℝ) 1 := by
  have hHalf : 0 ≤ Real.pi / 2 := div_nonneg Real.pi_pos.le (by norm_num)
  have hLower : 0 ≤ Real.pi / 2 * t := mul_nonneg hHalf ht.1
  have hUpper : Real.pi / 2 * t ≤ Real.pi / 2 := mul_le_of_le_one_right hHalf ht.2
  have hPi : Real.pi / 2 ≤ Real.pi := by linarith only [Real.pi_pos]
  exact ⟨⟨Real.sin_nonneg_of_nonneg_of_le_pi hLower (hUpper.trans hPi), Real.sin_le_one _⟩,
    ⟨Real.cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr hHalf).trans hLower, hUpper⟩, Real.cos_le_one _⟩⟩

private theorem transfer_pair {a b c d : ℝ} (ha : a = c) (hb : b = d)
    (h : c ∈ Icc (0 : ℝ) 1 ∧ d ∈ Icc (0 : ℝ) 1) :
    a ∈ Icc (0 : ℝ) 1 ∧ b ∈ Icc (0 : ℝ) 1 :=
  ⟨ha.symm ▸ h.1, hb.symm ▸ h.2⟩

private theorem one_zero :
    (1 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (0 : ℝ) ∈ Icc (0 : ℝ) 1 :=
  ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩

private theorem clock_nonneg (g : ℝ) (hg : 0 ≤ g) : 0 ≤ 2 + g / 3 := by
  linarith only [hg]

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

private theorem theta_closed (p : ActualTwoCapAttachment x d S.completion) :
    thetaC x d n S hn anchor B p ∈ Icc (0 : ℝ) 1 := by
  have h := (thetaCutoff x d n S hn B.D (sameBandLevels x d n S hn anchor B)).range
  first
  | exact h (mem_range_self p)
  | exact h p

private theorem theta_original (p : Completion.Ambient d.disk) :
    thetaA x d n S hn anchor B p ∈ Icc (0 : ℝ) 1 := by
  have h := originalCutoff_range x d n S hn B.D (sameBandLevels x d n S hn anchor B)
  first
  | exact h (mem_range_self p)
  | exact h p

theorem closed (p : ActualTwoCapAttachment x d S.completion) :
    fC x d n S hn anchor B p ∈ Icc (0 : ℝ) 1 ∧
      gC x d n S hn anchor B p ∈ Icc (0 : ℝ) 1 :=
  entries _ (theta_closed x d n S hn anchor B p)

theorem original (p : Completion.Ambient d.disk) :
    fA x d n S hn anchor B p ∈ Icc (0 : ℝ) 1 ∧
      gA x d n S hn anchor B p ∈ Icc (0 : ℝ) 1 :=
  entries _ (theta_original x d n S hn anchor B p)

theorem incoming (p : IncomingBoundary × ℝ) :
    fIncoming x d n S hn anchor B p ∈ Icc (0 : ℝ) 1 ∧
      gIncoming x d n S hn anchor B p ∈ Icc (0 : ℝ) 1 := by
  rcases p with ⟨y,t⟩
  by_cases ht : 0 < t
  · let q : IncomingBoundary × Completion.PositiveTime := (y, ⟨t,ht⟩)
    exact transfer_pair
      (incoming_f_read x d n S hn anchor B q)
      (incoming_g_read x d n S hn anchor B q)
      (original x d n S hn anchor B (incomingPosting x d n q))
  · have ht' := (le_of_not_gt ht).trans (clock_nonneg B.gamma B.gamma_pos.le)
    have h := incoming_lower x d n S hn anchor B (y,t) ht'
    exact transfer_pair h.1 h.2 one_zero

theorem outgoing (p : OutgoingBoundary x d n × ℝ) :
    fOutgoing x d n S hn anchor B p ∈ Icc (0 : ℝ) 1 ∧
      gOutgoing x d n S hn anchor B p ∈ Icc (0 : ℝ) 1 := by
  rcases p with ⟨y,t⟩
  by_cases ht : 0 < t
  · let q : OutgoingBoundary x d n × Completion.PositiveTime := (y, ⟨t,ht⟩)
    exact transfer_pair
      (outgoing_f_read x d n S hn anchor B q)
      (outgoing_g_read x d n S hn anchor B q)
      (original x d n S hn anchor B (outgoingPosting x d n q))
  · have ht' := (le_of_not_gt ht).trans (clock_nonneg B.gamma B.gamma_pos.le)
    have h := outgoing_lower x d n S hn anchor B (y,t) ht'
    exact transfer_pair h.1 h.2 one_zero

theorem left (p : ActualIncomingNativeCap x d) :
    P043RotationIncomingCapCutoff.f x d n S hn anchor B p ∈ Icc (0 : ℝ) 1 ∧
      P043RotationIncomingCapCutoff.g x d n S hn anchor B p ∈ Icc (0 : ℝ) 1 := by
  have h := cap_shortTail_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le
  have hp := Eq.mpr (congrArg (fun A : Set (ActualIncomingNativeCap x d) => p ∈ A) h) (mem_univ p)
  rcases hp with ⟨q,rfl⟩ | ⟨q,rfl⟩
  · exact transfer_pair
      (P043RotationIncomingCapCutoff.f_cap x d n S hn anchor B q)
      (P043RotationIncomingCapCutoff.g_cap x d n S hn anchor B q)
      (closed x d n S hn anchor B (incomingProjection x d n S q))
  · exact transfer_pair
      (P043RotationIncomingCapCutoff.f_tail x d n S hn anchor B q)
      (P043RotationIncomingCapCutoff.g_tail x d n S hn anchor B q)
      (incoming x d n S hn anchor B (q.1, 2-q.2.val))

variable [NeZero n]

theorem right (hS : S.GeometryConditions) (p : ActualOutgoingAuxiliaryNativeCap x d n hn) :
    P043RotationOutgoingCapCutoff.f x d n S hn anchor B hS p ∈ Icc (0 : ℝ) 1 ∧
      P043RotationOutgoingCapCutoff.g x d n S hn anchor B hS p ∈ Icc (0 : ℝ) 1 := by
  have h := actualGG40SignedTailPosting_cover x d n hn S anchor B
  have hp := Eq.mpr (congrArg
    (fun A : Set (ActualOutgoingAuxiliaryNativeCap x d n hn) => p ∈ A) h) (mem_univ p)
  rcases hp with ⟨q,rfl⟩ | ⟨q,rfl⟩
  · exact transfer_pair
      (P043RotationOutgoingCapCutoff.f_cap x d n S hn anchor B hS q)
      (P043RotationOutgoingCapCutoff.g_cap x d n S hn anchor B hS q)
      (closed x d n S hn anchor B (outgoingProjection x d n S q))
  · exact transfer_pair
      (P043RotationOutgoingCapCutoff.f_tail x d n S hn anchor B hS q)
      (P043RotationOutgoingCapCutoff.g_tail x d n S hn anchor B hS q)
      (outgoing x d n S hn anchor B (q.1, 2-q.2.val))

#print axioms entries
#print axioms closed
#print axioms original
#print axioms incoming
#print axioms outgoing
#print axioms left
#print axioms right

end Knot036.Quadrant
