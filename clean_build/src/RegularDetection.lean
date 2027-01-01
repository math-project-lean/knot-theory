import FrameTransfer
import AlignedCharts
import NativePairNorm
import K036SourceInverse
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm
/-! Recover the physical self-duality equation from any compatible chart. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 9100
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace Knot036.Return
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261020 NativeMetricCoordinates NativeCovariantCalculus
open Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open P037OriginalProduct P037OriginalFlat P037ActualNative P037ProductCalibration
open P037Matching P037Hodge P037BandFields P037OrientedCharts P037OrientedMetric
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers

open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeInvolution
open KnotHolonomy.P036OriginalNativeHodgeOperator
open KnotHolonomy.P036OriginalNativeHodgeData
open KnotHolonomy.P036NativeLocalSmoothPullback
open KnotHolonomy.P036LocalSmoothDescent
open KnotHolonomy.P036NativeChartGlobalization
open P043AlternatingTwoProjection
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 2)
    (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 2)
local notation "A" => originalNativeAtlas S
local notation "alt" => P043RotationAlternatingCore.core (A) (OriginalNativeColour S)
  (originalNativeAdjoint S) R2 Ra

theorem regular_dense (i : OriginalNativeChart S) :
    (A).domain i ⊆ closure ((A).domain i ∩ originalNativeOffAxisSet S i) :=
  originalNativeOpenSource_subset_closure_offAxis S i ((A).domain_open i) (Subset.refl _)

theorem original_ext {r : ℕ} (R : NativeOrderedTensorData (originalNativeAtlas S)
    (OriginalNativeColour S) (originalNativeAdjoint S) r) (a b : OriginalCore S r R)
    (he : ∀ p, physicalTensor S R a p = physicalTensor S R b p) : a = b := by
  apply NativeCompactCore.ext_on
  intro i z hz
  have hs : EqOn (a.val i) (b.val i) ((A).domain i ∩ originalNativeOffAxisSet S i) := by
    intro y hy
    let p : OriginalNativeOffAxis S i := ⟨y,hy.2⟩
    apply ContinuousMultilinearMap.ext
    intro v
    have eq := funext he
    exact (physicalTensor_nativeRead S R a i p v).symm.trans
      ((congrArg (fun t => nativeRead S t i p v) eq).trans (physicalTensor_nativeRead S R b i p v))
  exact hs.of_subset_closure (NativeCompactCore.core_smooth a i).continuousOn
    (NativeCompactCore.core_smooth b i).continuousOn inter_subset_left (regular_dense S i) hz

include R2 in
theorem self_dual (s : OriginalAlternatingCore S Ra)
    (h : ∀ p, hodgeAt S.completion S.metricData.metric p (physicalAlternating S Ra s p) =
           physicalAlternating S Ra s p) : s ∈ SelfDualCore S hS Ra := by
  apply P043NativeDenseHodge.selfDual (A) (OriginalNativeColour S) (originalNativeAdjoint S)
    Ra (KnotHolonomy.P036OriginalNativeHodgeData.hodge S hS)
    (originalNativeOffAxisSet S) (regular_dense S) s
  intro i z hz hreg
  let y : OriginalNativeOffAxis S i := ⟨z,hreg⟩
  have hv := nativeFormAt_physicalAlternating S Ra R2 s i y
  have he := star_actualHodge S hS i y (physicalAlternating S Ra s (originalNativePoint S i y))
  have h' := congrArg (nativeFormAt S i y) (h (originalNativePoint S i y))
  exact (congrArg (KnotHolonomy.P036OriginalNativeHodgeOperator.star S i z) hv.symm).trans
    (he.trans (h'.trans hv))


def physicalSD (s : OriginalCore S 2 R2) : Prop :=
  ∀ p : Complement S.completion, ∃ F : TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] Fiber S.bundle p,
    physicalTensor S R2 s p = F.toContinuousMultilinearMap ∧
      hodgeAt S.completion S.metricData.metric p F = F

theorem project_regular (s : OriginalCore S 2 R2) (h : physicalSD S R2 s)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) :
    (((alt) s).val i z.val).toContinuousMultilinearMap = s.val i z.val := by
  obtain ⟨F,hF,_⟩ := h (originalNativePoint S i z)
  have hh : s.val i z.val = (nativeFormAt S i z F).toContinuousMultilinearMap := by
    apply ContinuousMultilinearMap.ext
    intro a
    refine (physicalTensor_nativeRead S R2 s i z a).symm.trans ?_
    unfold nativeRead
    rw [hF]
    rfl
  change (project (s.val i z.val)).toContinuousMultilinearMap = s.val i z.val
  rw [hh,project_alternating]

theorem ordered_project (s : OriginalCore S 2 R2) (h : physicalSD S R2 s) :
    NativeTargetJets.alternatingCoreToOrdered Ra R2 ((alt) s) = s := by
  let a := NativeTargetJets.alternatingCoreToOrdered Ra R2 ((alt) s)
  apply NativeCompactCore.ext_on
  intro i z hz
  have hs : EqOn (a.val i) (s.val i) ((A).domain i ∩ originalNativeOffAxisSet S i) := by
    intro y hy
    exact project_regular S Ra R2 s h i ⟨y,hy.2⟩
  exact hs.of_subset_closure (NativeCompactCore.core_smooth a i).continuousOn
    (NativeCompactCore.core_smooth s i).continuousOn inter_subset_left (regular_dense S i) hz

theorem project_sd (s : OriginalCore S 2 R2) (h : physicalSD S R2 s) :
    (alt) s ∈ SelfDualCore S hS Ra := by
  apply self_dual S hS Ra R2
  intro p
  obtain ⟨F,hF,hs⟩ := h p
  have he := physicalTensor_orderedAlternating S Ra R2 ((alt) s) p
  rw [ordered_project S Ra R2 s h,hF] at he
  have hf : F = physicalAlternating S Ra ((alt) s) p := by
    apply ContinuousAlternatingMap.ext
    intro v
    exact congrArg (fun T => T v) he
  rw [← hf]
  exact hs

def originalTarget (s : OriginalCore S 2 R2) (h : physicalSD S R2 s) : SelfDualCore S hS Ra :=
  ⟨(alt) s, project_sd S hS Ra R2 s h⟩

#print axioms original_ext
#print axioms self_dual
#print axioms ordered_project
#print axioms project_sd
#print axioms originalTarget
end Knot036.Return
end
