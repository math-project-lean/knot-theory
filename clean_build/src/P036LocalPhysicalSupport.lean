import P036LocalPhysicalDescent

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 250000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.P036LocalPhysicalDescent
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P036OriginalNativePhysicalCore
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) {r : ℕ}
variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) r)
local notation "A" => originalNativeAtlas S
local notation "W" => ASDAdjoint.AdjointModel

theorem chartTensor_zero_outside (i : OriginalNativeChart S)
    (f : Model 4 → NativeOrdered 4 r W) (K : Set (Model 4))
    (hSupport : tsupport f ⊆ K)
    (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∉ (A).projection i '' K) :
    chartTensor S R i f q = 0 := by
  classical
  have hc : chartCenterValues S R i f q = 0 := by
    by_cases h : ∃ z : OriginalNativeOffAxis S i, originalNativePoint S i z = q
    · have hz : f h.choose.val = 0 := by
        by_contra hn
        have hK : h.choose.val ∈ K := hSupport (subset_closure hn)
        exact hq ⟨h.choose.val,hK,congrArg Subtype.val h.choose_spec⟩
      simp only [chartCenterValues, dif_pos h, hz]
      exact (R.overlap (centerArrow S i h.choose q) h.choose.val).map_zero
    · simp only [chartCenterValues, dif_neg h]
  apply ContinuousMultilinearMap.ext
  intro v
  change (KnotHolonomy.P036OriginalNativePhysicalCore.centerFrame S q).symm
    (chartCenterValues S R i f q
      (fun j => (regularTangentEquiv S q (regularCenter S q) (regularCenter_mem S q)).symm (v j))) = 0
  rw [hc]
  change (KnotHolonomy.P036OriginalNativePhysicalCore.centerFrame S q).symm 0 = 0
  exact map_zero _

theorem chartTensor_projection_support_compact (i : OriginalNativeChart S)
    (K : Set (Model 4)) (hK : IsCompact K) (hKU : K ⊆ (A).domain i) :
    IsCompact ((A).projection i '' K) :=
  hK.image_of_continuousOn (((A).projection_continuous i).mono hKU)

#print axioms chartTensor_zero_outside
#print axioms chartTensor_projection_support_compact
end KnotHolonomy.P036LocalPhysicalDescent
