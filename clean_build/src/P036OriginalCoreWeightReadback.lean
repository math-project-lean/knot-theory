import P036OriginalCovariantCore
import I13OriginalWeightReadback

/-! The original I13 weight on the unchanged physical tensor. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.P036OriginalCoreWeightReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeCompactCore NativePositiveWeights
open KnotHolonomy.P036OriginalNativePhysicalCore
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
  {p : ℕ} (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) p)
  (w : BaseWeight (originalNativeAtlas S))

theorem physicalTensor_weight (s : OriginalCore S p R) :
    physicalTensor S R (coreEquiv R.toNativeLinearTransport w s) =
      fun q => w.val q.val • physicalTensor S R s q := by
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  have hp : (originalNativeAtlas S).projection (Sum.inr q) (regularCenter S q) = q.val :=
    congrArg Subtype.val (regularCenter_point S q)
  change (centerFrame S q).symm
      (w.val ((originalNativeAtlas S).projection (Sum.inr q) (regularCenter S q)) •
        s.val (Sum.inr q) (regularCenter S q)
          (fun j => (regularTangentEquiv S q (regularCenter S q) (regularCenter_mem S q)).symm (v j))) =
    w.val q.val • (centerFrame S q).symm
      (s.val (Sum.inr q) (regularCenter S q)
        (fun j => (regularTangentEquiv S q (regularCenter S q) (regularCenter_mem S q)).symm (v j)))
  rw [map_smul,hp]

theorem physicalTensor_inverse_weight (s : OriginalCore S p R) :
    physicalTensor S R ((coreEquiv R.toNativeLinearTransport w).symm s) =
      fun q => (w.val q.val)⁻¹ • physicalTensor S R s q :=
  physicalTensor_weight S R (reciprocal w) s

theorem physicalTensor_original_weight
    (hw : ∀ q : ASDGeometry.Complement S.completion, w.val q.val = S.weight q)
    (s : OriginalCore S p R) :
    physicalTensor S R (coreEquiv R.toNativeLinearTransport w s) =
      fun q => S.weight q • physicalTensor S R s q := by
  rw [physicalTensor_weight]
  funext q
  rw [hw]

#print axioms physicalTensor_weight
#print axioms physicalTensor_inverse_weight
#print axioms physicalTensor_original_weight
end KnotHolonomy.P036OriginalCoreWeightReadback
