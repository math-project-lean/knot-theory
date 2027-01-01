import P043RotationRetained

/-! The ordinary retained branch reads the same original physical tensor
through the existing original frame and actual parameter derivative. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192

open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOrdinary
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry996
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P026Ordinary

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r)
  (s : OriginalCore S r R)
  (q : capAttachmentOriginalPiece x d S.completion)
  (a : (retained949RegularChart x d n S q).domain)

def ordered (z : E4) : NativeOrdered 4 r AdjointModel := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let p := ordinaryPoint x d S q a z
  exact (actualOriginalFrame S.bundle p).symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
    ((physicalTensor S R s p).compContinuousLinearMap
      (fun _ => mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z))

theorem ordered_slots (z : E4) (v : Fin r → E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    ordered x d n S R s q a z v =
      (actualOriginalFrame S.bundle (ordinaryPoint x d S q a z)).symm
        (physicalTensor S R s (ordinaryPoint x d S q a z)
          (fun j => mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z (v j))) := rfl

theorem ordered_add (t : OriginalCore S r R) :
    ordered x d n S R (s+t) q a =
      ordered x d n S R s q a + ordered x d n S R t q a := by
  funext z
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [ordered_slots,physicalTensor_apply,NativeCompactCore.add_apply,
    ContinuousMultilinearMap.add_apply,map_add]
  rfl

theorem ordered_smul (c : ℝ) :
    ordered x d n S R (c • s) q a = c • ordered x d n S R s q a := by
  funext z
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [ordered_slots,physicalTensor_apply,NativeCompactCore.smul_apply,
    ContinuousMultilinearMap.smul_apply,map_smul]
  rfl

variable {β : ℝ} {q' : capAttachmentOriginalPiece x d S.completion}
  {b : (retained949RegularChart x d n S q').domain}

theorem ordinary_covariant
    (A : P026GG28OrdinaryTransitions.FixedArrow x d n S β q q' a b)
    (z : E4) (hz : z ∈ A.base.source) (v : Fin r → E4) :
    ordered x d n S R s q' b (A.base z) (fun j => fderiv ℝ A.base z (v j)) =
      A.transition z (ordered x d n S R s q a z v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  simp only [ordered_slots]
  rw [A.point_derivative z hz,A.point_eq z hz]
  rfl

variable {hn : 0 < n} {p : Completion.Surface d.disk}
  {pa : retained949Domain x d n S p}

theorem retained_ordinary_covariant
    (A : P026GG28RetainedOrdinary.FixedArrow x d n S hn β p pa q a)
    (z : E4) (hz : z ∈ A.base.source) (v : Fin r → E4) :
    ordered x d n S R s q a (A.base z) (fun j => fderiv ℝ A.base z (v j)) =
      A.transition z (P043RotationRetained.ordered x d n S p pa R s z v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let w := A.sourcePoint z hz
  have hread := physicalTensor_nativeRead S R s (.inl p) w
    (fun j => A.sourceGauge.symm (v j))
  have hslot : (fun j => mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) (A.base z)
      (fderiv ℝ A.base z (v j))) =
      (fun j => coverTangent n (S.atlas.charts p).chart w (A.sourceGauge.symm (v j))) := by
    funext j
    exact P026RetainedOrdinaryDifferential.true_point_derivative A z hz (v j)
  rw [ordered_slots,hslot]
  have hf := actualRetainedFrame_inverse_read S.bundle (S.atlas.charts p) w
    (s.val (.inl p) w.val (fun j => A.sourceGauge.symm (v j)))
  have hphysical : ((S.atlas.charts p).fiberIsometry w).symm
      (s.val (.inl p) w.val (fun j => A.sourceGauge.symm (v j))) =
      physicalTensor S R s (coverPoint n (S.atlas.charts p).chart w)
        (fun j => coverTangent n (S.atlas.charts p).chart w (A.sourceGauge.symm (v j))) := by
    apply (S.atlas.charts p).fiberIsometry w |>.injective
    simpa only [LinearIsometryEquiv.apply_symm_apply,nativeRead,originalNativeFrame,
      originalNativeTangent_singular,originalNativePoint,originalNativeProjection,coverPoint,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv,ContinuousLinearEquiv.coe_coe]
      using hread.symm
  rw [hphysical] at hf
  have hp := A.point_eq z hz
  change coverPoint n (S.atlas.charts p).chart w = ordinaryPoint x d S q a (A.base z) at hp
  rw [hp] at hf
  apply (actualOriginalFrame S.bundle (ordinaryPoint x d S q a (A.base z))).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact hf.symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOrdinary
