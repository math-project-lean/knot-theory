import P043OriginalOutgoingCylinderTensor

/-! The inverse original outgoing chart frame reads the exact original
physical tensor. Fibre-path identification uses only equality of the two
literal physical points, and every native tangent slot is retained. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingInverseFrameRead
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapEndFrame (ActualOriginalOffAxis)
open P037OriginalFlat (InitialFibre)
open Geometry.GG24 Geometry.GG25Canonical Geometry.GG26CanonicalFibre
open P026Ordinary
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
  (s : OriginalCore S r R)

theorem physical_cast_inverse (P Q : Complement S.completion) (h : P=Q)
    (T : Fiber S.bundle Q) :
    realFibrePathIso x d S h (realFibrePathIso x d S h.symm T)=T := by
  subst Q
  rfl

theorem normal_forward_physical (p : Completion.Surface d.disk)
    (z : ActualOriginalOffAxis S.bundle (S.atlas.charts p))
    (e : ActualPulledEndCover x d S)
    (hp : e.val.2.val=coverPoint n (S.atlas.charts p).chart z)
    (v : InitialFibre x d S hS hAb anchor) :
    prescribed_regular_seed_frame x d S hS hAb anchor p z e hp v=
      (S.atlas.charts p).fiberIsometry z
        (realFibrePathIso x d S hp (actualCanonicalPhysicalFrame x d S hS hAb anchor e v)) := rfl

theorem normal_inverse_physical (p : Completion.Surface d.disk)
    (z : ActualOriginalOffAxis S.bundle (S.atlas.charts p))
    (e : ActualPulledEndCover x d S)
    (hp : e.val.2.val=coverPoint n (S.atlas.charts p).chart z)
    (T : Fiber S.bundle (coverPoint n (S.atlas.charts p).chart z)) :
    (prescribed_regular_seed_frame x d S hS hAb anchor p z e hp).symm
        ((S.atlas.charts p).fiberIsometry z T)=
      (actualCanonicalPhysicalFrame x d S hS hAb anchor e).symm
        (realFibrePathIso x d S hp.symm T) := by
  apply (prescribed_regular_seed_frame x d S hS hAb anchor p z e hp).injective
  rw [LinearIsometryEquiv.apply_symm_apply,normal_forward_physical,
    LinearIsometryEquiv.apply_symm_apply,physical_cast_inverse x d S]

theorem physicalTensor_cast (P Q : Complement S.completion) (h : P=Q) (v : Fin r→Model 4) :
    realFibrePathIso x d S h (physicalTensor S R s P v)=physicalTensor S R s Q v := by
  subst Q
  rfl

theorem normal_inverse_tensor (p : Completion.Surface d.disk)
    (z : ActualOriginalOffAxis S.bundle (S.atlas.charts p))
    (e : ActualPulledEndCover x d S)
    (hp : e.val.2.val=coverPoint n (S.atlas.charts p).chart z)
    (v : Fin r→Model 4) :
    (prescribed_regular_seed_frame x d S hS hAb anchor p z e hp).symm (s.val (.inl p) z.val v)=
      (actualCanonicalPhysicalFrame x d S hS hAb anchor e).symm
        (physicalTensor S R s e.val.2.val
          (fun a=>coverTangent n (S.atlas.charts p).chart z (v a))) := by
  have hread := physicalTensor_nativeRead S R s (.inl p) z v
  have hr : (S.atlas.charts p).fiberIsometry z
      (physicalTensor S R s (coverPoint n (S.atlas.charts p).chart z)
        (fun a=>coverTangent n (S.atlas.charts p).chart z (v a)))=
      s.val (.inl p) z.val v := by
    cases z with
    | mk zv hzv=>
      simpa only [nativeRead,originalNativeFrame,originalNativeTangent_singular,originalNativePoint,
        originalNativeProjection,coverPoint,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        ContinuousLinearEquiv.coe_coe] using hread
  apply (prescribed_regular_seed_frame x d S hS hAb anchor p z e hp).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  change s.val (.inl p) z.val v=(S.atlas.charts p).fiberIsometry z
    (realFibrePathIso x d S hp
      (actualCanonicalPhysicalFrame x d S hS hAb anchor e
        ((actualCanonicalPhysicalFrame x d S hS hAb anchor e).symm
          (physicalTensor S R s e.val.2.val
            (fun a=>coverTangent n (S.atlas.charts p).chart z (v a))))))
  rw [LinearIsometryEquiv.apply_symm_apply,physicalTensor_cast x d S R s]
  exact hr.symm

#print axioms normal_inverse_tensor
#print axioms normal_inverse_physical
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingInverseFrameRead
