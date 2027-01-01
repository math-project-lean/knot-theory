import Incoming773NativeFibre
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceNativeComplexCover
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam



theorem incoming773_native_saturation (A : Set (IncomingNativeFilledSeam x d n))
    (sat : (fun z : IncomingNativeFilledSeam x d n=>z.val.1) ⁻¹'
      ((fun z : IncomingNativeFilledSeam x d n=>z.val.1) '' A)=A) :
    incomingNativeBallMap n ⁻¹' (incomingNativeBallMap n '' (incoming773LiftPoint x d n '' A))=
      incoming773LiftPoint x d n '' A := by
  apply Set.Subset.antisymm _ (Set.subset_preimage_image _ _)
  rintro b ⟨w,⟨z,hz,rfl⟩,eq⟩
  have he : incomingNativeBallMap n b=incomingAttachmentCapPoint x d z.val.1 := by
    rw [←eq,incoming773LiftPoint_projection]
  obtain ⟨w,par,lift⟩ := incoming773_lift_full_fibre x d n z b he
  refine ⟨w,?_,lift⟩
  rw [←sat]
  exact ⟨z,hz,par.symm⟩
#print axioms incoming773_native_saturation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
