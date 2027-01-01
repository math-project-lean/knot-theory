import P043CapOutgoingFieldRead
import P043SourceLocalInversePhysicalEndsAssembly
set_option linter.unusedSectionVars false

/-! Exact preserved original physical-end section; every remaining section is mandatory in the final aggregator. -/

section P043SourceLocalInverseAssemblyPart4
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

section SourceAssemblyPart11


/-! Exact ungauged incoming readback of the genuine inverse g column,
and injectivity of reading through the actual physical derivative. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingInverseRead
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037SameWitness P037ActualNative P039FlatSignedSource
open P043RotationNativeCoordinates P043RotationPhysicalCutoff
open P043OriginalIncomingInverseGeometry P043OriginalIncomingCylinderTensor
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry P026Ordinary
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
  (delta mu : ℝ)
local notation "J" => SphereTimeModel
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "cv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "channel" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu
local notation "backward" => P043OriginalIncomingPhysicalInverse.sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu
local notation "liftCore" => P043OriginalIncomingPhysicalInverse.liftCore x d n S hS hAb anchor hn w D26 delta mu

p043_incoming_canonical_observe "physical_ends_061"
theorem regularTensor_deep (s : (channel).SourceCore) (p : deep) (v : Fin 1→Model 3×ℝ) :
    regularTensor x d n S hS hAb anchor hR tau R1 (backward s) (activePoint p) v=
      gIncoming x d n S hn anchor w.B p.val •
        tangent x d S hS hAb anchor J C cv (liftCore s) p.val v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hRegular := regularTensor_apply x d n S hS hAb anchor hR tau R1
    (backward s) (activePoint p) v
  have hDeep := P043OriginalIncomingPhysicalInverse.sourceLinear_deep
    x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu s p
    (fun a => mfderiv J (𝓡 4) (point x d n S) (activePoint p) (v a))
  have hWrapped := congrArg
    (fun tensorValue => inverseColour x d n S hS hAb anchor hR tau (activePoint p)
      ((actualOriginalFrame S.bundle (posting n x d S p)).symm tensorValue)) hDeep
  refine hRegular.trans (hWrapped.trans ?_)
  have hv : (fun a=>(derivative n x d S hS hn p).symm
      (mfderiv J (𝓡 4) (point x d n S) (activePoint p) (v a)))=v := by
    funext a
    rw [←derivative_read n x d S hS hn p,ContinuousLinearEquiv.symm_apply_apply]
  let c : ℝ := gIncoming x d n S hn anchor w.B p.val
  let z : InitialFibre x d S hS hAb anchor :=
    tangent x d S hS hAb anchor J C cv (liftCore s) p.val
      (fun a=>(derivative n x d S hS hn p).symm
        (mfderiv J (𝓡 4) (point x d n S) (activePoint p) (v a)))
  have hFrameSmul := LinearIsometryEquiv.map_smul
    (e := (actualOriginalFrame S.bundle (posting n x d S p)).symm) c
    (actualOriginalFrame S.bundle (posting n x d S p)
      (colour n x d S hS hAb anchor hR tau p z))
  have hFrameCancel := LinearIsometryEquiv.symm_apply_apply
    (actualOriginalFrame S.bundle (posting n x d S p))
    (colour n x d S hS hAb anchor hR tau p z)
  have hFrame := hFrameSmul.trans
    (congrArg (fun A : AdjointModel => c • A) hFrameCancel)
  have hOuter := congrArg
    (inverseColour x d n S hS hAb anchor hR tau (activePoint p)) hFrame
  have hRead := (colourInverse_read n x d S hS hAb anchor hR tau p
    (c • colour n x d S hS hAb anchor hR tau p z)).symm
  have hColourSmul := ContinuousLinearEquiv.map_smul
    (colourInverse n x d S hS hAb anchor hR tau p) c
    ((colourInverse n x d S hS hAb anchor hR tau p).symm z)
  have hColourCancel := ContinuousLinearEquiv.apply_symm_apply
    (colourInverse n x d S hS hAb anchor hR tau p) z
  have hTangent := congrArg
    (fun a : Fin 1→Model 3×ℝ =>
      tangent x d S hS hAb anchor J C cv (liftCore s) p.val a) hv
  exact hOuter.trans (hRead.trans (hColourSmul.trans
    ((congrArg (fun a : InitialFibre x d S hS hAb anchor => c • a) hColourCancel).trans
      (congrArg (fun a : InitialFibre x d S hS hAb anchor => c • a) hTangent))))

p043_incoming_canonical_observe "physical_ends_062"
theorem physical_eq_of_regular (s t : OriginalCore S 1 R1) (p : deep)
    (he : ∀ v : Fin 1→Model 3×ℝ,
      regularTensor x d n S hS hAb anchor hR tau R1 s (activePoint p) v=
      regularTensor x d n S hS hAb anchor hR tau R1 t (activePoint p) v) :
    physicalTensor S R1 s (posting n x d S p)=physicalTensor S R1 t (posting n x d S p) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hn : 0<n := Nat.pos_of_ne_zero (NeZero.ne n)
  apply ContinuousMultilinearMap.ext
  intro v
  have h := he (fun a=>(derivative n x d S hS hn p).symm (v a))
  rw [regularTensor_apply,regularTensor_apply] at h
  have hv : (fun a=>mfderiv J (𝓡 4) (point x d n S) (activePoint p)
      ((derivative n x d S hS hn p).symm (v a)))=v := by
    funext a
    rw [←derivative_read n x d S hS hn p,ContinuousLinearEquiv.apply_symm_apply]
  rw [hv,←colourInverse_read,←colourInverse_read] at h
  exact (actualOriginalFrame S.bundle (posting n x d S p)).symm.injective
    ((colourInverse n x d S hS hAb anchor hR tau p).injective h)

#print axioms regularTensor_deep
#print axioms physical_eq_of_regular
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingInverseRead

end
end SourceAssemblyPart11

end P043SourceLocalInverseAssemblyPart4
