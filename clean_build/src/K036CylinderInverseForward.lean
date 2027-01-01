import K036CylinderForwardDeep

set_option linter.unusedSectionVars false

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

section K036ReusedSlice0
section P043SourceWholeInverseAssemblyPart2


/-! Literal source/inverse helper assembly; original file scopes are isolated below. -/

/-! Original helper P043OriginalOutgoingSourceRoundtrip; exact post-import bytes follow. -/
section SourceAssemblyPart1

/-! Both actual outgoing SOURCE g-column compositions. The canonical
physical frame and genuine posting differential cancel in every slot;
the whole native result is the square of the original cutoff. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingSourceRoundtrip
open Geometry.GG41Product
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037SameWitness P037ActualNative P039FlatSignedSource
open P043RotationNativeCoordinates P043RotationPhysicalCutoff
open P043OriginalOutgoingInverseGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P026Ordinary
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
  (delta mu : ℝ)
local notation "Y" => OutgoingBoundary x d n
local instance reverseOrderSpace : T2Space Y := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance reverseOrderAtlas : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "J" => OutgoingNativeProductModel
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "cv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "O" => P043OriginalOutgoingCylinderLocal.known x d n
local notation "channel" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu
local notation "forward" => P043OriginalOutgoingPhysicalForward.sourceLinear x d n S hS hAb pos anchor hn w D26 R1 delta mu
local notation "backward" => P043OriginalOutgoingPhysicalInverse.sourceLinear x d n S hS hAb pos anchor hn w D26 R1 delta mu
local notation "liftCore" => P043OriginalOutgoingPhysicalInverse.liftCore x d n S hS hAb anchor hn w D26 delta mu
local notation "g" => gOutgoing x d n S hn anchor w.B

private theorem scaled_frame_roundtrip {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (e : A ≃ₗᵢ[ℝ] B) (r : ℝ) (b : B) :
    r • e (r • e.symm b) = r^2 • b := by
  rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul, pow_two]

theorem inverse_forward_deep (s : OriginalCore S 1 R1) (p : deep x d n) (v : Fin 1→Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    physicalTensor S R1 (backward (forward s)) (posting x d n S p) v=
      (g p.val)^2 • physicalTensor S R1 s (posting x d n S p) v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let a := activePoint x d n p
  let e := derivative x d n hn S hS anchor w.B p
  let frame := P043OriginalOutgoingCylinderTensor.physicalFrame x d n S hS hAb anchor a
  let u : Fin 1 → BoundaryCoord × ℝ := fun i => e.symm (v i)
  have hSlot (i : Fin 1) :
      mfderiv J (𝓡 4) (P043OriginalOutgoingCylinderTensor.point x d n S) a (u i) = v i :=
    (derivative_read x d n hn S hS anchor w.B p (u i)).symm.trans
      (e.apply_symm_apply (v i))
  have hInput := funext hSlot
  let hRegular :=
    (P043OriginalOutgoingCylinderTensor.regularTensor_apply x d n S hS hAb anchor R1 s a u).trans
      (congrArg (fun z : Fin 1 → Model 4 =>
        frame.symm (physicalTensor S R1 s (posting x d n S p) z)) hInput)
  let hForward :=
    (forward_tangent_deep x d n S hS hAb pos anchor hn w D26 R1 delta mu s p u).trans
      (congrArg (fun t => g p.val • t) hRegular)
  let hBackward := P043OriginalOutgoingPhysicalInverse.sourceLinear_deep
    x d n S hS hAb pos anchor hn w D26 R1 delta mu (forward s) p v
  exact hBackward.trans
    ((congrArg (fun t => g p.val • frame t) hForward).trans
      (scaled_frame_roundtrip frame (g p.val) (physicalTensor S R1 s (posting x d n S p) v)))

theorem inverse_forward_outside (s : OriginalCore S 1 R1)
    (q : Complement S.completion) (hq : q∉range (posting x d n S)) :
    physicalTensor S R1 (backward (forward s)) q=0 :=
  P043OriginalOutgoingPhysicalInverse.sourceLinear_outside x d n S hS hAb pos anchor hn w D26 R1
    delta mu (forward s) q hq

#print axioms inverse_forward_deep
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingSourceRoundtrip

end
end SourceAssemblyPart1
end P043SourceWholeInverseAssemblyPart2
end K036ReusedSlice0
