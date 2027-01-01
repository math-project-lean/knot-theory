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
local instance directOrderSpace : T2Space Y := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance directOrderAtlas : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "J" => OutgoingNativeProductModel
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "cv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "O" => P043OriginalOutgoingCylinderLocal.known x d n
local notation "channel" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu
local notation "forward" => P043OriginalOutgoingPhysicalForward.sourceLinear x d n S hS hAb pos anchor hn w D26 R1 delta mu
local notation "backward" => P043OriginalOutgoingPhysicalInverse.sourceLinear x d n S hS hAb pos anchor hn w D26 R1 delta mu
local notation "liftCore" => P043OriginalOutgoingPhysicalInverse.liftCore x d n S hS hAb anchor hn w D26 delta mu
local notation "g" => gOutgoing x d n S hn anchor w.B

private theorem scaled_frame_inverse_roundtrip {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (e : A ≃ₗᵢ[ℝ] B) (r : ℝ) (a : A) :
    r • e.symm (r • e a) = r^2 • a := by
  rw [map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul, pow_two]

theorem forward_inverse_deep (s : (channel).SourceCore) (p : deep x d n) (v : Fin 1→BoundaryCoord×ℝ) :
    tangent x d S hS hAb anchor J C cv (liftCore (forward (backward s))) p.val v=
      (g p.val)^2 • tangent x d S hS hAb anchor J C cv (liftCore s) p.val v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let a := activePoint x d n p
  let e := derivative x d n hn S hS anchor w.B p
  let frame := P043OriginalOutgoingCylinderTensor.physicalFrame x d n S hS hAb anchor a
  let u : Fin 1 → Model 4 := fun i =>
    mfderiv J (𝓡 4) (P043OriginalOutgoingCylinderTensor.point x d n S) a (v i)
  have hSlot (i : Fin 1) : e.symm (u i) = v i :=
    (congrArg (fun z : Model 4 => e.symm z)
      (derivative_read x d n hn S hS anchor w.B p (v i)).symm).trans
      (e.symm_apply_apply (v i))
  have hInput := funext hSlot
  let hBackward :=
    (P043OriginalOutgoingPhysicalInverse.sourceLinear_deep
      x d n S hS hAb pos anchor hn w D26 R1 delta mu s p u).trans
        (congrArg (fun z : Fin 1 → BoundaryCoord × ℝ =>
          g p.val • frame (tangent x d S hS hAb anchor J C cv (liftCore s) p.val z)) hInput)
  let hForward :=
    (forward_tangent_deep x d n S hS hAb pos anchor hn w D26 R1 delta mu (backward s) p v).trans
      (congrArg (fun t => g p.val • t)
        (P043OriginalOutgoingCylinderTensor.regularTensor_apply
          x d n S hS hAb anchor R1 (backward s) a v))
  exact hForward.trans
    ((congrArg (fun t => g p.val • frame.symm t) hBackward).trans
      (scaled_frame_inverse_roundtrip frame (g p.val)
        (tangent x d S hS hAb anchor J C cv (liftCore s) p.val v)))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingSourceRoundtrip

end
end SourceAssemblyPart1
end P043SourceWholeInverseAssemblyPart2
end K036ReusedSlice0
