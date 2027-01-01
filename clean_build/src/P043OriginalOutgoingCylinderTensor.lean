import P043OriginalOutgoingEndPosting
import P043OriginalParallelFrame
import P053E29RawOriginalNativePhysicalCore
import P043RotationPhysicalCutoff

/-! The literal original outgoing physical tensor at every positive end
time. Its colour map is the actual GG24 canonical physical frame on the
same pulled end cover, with no replacement gauge or chosen extension. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingCylinderTensor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapEndFrame
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open Geometry.GG22 Geometry.GG24 Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open P037OriginalFlat P037OriginalProduct P026Ordinary P043RotationPhysicalCutoff
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
local notation "Y" => OutgoingBoundary x d n
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "J" => 𝓘(ℝ,BoundaryCoord).prod 𝓘(ℝ,ℝ)
local notation "VT" => BoundaryCoord×ℝ
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

def active : TopologicalSpace.Opens (Y×ℝ) :=
  ⟨(outgoingRegularBoundaryOpen x d n : Set Y)×ˢIoi 0,
    (outgoingRegularBoundaryOpen x d n).isOpen.prod isOpen_Ioi⟩

def parameter (p : active x d n) : outgoingRegularBoundaryOpen x d n×Completion.PositiveTime :=
  (⟨p.val.1,p.property.1⟩,⟨p.val.2,p.property.2⟩)

theorem parameter_smooth : ContMDiff J J ∞ (parameter x d n) := by
  apply ContMDiff.prodMk
  · apply (ContMDiff.subtypeVal_comp_iff (outgoingRegularBoundaryOpen x d n) _).mp
    exact (contMDiff_subtype_val (U:=active x d n)).fst
  · apply (ContMDiff.subtypeVal_comp_iff _ _).mp
    exact (contMDiff_subtype_val (U:=active x d n)).snd

def posting (p : active x d n) : ActualPulledEndCover x d S :=
  P043OriginalOutgoingEndPosting.nativePosting x d n S (parameter x d n p)

def point (p : active x d n) : Complement S.completion := (posting x d n S p).val.2.val

theorem point_eq_source (p : active x d n) :
    point x d n S p=outgoingSourcePoint x d n S (parameter x d n p) := by
  apply Subtype.ext
  exact P043OriginalOutgoingEndPosting.nativePosting_read x d n S (parameter x d n p)

theorem point_smooth :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiff J (𝓡 4) ∞ (point x d n S) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have he : point x d n S=outgoingSourcePoint x d n S ∘ parameter x d n :=
    funext (point_eq_source x d n S)
  rw [he]
  exact (outgoingSourcePoint_smooth x d n (NeZero.pos n) S).comp (parameter_smooth x d n)

theorem point_mem (p : active x d n) : (point x d n S p).val∈actualEndOpen S.completion true :=
  (posting x d n S p).val.2.property

def physicalFrame (p : active x d n) : V0≃ₗᵢ[ℝ]Fiber S.bundle (point x d n S p) :=
  actualCanonicalPhysicalFrame x d S hS hAb anchor (posting x d n S p)

def endConstant : V0≃ₗᵢ[ℝ]AdjointModel :=
  (actualInitialEndFrame x d S hS hAb anchor).trans
    (actualBoundaryPathAction x d S hAb (actualInitialBoundaryPath x d S hS hAb anchor))

def boundaryCover (p : active x d n) : ActualBoundaryCover x d n :=
  (outgoingRegularBoundaryEquiv x d n).symm (parameter x d n p).1

def endFrame (p : active x d n) : V0≃ₗᵢ[ℝ]AdjointModel :=
  (endConstant x d n S hS hAb anchor).trans
    (actualChosenCoverModelFrame x d S hAb (boundaryCover x d n p))

/-- Both preserved end-frame constructions read the literal same
original end coefficient. Equality is checked on their actual columns. -/
theorem original_endFrame_eq (q : Complement S.completion)
    (hq : q.val∈actualEndOpen S.completion true) :
    Geometry.GG21PhysicalCoefficient.originalAdjointEndFrame S.bundle true q hq=
      actualEndAdjointFrame S.bundle true q hq := by
  apply LinearIsometryEquiv.ext
  intro A
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  change AdjointFiber.toEnd SU2Model
      (Geometry.GG21PhysicalCoefficient.originalAdjointEndFrame S.bundle true q hq A) v=
    AdjointFiber.toEnd SU2Model (actualEndAdjointFrame S.bundle true q hq A) v
  rw [Geometry.GG21PhysicalCoefficient.originalAdjointEndFrame_column]
  change KnotHolonomy.ContractRevision20261020.NativeEndAdjointConnection.nativeEndAdjointValue
    S.bundle true q A v=_
  exact nativeEndAdjointValue_eq_actualFrame S.bundle true q hq A v

theorem physicalFrame_end (p : active x d n) :
    physicalFrame x d n S hS hAb anchor p=
      (endFrame x d n S hS hAb anchor p).trans
        (actualEndAdjointFrame S.bundle true (point x d n S p) (point_mem x d n S p)).symm := by
  rw [physicalFrame,actualCanonicalPhysicalFrame.eq_1]
  change (endFrame x d n S hS hAb anchor p).trans
      (Geometry.GG21PhysicalCoefficient.originalAdjointEndFrame S.bundle true
        (point x d n S p) (point_mem x d n S p)).symm=_
  rw [original_endFrame_eq x d n S]

def inverseColour (p : active x d n) : AdjointModel→L[ℝ]V0 :=
  ((actualOriginalFrame S.bundle (point x d n S p)).trans
    (physicalFrame x d n S hS hAb anchor p).symm).toContinuousLinearEquiv.toContinuousLinearMap

theorem inverseColour_end (p : active x d n) :
    inverseColour x d n S hS hAb anchor p=
      (endFrame x d n S hS hAb anchor p).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (actualGlobalToEndFrame S.bundle true (point x d n S p)).toContinuousLinearEquiv.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro v
  change (physicalFrame x d n S hS hAb anchor p).symm (actualOriginalFrame S.bundle (point x d n S p) v)=
    (endFrame x d n S hS hAb anchor p).symm (actualGlobalToEndFrame S.bundle true (point x d n S p) v)
  rw [physicalFrame_end,actualGlobalToEndFrame_read S.bundle true _ (point_mem x d n S p)]
  rfl

variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
  (s : OriginalCore S r R)

def regularTensor (p : active x d n) : ContinuousMultilinearMap ℝ (fun _ : Fin r=>VT) V0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (physicalFrame x d n S hS hAb anchor p).symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
    ((physicalTensor S R s (point x d n S p)).compContinuousLinearMap
      (fun _=>mfderiv J (𝓡 4) (point x d n S) p))

theorem regularTensor_apply (p : active x d n) (v : Fin r→VT) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    regularTensor x d n S hS hAb anchor R s p v=
      (physicalFrame x d n S hS hAb anchor p).symm
        (physicalTensor S R s (point x d n S p)
          (fun a=>mfderiv J (𝓡 4) (point x d n S) p (v a))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  rfl

theorem regularTensor_inverseColour (p : active x d n) (v : Fin r→VT) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    regularTensor x d n S hS hAb anchor R s p v=
      inverseColour x d n S hS hAb anchor p
        ((actualOriginalFrame S.bundle (point x d n S p)).symm
          (physicalTensor S R s (point x d n S p)
            (fun a=>mfderiv J (𝓡 4) (point x d n S) p (v a)))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  rw [regularTensor_apply]
  change _=(physicalFrame x d n S hS hAb anchor p).symm
    (actualOriginalFrame S.bundle (point x d n S p)
      ((actualOriginalFrame S.bundle (point x d n S p)).symm _))
  rw [LinearIsometryEquiv.apply_symm_apply]

variable (hn : 0<n) (B : GG41OriginalSelection x d n S hn anchor)

def tensor (p : Y×ℝ) : ContinuousMultilinearMap ℝ (fun _ : Fin r=>VT) V0 := by
  classical
  exact if hp : p∈active x d n then
    gOutgoing x d n S hn anchor B p • regularTensor x d n S hS hAb anchor R s ⟨p,hp⟩
  else 0

theorem tensor_active (p : active x d n) :
    tensor x d n S hS hAb anchor R s hn B p.val=
      gOutgoing x d n S hn anchor B p.val • regularTensor x d n S hS hAb anchor R s p := by
  classical
  simp only [tensor,dif_pos p.property]

theorem tensor_low (p : Y×ℝ) (hp : p.2≤2+B.gamma/3) :
    tensor x d n S hS hAb anchor R s hn B p=0 := by
  classical
  unfold tensor
  split_ifs
  · rw [(outgoing_lower x d n S hn anchor B p hp).2]
    apply ContinuousMultilinearMap.ext
    intro v
    exact zero_smul ℝ _
  · rfl

#print axioms point_smooth
#print axioms physicalFrame_end
#print axioms tensor_low
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingCylinderTensor
