import P037OriginalProductMetric
import P026OriginalEndFrame
import P053E29RawOriginalNativePhysicalCore
import P043RotationPhysicalCutoff
import P043InitialFibreInstances

/-! The literal regular physical reading of the original A tensor in the
incoming cylinder, at every positive end time. The P012 boundary gauge is
evaluated at one actual retained reference time; it is independent of
that clock by the preserved original clock theorem. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingCylinderTensor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapEndFrame
open SourceActualIncomingBallNative001
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037OriginalProduct P026Ordinary P043RotationPhysicalCutoff
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local notation "J" => (𝓡 3).prod 𝓘(ℝ,ℝ)
local notation "VT" => Model 3×ℝ
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

def active : TopologicalSpace.Opens (UnitS3×ℝ) :=
  ⟨(KnotHolonomy.Family.KnotComplement.complementOpen unknotRepresentative : Set UnitS3)×ˢIoi 0,
    (KnotHolonomy.Family.KnotComplement.complementOpen unknotRepresentative).isOpen.prod isOpen_Ioi⟩

def parameter (p : active) :
    KnotHolonomy.Family.KnotComplement.Complement unknotRepresentative×Completion.PositiveTime :=
  (⟨p.val.1,p.property.1⟩,⟨p.val.2,p.property.2⟩)

theorem parameter_smooth : ContMDiff J J ∞ parameter := by
  apply ContMDiff.prodMk
  · apply (ContMDiff.subtypeVal_comp_iff
      (KnotHolonomy.Family.KnotComplement.complementOpen unknotRepresentative) _).mp
    exact (contMDiff_subtype_val (U:=active)).fst
  · apply (ContMDiff.subtypeVal_comp_iff _ _).mp
    exact (contMDiff_subtype_val (U:=active)).snd

def point (p : active) : Complement S.completion := incomingSourcePoint x d n S (parameter p)

theorem point_smooth :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiff J (𝓡 4) ∞ (point x d n S) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (incomingSourcePoint_smooth x d n S).comp parameter_smooth

theorem point_mem (p : active) : (point x d n S p).val∈actualEndOpen S.completion false :=
  ⟨((incomingNativeSphereMap n p.val.1),⟨p.val.2,p.property.2⟩),rfl⟩

variable (tau : capAttachmentTimeOpen x d)

def reference (p : active) : Geometry.P012IncomingFrame.IncomingPuncturedCollarParameters x d :=
  ((parameter p).1,tau)

theorem reference_smooth : ContMDiff J J ∞ (reference x d tau) :=
  parameter_smooth.fst.prodMk contMDiff_const

def inverseColour (p : active) : AdjointModel→L[ℝ]V0 :=
  (initialFrame S hS hAb anchor).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((Geometry.P012IncomingFrame.inverseOperator x d S hS anchor hR hAb (reference x d tau p)).comp
      (actualGlobalToEndFrame S.bundle false (point x d n S p)).toContinuousLinearEquiv.toContinuousLinearMap)

theorem inverseColour_smooth : ContMDiff J 𝓘(ℝ,AdjointModel→L[ℝ]V0) ∞
    (inverseColour x d n S hS hAb anchor hR tau) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro p
  have hglobal := (actualGlobalToEndFrame_smoothAt S.bundle S.adjoint false
    (point x d n S p) (point_mem x d n S p)).comp p (point_smooth x d n S p)
  have hinverse := ((Geometry.P012IncomingFrame.inverseOperator_smooth x d S hS anchor hR hAb).comp
    (reference_smooth x d tau)) p
  exact contMDiffAt_const.clm_comp (hinverse.clm_comp hglobal)

variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
  (s : OriginalCore S r R)

def regularTensor (p : active) : ContinuousMultilinearMap ℝ (fun _ : Fin r=>VT) V0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (inverseColour x d n S hS hAb anchor hR tau p).compContinuousMultilinearMap
    ((actualOriginalFrame S.bundle (point x d n S p)).symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
      ((physicalTensor S R s (point x d n S p)).compContinuousLinearMap
        (fun _=>mfderiv J (𝓡 4) (point x d n S) p)))

theorem regularTensor_apply (p : active) (v : Fin r→VT) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    regularTensor x d n S hS hAb anchor hR tau R s p v=
      inverseColour x d n S hS hAb anchor hR tau p
        ((actualOriginalFrame S.bundle (point x d n S p)).symm
          (physicalTensor S R s (point x d n S p)
            (fun a=>mfderiv J (𝓡 4) (point x d n S) p (v a)))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  rfl

variable (hn : 0<n) (B : GG41OriginalSelection x d n S hn anchor)

def tensor (p : UnitS3×ℝ) : ContinuousMultilinearMap ℝ (fun _ : Fin r=>VT) V0 := by
  classical
  exact if hp : p∈active then
    gIncoming x d n S hn anchor B p • regularTensor x d n S hS hAb anchor hR tau R s ⟨p,hp⟩
  else 0

theorem tensor_active (p : active) :
    tensor x d n S hS hAb anchor hR tau R s hn B p.val=
      gIncoming x d n S hn anchor B p.val • regularTensor x d n S hS hAb anchor hR tau R s p := by
  classical
  simp only [tensor,dif_pos p.property]

theorem tensor_low (p : UnitS3×ℝ) (hp : p.2≤2+B.gamma/3) :
    tensor x d n S hS hAb anchor hR tau R s hn B p=0 := by
  classical
  unfold tensor
  split_ifs
  · rw [(incoming_lower x d n S hn anchor B p hp).2]
    apply ContinuousMultilinearMap.ext
    intro v
    change (0 : ℝ) • _ = (0 : V0)
    exact zero_smul ℝ _
  · rfl

#print axioms inverseColour_smooth
#print axioms tensor_low
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingCylinderTensor
