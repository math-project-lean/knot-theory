import P043OriginalIncomingCylinderTensor
import P043OriginalRegularTensor
import P043RotationTensorPostSmooth
import P043NativeLocalTensorDescent

/-! Every regular incoming native chart has a literal smooth representative
of the full original physical tensor reading. The inclusion of the open
regular end is differentiated, so all tangent slots retain the actual
old chart derivative. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingCylinderRegular
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037NativeAtlas P037OpenPartial P026Ordinary
open P043OriginalIncomingCylinderTensor P043RotationPhysicalCutoff
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
private theorem scalar_smooth {X W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : X→ℝ} {g : X→W} {U : Set X}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun z=>f z • g z) U := hf.smul hg

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n)
  (B : GG41OriginalSelection x d n S hn anchor)
local notation "J" => (𝓡 3).prod 𝓘(ℝ,ℝ)
local notation "VT" => Model 3×ℝ
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
variable (D : PartialDiffeomorph J (𝓡 4) (UnitS3×ℝ) (Model 4) ∞)
  (z0 : Model 4) (hz0 : z0∈D.target) (hp0 : D.symm z0∈active)

def inclusion := P037OpenPartial.inclusion J active ⟨(⟨D.symm z0,hp0⟩ : active)⟩

def chart : PartialDiffeomorph (𝓡 4) J (Model 4) active ∞ :=
  D.symm.trans (inclusion D z0 hp0).symm

include hz0 in
theorem chart_mem : z0∈(chart D z0 hp0).source := by
  refine ⟨hz0,?_⟩
  change D.symm z0∈(inclusion D z0 hp0).target
  rw [inclusion,P037OpenPartial.inclusion_target]
  exact hp0

theorem chart_read (z : Model 4) (hz : z∈(chart D z0 hp0).source) :
    (chart D z0 hp0 z).val=D.symm z :=
  (inclusion D z0 hp0).right_inv hz.2

theorem chart_derivative (z : Model 4) (hz : z∈(chart D z0 hp0).source) :
    (mfderiv (𝓡 4) J (chart D z0 hp0) z : Model 4→L[ℝ]VT)=mfderiv (𝓡 4) J D.symm z := by
  have he : (Subtype.val ∘ chart D z0 hp0)=ᶠ[𝓝 z] D.symm := by
    filter_upwards [(chart D z0 hp0).open_source.mem_nhds hz] with y hy
    exact chart_read D z0 hp0 y hy
  have hd := he.mfderiv_eq (I:=𝓡 4) (I':=J)
  rw [mfderiv_comp z ((contMDiff_subtype_val (I:=J) (n:=∞) (U:=active)
      (chart D z0 hp0 z)).mdifferentiableAt (by simp))
      ((chart D z0 hp0).mdifferentiableAt (by simp) hz)] at hd
  rw [GC01.openSubtype_mfderiv_identity] at hd
  exact hd

def physicalPoint (z : Model 4) : Complement S.completion :=
  point x d n S (chart D z0 hp0 z)

theorem physicalPoint_smooth :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiffOn (𝓡 4) (𝓡 4) ∞
      (physicalPoint x d n S D z0 hp0) (chart D z0 hp0).source := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (point_smooth x d n S).comp_contMDiffOn (chart D z0 hp0).contMDiffOn_toFun

def colour (z : Model 4) : AdjointModel→L[ℝ]V0 :=
  inverseColour x d n S hS hAb anchor hR tau (chart D z0 hp0 z)

theorem colour_smooth : ContDiffOn ℝ ∞ (colour x d n S hS hAb anchor hR tau D z0 hp0)
    (chart D z0 hp0).source :=
  ((inverseColour_smooth x d n S hS hAb anchor hR tau).comp_contMDiffOn
    (chart D z0 hp0).contMDiffOn_toFun).contDiffOn

variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
  (s : OriginalCore S r R)

def value (z : Model 4) : NativeOrdered 4 r V0 :=
  gIncoming x d n S hn anchor B (D.symm z) •
    (colour x d n S hS hAb anchor hR tau D z0 hp0 z).compContinuousMultilinearMap
      (KnotHolonomy.P043OriginalRegularTensor.value S (physicalTensor S R s)
        (physicalPoint x d n S D z0 hp0) z)

theorem value_smooth : ContDiffOn ℝ ∞ (value x d n S hS hAb anchor hR tau hn B D z0 hp0 R s)
    (chart D z0 hp0).source := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hT := KnotHolonomy.P043OriginalRegularTensor.ordered_smooth S
    (physicalTensor S R s) (physicalTensor_smooth S R s)
    (physicalPoint x d n S D z0 hp0) (chart D z0 hp0).source
    (chart D z0 hp0).open_source (physicalPoint_smooth x d n S D z0 hp0)
  have hC := colour_smooth x d n S hS hAb anchor hR tau D z0 hp0
  have hCT := KnotHolonomy.P043RotationTensorPostSmooth.post_smooth hC hT
  have hg : ContDiffOn ℝ ∞ (fun z=>gIncoming x d n S hn anchor B (D.symm z))
      (chart D z0 hp0).source :=
    ((incoming_g_smooth x d n S hn anchor B).comp_contMDiffOn D.symm.contMDiffOn_toFun).contDiffOn.mono
      (fun _ h=>h.1)
  exact scalar_smooth (W:=NativeOrdered 4 r V0) hg hCT

theorem value_read (z : Model 4) (hz : z∈(chart D z0 hp0).source) :
    value x d n S hS hAb anchor hR tau hn B D z0 hp0 R s z=
      (tensor x d n S hS hAb anchor hR tau R s hn B (D.symm z)).compContinuousLinearMap
        (fun _=>mfderiv (𝓡 4) J D.symm z) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hp : D.symm z∈active := (chart_read D z0 hp0 z hz) ▸ (chart D z0 hp0 z).property
  have hq : chart D z0 hp0 z=(⟨D.symm z,hp⟩ : active) := Subtype.ext (chart_read D z0 hp0 z hz)
  have hd := mfderiv_comp z (((point_smooth x d n S) (chart D z0 hp0 z)).mdifferentiableAt
    (by simp)) ((chart D z0 hp0).mdifferentiableAt (by simp) hz)
  change (mfderiv (𝓡 4) (𝓡 4) (physicalPoint x d n S D z0 hp0) z : Model 4→L[ℝ]Model 4)=
    (mfderiv J (𝓡 4) (point x d n S) (chart D z0 hp0 z)).comp
      (mfderiv (𝓡 4) J (chart D z0 hp0) z) at hd
  rw [chart_derivative D z0 hp0 z hz] at hd
  rw [←show (⟨D.symm z,hp⟩ : active).val=D.symm z from rfl,
    tensor_active x d n S hS hAb anchor hR tau R s hn B]
  apply ContinuousMultilinearMap.ext
  intro v
  change gIncoming x d n S hn anchor B (D.symm z) •
    inverseColour x d n S hS hAb anchor hR tau (chart D z0 hp0 z)
      ((actualOriginalFrame S.bundle (physicalPoint x d n S D z0 hp0 z)).symm
        (physicalTensor S R s (physicalPoint x d n S D z0 hp0 z)
          (fun a=>mfderiv (𝓡 4) (𝓡 4) (physicalPoint x d n S D z0 hp0) z (v a))))=
    gIncoming x d n S hn anchor B (D.symm z) •
      regularTensor x d n S hS hAb anchor hR tau R s (⟨D.symm z,hp⟩ : active)
        (fun a=>mfderiv (𝓡 4) J D.symm z (v a))
  refine Eq.trans ?_ (congrArg (fun p : active=>
    gIncoming x d n S hn anchor B (D.symm z) •
      regularTensor x d n S hS hAb anchor hR tau R s p
        (fun a=>mfderiv (𝓡 4) J D.symm z (v a))) hq)
  rw [regularTensor_apply,hd]
  rfl

#print axioms value_smooth
#print axioms value_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingCylinderRegular
