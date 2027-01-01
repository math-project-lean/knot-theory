import P043OriginalOutgoingCylinderTensor
import P043OriginalRegularTensor
import P043NativeLocalTensorDescent
import P043RotationTensorPostSmooth

/-! Every regular outgoing native chart has a literal smooth representative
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingCylinderRegular
open Geometry.GG41Product
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG22 Geometry.GG24 Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalProduct P037OriginalFlat P037NativeAtlas P037OpenPartial P026Ordinary
open P043OriginalOutgoingCylinderTensor P043RotationPhysicalCutoff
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
  (hPositive : ASDNormalConventions.PositiveNormalConvention S) (hn : 0<n)
  (B : GG41OriginalSelection x d n S hn anchor)
local notation "Y" => OutgoingBoundary x d n
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ Y := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)
local notation "J" => 𝓘(ℝ,BoundaryCoord).prod 𝓘(ℝ,ℝ)
local notation "VT" => BoundaryCoord×ℝ
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
variable (D : PartialDiffeomorph (𝓘(ℝ,BoundaryCoord).prod 𝓘(ℝ,ℝ)) (𝓡 4) ((OutgoingBoundary x d n)×ℝ) (Model 4) ∞)
  (z0 : Model 4) (hz0 : z0∈D.target) (hp0 : D.symm z0∈active x d n)

def inclusion := P037OpenPartial.inclusion J (active x d n) ⟨(⟨D.symm z0,hp0⟩ : active x d n)⟩

def chart : PartialDiffeomorph (𝓡 4) J (Model 4) (active x d n) ∞ :=
  D.symm.trans (inclusion x d n D z0 hp0).symm

include hz0 in
theorem chart_mem : z0∈(chart x d n D z0 hp0).source := by
  refine ⟨hz0,?_⟩
  change D.symm z0∈(inclusion x d n D z0 hp0).target
  rw [inclusion,P037OpenPartial.inclusion_target]
  exact hp0

theorem chart_read (z : Model 4) (hz : z∈(chart x d n D z0 hp0).source) :
    (chart x d n D z0 hp0 z).val=D.symm z :=
  (inclusion x d n D z0 hp0).right_inv hz.2

theorem chart_derivative (z : Model 4) (hz : z∈(chart x d n D z0 hp0).source) :
    (mfderiv (𝓡 4) J (chart x d n D z0 hp0) z : Model 4→L[ℝ]VT)=mfderiv (𝓡 4) J D.symm z := by
  have he : (Subtype.val ∘ chart x d n D z0 hp0)=ᶠ[𝓝 z] D.symm := by
    filter_upwards [(chart x d n D z0 hp0).open_source.mem_nhds hz] with y hy
    exact chart_read x d n D z0 hp0 y hy
  have hd := he.mfderiv_eq (I:=𝓡 4) (I':=J)
  rw [mfderiv_comp z ((contMDiff_subtype_val (I:=J) (n:=∞) (U:=active x d n)
      (chart x d n D z0 hp0 z)).mdifferentiableAt (by simp))
      ((chart x d n D z0 hp0).mdifferentiableAt (by simp) hz)] at hd
  rw [GC01.openSubtype_mfderiv_identity] at hd
  exact hd

def physicalPoint (z : Model 4) : Complement S.completion :=
  point x d n S (chart x d n D z0 hp0 z)

theorem physicalPoint_smooth :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiffOn (𝓡 4) (𝓡 4) ∞
      (physicalPoint x d n S D z0 hp0) (chart x d n D z0 hp0).source := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (point_smooth x d n S).comp_contMDiffOn (chart x d n D z0 hp0).contMDiffOn_toFun

def colour (z : Model 4) : AdjointModel→L[ℝ]V0 :=
  inverseColour x d n S hS hAb anchor (chart x d n D z0 hp0 z)

def frameField (z : Model 4) : V0→L[ℝ]AdjointModel :=
  (endFrame x d n S hS hAb anchor (chart x d n D z0 hp0 z)).toContinuousLinearEquiv.toContinuousLinearMap

include hPositive in
theorem frameField_smooth : ContDiffOn ℝ ∞ (frameField x d n S hS hAb anchor D z0 hp0)
    (chart x d n D z0 hp0).source := by
  let F := chart x d n D z0 hp0
  let Lb := fun z=>boundaryCover x d n (F z)
  have hLc : ContinuousOn Lb F.source :=
    (outgoingRegularBoundaryEquiv_symm_continuous x d n).comp_continuousOn
      (((parameter_smooth x d n).comp_contMDiffOn F.contMDiffOn_toFun).continuousOn.fst)
  have hbase : ContMDiffOn (𝓡 4) (𝓡 3) ∞
      (fun z=>actualBoundaryCoverProjection x d n (Lb z)) F.source := by
    have he : (fun z=>actualBoundaryCoverProjection x d n (Lb z))=
        (fun z=>(outgoingPhysicalParameter x d n (parameter x d n (F z))).1) := by
      funext z
      apply Subtype.ext
      exact P043OriginalOutgoingEndPosting.native_boundary_read x d n (parameter x d n (F z)).1
    rw [he]
    intro z hz
    exact (((outgoingPhysicalParameter_smooth x d n (NeZero.pos n)).comp_contMDiffOn
      ((parameter_smooth x d n).comp_contMDiffOn F.contMDiffOn_toFun)) z hz).fst
  have hc : ContDiffOn ℝ ∞ (fun z=>(actualChosenCoverModelFrame x d S hAb (Lb z)).toContinuousLinearEquiv.toContinuousLinearMap)
      F.source := by
    apply contDiffOn_clm_apply.mpr
    intro v z hz
    exact (actualChosenCoverModelFrame_comp_smoothAt x d S hS hAb hPositive anchor
      (P026OriginalContext.originalD20 x d n S anchor) Lb z
      (hLc.continuousAt (F.open_source.mem_nhds hz))
      (hbase.contMDiffAt (F.open_source.mem_nhds hz)) v).contDiffWithinAt
  have hcomp := hc.clm_comp
    (f:=fun _ : Model 4=>(endConstant x d n S hS hAb anchor).toContinuousLinearEquiv.toContinuousLinearMap)
    contDiffOn_const
  exact hcomp

include hPositive in
theorem colour_smooth : ContDiffOn ℝ ∞ (colour x d n S hS hAb anchor D z0 hp0)
    (chart x d n D z0 hp0).source := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let F := chart x d n D z0 hp0
  have hf := frameField_smooth x d n S hS hAb anchor hPositive D z0 hp0
  have hi : ContDiffOn ℝ ∞ (fun z=>(frameField x d n S hS hAb anchor D z0 hp0 z).inverse) F.source := by
    intro z hz
    have hinv : (frameField x d n S hS hAb anchor D z0 hp0 z).IsInvertible :=
      ⟨(endFrame x d n S hS hAb anchor (F z)).toContinuousLinearEquiv,rfl⟩
    exact hinv.contDiffAt_map_inverse.comp_contDiffWithinAt z (hf z hz)
  have hg : ContDiffOn ℝ ∞ (fun z=>(actualGlobalToEndFrame S.bundle true
      (physicalPoint x d n S D z0 hp0 z)).toContinuousLinearEquiv.toContinuousLinearMap) F.source := by
    intro z hz
    exact ((actualGlobalToEndFrame_smoothAt S.bundle S.adjoint true
      (physicalPoint x d n S D z0 hp0 z) (point_mem x d n S (F z))).comp z
        ((physicalPoint_smooth x d n S D z0 hp0).contMDiffAt (F.open_source.mem_nhds hz))).contDiffAt.contDiffWithinAt
  have he : colour x d n S hS hAb anchor D z0 hp0=
      (fun z=>(frameField x d n S hS hAb anchor D z0 hp0 z).inverse.comp
        (actualGlobalToEndFrame S.bundle true (physicalPoint x d n S D z0 hp0 z)).toContinuousLinearEquiv.toContinuousLinearMap) := by
    funext z
    rw [colour,inverseColour_end,frameField,ContinuousLinearMap.inverse_equiv]
    rfl
  rw [he]
  exact hi.clm_comp hg

variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
  (s : OriginalCore S r R)

def value (z : Model 4) : NativeOrdered 4 r V0 :=
  gOutgoing x d n S hn anchor B (D.symm z) •
    (colour x d n S hS hAb anchor D z0 hp0 z).compContinuousMultilinearMap
      (KnotHolonomy.P043OriginalRegularTensor.value S (physicalTensor S R s)
        (physicalPoint x d n S D z0 hp0) z)

include hPositive in
theorem value_smooth : ContDiffOn ℝ ∞ (value x d n S hS hAb anchor hn B D z0 hp0 R s)
    (chart x d n D z0 hp0).source := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hT := KnotHolonomy.P043OriginalRegularTensor.ordered_smooth S
    (physicalTensor S R s) (physicalTensor_smooth S R s)
    (physicalPoint x d n S D z0 hp0) (chart x d n D z0 hp0).source
    (chart x d n D z0 hp0).open_source (physicalPoint_smooth x d n S D z0 hp0)
  have hC := colour_smooth x d n S hS hAb anchor hPositive D z0 hp0
  have hCT := KnotHolonomy.P043RotationTensorPostSmooth.post_smooth hC hT
  have hg : ContDiffOn ℝ ∞ (fun z=>gOutgoing x d n S hn anchor B (D.symm z))
      (chart x d n D z0 hp0).source :=
    ((outgoing_g_smooth x d n S hn anchor B hS).comp_contMDiffOn D.symm.contMDiffOn_toFun).contDiffOn.mono
      (fun _ h=>h.1)
  exact scalar_smooth (W:=NativeOrdered 4 r V0) hg hCT

theorem value_read (z : Model 4) (hz : z∈(chart x d n D z0 hp0).source) :
    value x d n S hS hAb anchor hn B D z0 hp0 R s z=
      (tensor x d n S hS hAb anchor R s hn B (D.symm z)).compContinuousLinearMap
        (fun _=>mfderiv (𝓡 4) J D.symm z) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hp : D.symm z∈active x d n := (chart_read x d n D z0 hp0 z hz) ▸ (chart x d n D z0 hp0 z).property
  have hq : chart x d n D z0 hp0 z=(⟨D.symm z,hp⟩ : active x d n) := Subtype.ext (chart_read x d n D z0 hp0 z hz)
  have hd := mfderiv_comp z (((point_smooth x d n S) (chart x d n D z0 hp0 z)).mdifferentiableAt
    (by simp)) ((chart x d n D z0 hp0).mdifferentiableAt (by simp) hz)
  change (mfderiv (𝓡 4) (𝓡 4) (physicalPoint x d n S D z0 hp0) z : Model 4→L[ℝ]Model 4)=
    (mfderiv J (𝓡 4) (point x d n S) (chart x d n D z0 hp0 z)).comp
      (mfderiv (𝓡 4) J (chart x d n D z0 hp0) z) at hd
  rw [chart_derivative x d n D z0 hp0 z hz] at hd
  rw [←show (⟨D.symm z,hp⟩ : active x d n).val=D.symm z from rfl,
    tensor_active x d n S hS hAb anchor R s hn B]
  apply ContinuousMultilinearMap.ext
  intro v
  change gOutgoing x d n S hn anchor B (D.symm z) •
    inverseColour x d n S hS hAb anchor (chart x d n D z0 hp0 z)
      ((actualOriginalFrame S.bundle (physicalPoint x d n S D z0 hp0 z)).symm
        (physicalTensor S R s (physicalPoint x d n S D z0 hp0 z)
          (fun a=>mfderiv (𝓡 4) (𝓡 4) (physicalPoint x d n S D z0 hp0) z (v a))))=
    gOutgoing x d n S hn anchor B (D.symm z) •
      regularTensor x d n S hS hAb anchor R s (⟨D.symm z,hp⟩ : active x d n)
        (fun a=>mfderiv (𝓡 4) J D.symm z (v a))
  refine Eq.trans ?_ (congrArg (fun p : active x d n=>
    gOutgoing x d n S hn anchor B (D.symm z) •
      regularTensor x d n S hS hAb anchor R s p
        (fun a=>mfderiv (𝓡 4) J D.symm z (v a))) hq)
  rw [regularTensor_inverseColour,hd]
  rfl

#print axioms value_smooth
#print axioms value_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingCylinderRegular
