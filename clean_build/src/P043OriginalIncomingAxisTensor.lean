import P043RotationTensorPostSmooth
import P043OriginalIncomingActiveRead
import P043OriginalIncomingAxisFrame
import P043OriginalEndRegularDensity

/-! A full smooth original tensor model on the actual incoming normal
box. Its colour frame is constructed from the original parallel equation;
its reading is the literal original physical tensor on the dense known
cylinder region, including the cutoff zero region. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingAxisTensor
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingBallNative001
open SourceActualIncomingBoundaryNative001
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open Geometry.GG13 Geometry.GG14 Geometry.GG16 Geometry.GG25Axis Geometry.GG25Canonical Geometry.GG26CanonicalFibre Geometry.GG41Original
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P043OriginalEndReferenceTransport
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P037OriginalFlat P043RotationPhysicalCutoff P043OriginalIncomingCylinderTensor
open P043OriginalPuncturedWindow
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
  (p : Completion.Surface d.disk)
  (L : ReferenceLift S (𝓡 3) (incomingNativeSphereMap n) false p)
  (a : axisPlane) (ha : a.val∈actualStrictTail S p) (hLa : a.val∈L.chart.target)
  (tau : capAttachmentTimeOpen x d)
local notation "J" => (𝓡 3).prod 𝓘(ℝ,ℝ)
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "rad" => P043OriginalIncomingAxisFrame.radius x d n S hS hAb p L a ha hLa
local notation "Box" => fixedNativeBox a.val (actualFlatMetricRadius S hS hAb p a.val ha)
local notation "U" => P043OriginalIncomingAxisFrame.sheetOpen x d n S hS hAb p L a ha hLa
local notation "hU" => P043OriginalIncomingAxisFrame.sheet_target x d n S hS hAb p L a ha hLa
local notation "hr" => P043OriginalIncomingAxisFrame.sheet_regular x d n S hS hAb p L a ha hLa
local notation "z0" => P043OriginalIncomingAxisFrame.sheetPoint x d n S hS hAb p L a ha hLa

def normalization : V0≃ₗᵢ[ℝ]AdjointModel :=
  Classical.choose (P043OriginalIncomingAxisFrame.normalization_exists
    x d n S hS hAb anchor hR p L a ha hLa tau)

theorem normalization_read (z : U) (v : V0) :
    actualLocalColourField S hS p a.val z.val
      (normalization x d n S hS hAb anchor hR p L a ha hLa tau v)=
    P043OriginalIncomingLocalParallel.regularFrame x d n S hS hAb anchor hR p L U hU hr tau z0 z v :=
  Classical.choose_spec (P043OriginalIncomingAxisFrame.normalization_exists
    x d n S hS hAb anchor hR p L a ha hLa tau) z v

theorem full_inside : full a rad⊆Box∩actualStrictTail S p∩L.chart.target :=
  full_subset a rad _ (P043OriginalIncomingAxisFrame.radius_inside x d n S hS hAb p L a ha hLa)

theorem full_target : full a rad⊆L.chart.target := fun _ hz=>(full_inside x d n S hS hAb p L a ha hLa hz).2

theorem full_domain : full a rad⊆(originalNativeAtlas S).domain (.inl p) := by
  intro z hz
  have hzt := full_target x d n S hS hAb p L a ha hLa hz
  have h := L.maps (L.chart.map_target hzt)
  rwa [L.chart.right_inv hzt] at h

def inverse (z : Model 4) : AdjointModel→L[ℝ]V0 :=
  P043OriginalParallelFrame.inverseField x d S hS hAb anchor p a.val
    (normalization x d n S hS hAb anchor hR p L a ha hLa tau) z

theorem inverse_smooth : ContDiffOn ℝ ∞
    (inverse x d n S hS hAb anchor hR p L a ha hLa tau) (full a rad) :=
  (P043OriginalParallelFrame.inverseField_smooth x d S hS hAb anchor p a.val ha
    (normalization x d n S hS hAb anchor hR p L a ha hLa tau)).mono
      (fun _ hz=>(full_inside x d n S hS hAb p L a ha hLa hz).1.1)

theorem inverse_read (z : U) :
    inverse x d n S hS hAb anchor hR p L a ha hLa tau z.val=
      (P043OriginalIncomingLocalParallel.regularFrame x d n S hS hAb anchor hR p L
        U hU hr tau z0 z).symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  have hzW := P043OriginalIncomingAxisFrame.sheet_flat x d n S hS hAb p L a ha hLa z.property
  have hf : P043OriginalParallelFrame.frame x d S hS hAb anchor p a.val ha
      (normalization x d n S hS hAb anchor hR p L a ha hLa tau) z.val hzW=
      P043OriginalIncomingLocalParallel.regularFrame x d n S hS hAb anchor hR p L U hU hr tau z0 z := by
    apply LinearIsometryEquiv.ext
    intro v
    exact normalization_read x d n S hS hAb anchor hR p L a ha hLa tau z v
  rw [inverse,P043OriginalParallelFrame.inverseField_frame x d S hS hAb anchor p a.val ha
    (normalization x d n S hS hAb anchor hR p L a ha hLa tau) z.val hzW,hf]

variable (hn : 0<n) (B : GG41OriginalSelection x d n S hn anchor) {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
  (s : OriginalCore S r R)

def value (z : Model 4) : NativeOrdered 4 r V0 :=
  gIncoming x d n S hn anchor B (L.chart.symm z) •
    (inverse x d n S hS hAb anchor hR p L a ha hLa tau z).compContinuousMultilinearMap
      (s.val (.inl p) z)

theorem value_smooth : ContDiffOn ℝ ∞
    (value x d n S hS hAb anchor hR p L a ha hLa tau hn B R s) (full a rad) := by
  have hg := ((incoming_g_smooth x d n S hn anchor B).comp_contMDiffOn
    L.chart.symm.contMDiffOn_toFun).contDiffOn.mono (full_target x d n S hS hAb p L a ha hLa)
  have hs := (NativeCompactCore.core_smooth s (.inl p)).mono
    (full_domain x d n S hS hAb p L a ha hLa)
  have hi := inverse_smooth x d n S hS hAb anchor hR p L a ha hLa tau
  have hT := KnotHolonomy.P043RotationTensorPostSmooth.post_smooth hi hs
  exact scalar_smooth (W:=NativeOrdered 4 r V0) hg hT

theorem value_read (z : Model 4) (hz : z∈full a rad)
    (hp : L.chart.symm z∈KnotHolonomy.P043OriginalEndRegularDensity.known
      (pi:=incomingNativeSphereMap n) (K:=d.representative) (side:=false)) :
    value x d n S hS hAb anchor hR p L a ha hLa tau hn B R s z=
      (tensor x d n S hS hAb anchor hR tau R s hn B (L.chart.symm z)).compContinuousLinearMap
        (fun _=>mfderiv (𝓡 4) J L.chart.symm z) := by
  have hzt := full_target x d n S hS hAb p L a ha hLa hz
  rcases hp with hlo | hreg
  · have ht : (L.chart.symm z).2≤2+B.gamma/3 := by
      have hg : 0 < B.gamma := B.gamma_pos
      change (L.chart.symm z).2<2 at hlo
      linarith
    rw [tensor_low x d n S hS hAb anchor hR tau R s hn B _ ht]
    apply ContinuousMultilinearMap.ext
    intro v
    change gIncoming x d n S hn anchor B (L.chart.symm z) •
      inverse x d n S hS hAb anchor hR p L a ha hLa tau z (s.val (.inl p) z v) = (0 : V0)
    rw [(incoming_lower x d n S hn anchor B _ ht).2,zero_smul]
  · have hact : L.chart.symm z∈active := by
      refine ⟨?_,L.positive _ (L.chart.map_target hzt)⟩
      exact fun h=>hreg ((incomingNativeSphereMap_divisor_iff n _).mpr h)
    have hoff := P043OriginalIncomingActiveRead.inverse_active_offaxis x d n S p L z hzt hact
    rw [actualOffAxisSource_eq] at hoff
    have hnon : normalProjection z≠0 := hoff.2
    have hsheet : z∈U := regular_mem_punctured a rad z hz hnon
    have haPoint : P043OriginalIncomingActiveRead.activeOn x d n S p L U hU hr z0 z=
        (⟨L.chart.symm z,hact⟩ : active) :=
      Subtype.ext (P043OriginalIncomingActiveRead.activeOn_value x d n S p L U hU hr z0 z hsheet)
    have hread := P043OriginalIncomingActiveRead.regularTensor_normal x d n S hS hAb anchor hR p L
      U hU hr tau z0 R s z hsheet
    rw [haPoint] at hread
    rw [tensor_active x d n S hS hAb anchor hR tau R s hn B ⟨L.chart.symm z,hact⟩]
    apply ContinuousMultilinearMap.ext
    intro v
    change gIncoming x d n S hn anchor B (L.chart.symm z) •
      inverse x d n S hS hAb anchor hR p L a ha hLa tau z (s.val (.inl p) z v)=
      gIncoming x d n S hn anchor B (L.chart.symm z) •
        regularTensor x d n S hS hAb anchor hR tau R s ⟨L.chart.symm z,hact⟩
          (fun a=>mfderiv (𝓡 4) J L.chart.symm z (v a))
    rw [inverse_read x d n S hS hAb anchor hR p L a ha hLa tau ⟨z,hsheet⟩]
    exact congrArg (fun w=>gIncoming x d n S hn anchor B (L.chart.symm z) • w) (hread v).symm

#print axioms value_smooth
#print axioms value_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingAxisTensor
