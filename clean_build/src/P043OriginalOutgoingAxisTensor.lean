import P043OriginalOutgoingActiveRead
import P043RotationTensorPostSmooth
import P043OriginalOutgoingAxisFrame
import P043OriginalEndRegularDensity

/-! A full smooth outgoing normal-box tensor model. The actual GG24
physical frame is extended by the preserved original parallel equation,
and its regular reading is the same literal physical tensor. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 460000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingAxisTensor
open Geometry.GG41Product
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open Geometry.GG13 Geometry.GG14 Geometry.GG16 Geometry.GG25Axis Geometry.GG26CanonicalFibre Geometry.GG41Original
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P043OriginalEndReferenceTransport
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG25Canonical (axisPlane)
open P037OriginalFlat P043RotationPhysicalCutoff P043OriginalOutgoingCylinderTensor
open P043OriginalPuncturedWindow P043OriginalParallelFrame
private theorem scalar_smooth {X TensorSpace : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup TensorSpace] [NormedSpace ℝ TensorSpace]
    {f : X→ℝ} {g : X→TensorSpace} {U : Set X}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun z=>f z • g z) U := hf.smul hg

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (hPositive : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle)
local notation "Y" => OutgoingBoundary x d n
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "J" => 𝓘(ℝ,BoundaryCoord).prod 𝓘(ℝ,ℝ)
variable (p : Completion.Surface d.disk)
  (L : ReferenceLift S 𝓘(ℝ,BoundaryCoord) (fun y : (OutgoingBoundary x d n)=>y.val.2) true p)
  (a : axisPlane) (ha : a.val∈actualStrictTail S p) (hLa : a.val∈L.chart.target)
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "rad" => P043OriginalOutgoingAxisFrame.radius x d n S hS hAb p L a ha hLa
local notation "W" => fixedNativeBox a.val (actualFlatMetricRadius S hS hAb p a.val ha)

def sheetOpen : TopologicalSpace.Opens (Model 4) := ⟨punctured a rad,punctured_open a rad⟩
local notation "U" => sheetOpen x d n S hS hAb p L a ha hLa
local notation "hU" => P043OriginalOutgoingAxisFrame.sheet_target x d n S hS hAb p L a ha hLa
local notation "hr" => P043OriginalOutgoingAxisFrame.sheet_regular x d n S hS hAb p L a ha hLa
local notation "z0" => P043OriginalOutgoingAxisFrame.sheetPoint x d n S hS hAb p L a ha hLa
local notation "Posting" => P043OriginalOutgoingAxisFrame.sheetPosting x d n S hS hAb p L a ha hLa
local notation "PostingRead" => P043OriginalOutgoingAxisFrame.sheetPosting_read x d n S hS hAb p L a ha hLa

def normalization : V0≃ₗᵢ[ℝ]AdjointModel :=
  Classical.choose (P043OriginalOutgoingAxisFrame.normalization_exists
    x d n S hS hAb hPositive anchor p L a ha hLa)

theorem normalization_read (z : U) (v : V0) :
    actualLocalColourField S hS p a.val z.val
      (normalization x d n S hS hAb hPositive anchor p L a ha hLa v)=
    postedFrame x d S hS hAb anchor p U Posting PostingRead z v :=
  Classical.choose_spec (P043OriginalOutgoingAxisFrame.normalization_exists
    x d n S hS hAb hPositive anchor p L a ha hLa) z v

theorem full_inside : full a rad⊆W∩actualStrictTail S p∩L.chart.target :=
  full_subset a rad _ (P043OriginalOutgoingAxisFrame.radius_inside x d n S hS hAb p L a ha hLa)

theorem full_target : full a rad⊆L.chart.target := fun _ hz=>(full_inside x d n S hS hAb p L a ha hLa hz).2

theorem full_domain : full a rad⊆(originalNativeAtlas S).domain (.inl p) := by
  intro z hz
  have hzt := full_target x d n S hS hAb p L a ha hLa hz
  have h := L.maps (L.chart.map_target hzt)
  rwa [L.chart.right_inv hzt] at h

def inverse (z : Model 4) : AdjointModel→L[ℝ]V0 :=
  inverseField x d S hS hAb anchor p a.val
    (normalization x d n S hS hAb hPositive anchor p L a ha hLa) z

theorem inverse_smooth : ContDiffOn ℝ ∞
    (inverse x d n S hS hAb hPositive anchor p L a ha hLa) (full a rad) :=
  (inverseField_smooth x d S hS hAb anchor p a.val ha
    (normalization x d n S hS hAb hPositive anchor p L a ha hLa)).mono
      (fun _ hz=>(full_inside x d n S hS hAb p L a ha hLa hz).1.1)

theorem inverse_read (z : U) :
    inverse x d n S hS hAb hPositive anchor p L a ha hLa z.val=
      (postedFrame x d S hS hAb anchor p U Posting PostingRead z).symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  have hzW := P043OriginalOutgoingAxisFrame.sheet_flat x d n S hS hAb p L a ha hLa z.property
  have hf : frame x d S hS hAb anchor p a.val ha
      (normalization x d n S hS hAb hPositive anchor p L a ha hLa) z.val hzW=
      postedFrame x d S hS hAb anchor p U Posting PostingRead z := by
    apply LinearIsometryEquiv.ext
    intro v
    exact normalization_read x d n S hS hAb hPositive anchor p L a ha hLa z v
  rw [inverse,inverseField_frame x d S hS hAb anchor p a.val ha
    (normalization x d n S hS hAb hPositive anchor p L a ha hLa) z.val hzW,hf]

variable (hn : 0<n) (B : GG41OriginalSelection x d n S hn anchor) {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
  (s : OriginalCore S r R)

def value (z : Model 4) : NativeOrdered 4 r V0 :=
  gOutgoing x d n S hn anchor B (L.chart.symm z) •
    (inverse x d n S hS hAb hPositive anchor p L a ha hLa z).compContinuousMultilinearMap
      (s.val (.inl p) z)

theorem value_smooth : ContDiffOn ℝ ∞
    (value x d n S hS hAb hPositive anchor p L a ha hLa hn B R s) (full a rad) := by
  have hg := ((outgoing_g_smooth x d n S hn anchor B hS).comp_contMDiffOn
    L.chart.symm.contMDiffOn_toFun).contDiffOn.mono (full_target x d n S hS hAb p L a ha hLa)
  have hs := (NativeCompactCore.core_smooth s (.inl p)).mono
    (full_domain x d n S hS hAb p L a ha hLa)
  have hi := inverse_smooth x d n S hS hAb hPositive anchor p L a ha hLa
  have hT := KnotHolonomy.P043RotationTensorPostSmooth.post_smooth hi hs
  exact scalar_smooth (TensorSpace:=NativeOrdered 4 r V0) hg hT

theorem value_read (z : Model 4) (hz : z∈full a rad)
    (hp : L.chart.symm z∈KnotHolonomy.P043OriginalEndRegularDensity.known
      (pi:=fun y : Y=>y.val.2) (K:=d.representative) (side:=true)) :
    value x d n S hS hAb hPositive anchor p L a ha hLa hn B R s z=
      (tensor x d n S hS hAb anchor R s hn B (L.chart.symm z)).compContinuousLinearMap
        (fun _=>mfderiv (𝓡 4) J L.chart.symm z) := by
  have hzt := full_target x d n S hS hAb p L a ha hLa hz
  rcases hp with hlo | hreg
  · have ht : (L.chart.symm z).2≤2+B.gamma/3 := by
      have hg : 0<B.gamma := B.gamma_pos
      change (L.chart.symm z).2<2 at hlo
      linarith
    rw [tensor_low x d n S hS hAb anchor R s hn B _ ht]
    apply ContinuousMultilinearMap.ext
    intro v
    change gOutgoing x d n S hn anchor B (L.chart.symm z) •
      inverse x d n S hS hAb hPositive anchor p L a ha hLa z (s.val (.inl p) z v) = (0 : V0)
    rw [(outgoing_lower x d n S hn anchor B _ ht).2,zero_smul]
  · have hact : L.chart.symm z∈active x d n :=
      ⟨hreg,L.positive _ (L.chart.map_target hzt)⟩
    have hoff := P043OriginalOutgoingActiveRead.inverse_active_offaxis x d n S p L z hzt hact
    rw [actualOffAxisSource_eq] at hoff
    have hnon : normalProjection z≠0 := hoff.2
    have hsheet : z∈U := regular_mem_punctured a rad z hz hnon
    have haPoint : P043OriginalOutgoingActiveRead.activeOn x d n S p L U hU hr z0 z=
        (⟨L.chart.symm z,hact⟩ : active x d n) :=
      Subtype.ext (P043OriginalOutgoingActiveRead.activeOn_value x d n S p L U hU hr z0 z hsheet)
    have hread := P043OriginalOutgoingActiveRead.regularTensor_normal x d n S hS hAb anchor p L
      U hU hr z0 R s z hsheet
    rw [haPoint] at hread
    rw [tensor_active x d n S hS hAb anchor R s hn B ⟨L.chart.symm z,hact⟩]
    apply ContinuousMultilinearMap.ext
    intro v
    change gOutgoing x d n S hn anchor B (L.chart.symm z) •
      inverse x d n S hS hAb hPositive anchor p L a ha hLa z (s.val (.inl p) z v)=
      gOutgoing x d n S hn anchor B (L.chart.symm z) •
        regularTensor x d n S hS hAb anchor R s ⟨L.chart.symm z,hact⟩
          (fun a=>mfderiv (𝓡 4) J L.chart.symm z (v a))
    rw [inverse_read x d n S hS hAb hPositive anchor p L a ha hLa ⟨z,hsheet⟩]
    exact congrArg (fun w=>gOutgoing x d n S hn anchor B (L.chart.symm z) • w) (hread v).symm

#print axioms value_smooth
#print axioms value_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingAxisTensor
