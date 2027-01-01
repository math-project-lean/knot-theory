import P043OriginalOutgoingInverseTensor
import P043RotationTensorPostSmooth
import P043OriginalOutgoingAxisTensor
import P043NativeCoreLocalReading
import P043RotationOriginalLocalCore
import P043SourceInverseAssembly02
import P043OriginalOutgoingLocalColour
import P043OriginalOutgoingBandParameter
import P043CoreCapCylinderRefinementOrdered
import P043OutgoingPhysicalSourceLift
import P043RotationIncomingCapSource
import P043RotationCapSources
import P043RotationCanonicalGlue
import P043RotationSelectedCore
import P043SourceCapsBetaTransport
import P043RotationSelectedCoreReadback
import P043RotationSelectedCoreLinearity
import P043RotationCanonicalLinearity
import P043RotationCompactFullData
import P043SourceInversePrefixAssembly01
import P043RotationCompactOriginal
import P043RotationSelectedRoundtrip
import P043RotationCompactToIncoming
import P043OriginalIncomingCylinderRegular
import P043OriginalIncomingClockFrame
import P043OriginalIncomingPhysicalForward
import P043OriginalOutgoingCylinderRegular
import P043RotationOutgoingInteriorAtlas
import P043RotationCanonicalSourceReadbacks
import P043RotationOrderedBetaTransport
import P043RotationCanonicalWeightedReadback
import P043NativeCoreDenseWeight
/-! Preserved helper: P043SourceInverseAssembly03. -/
section P043SourceLocalInverseAssemblyPart1

set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

/-! Literal source/inverse helper assembly; original file scopes are isolated below. -/

/-! Original helper P043OriginalOutgoingInverseNormal; exact post-import bytes follow. -/
section SourceAssemblyPart1

/-! The outgoing inverse SOURCE has a smooth reading on the entire
original normal box. The field is the genuine GG24 parallel extension
applied to the input core in the actual inverse reference lift. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingInverseNormal
open Geometry.GG41Product
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open Geometry.GG13 Geometry.GG14 Geometry.GG16 Geometry.GG24 Geometry.GG25Axis
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036LocalSmoothDescent KnotHolonomy.P036NativeLocalSmoothPullback
open KnotHolonomy.P043OriginalEndReferenceTransport
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG25Canonical (axisPlane realFibrePathIso)
open P037OriginalFlat P037ActualNative P037ActualProductDeck
open P043RotationNativeCoordinates P043RotationPhysicalCutoff
open P043OriginalPuncturedWindow
private theorem scalar_smooth {X TensorSpace : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup TensorSpace] [NormedSpace ℝ TensorSpace]
    {f : X→ℝ} {g : X→TensorSpace} {U : Set X}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun z=>f z • g z) U := hf.smul hg

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S) (anchor : Circle)
  (hn : 0<n) (B : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local notation "Y" => OutgoingBoundary x d n
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : T2Space Y := by
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local notation "J" => OutgoingNativeProductModel
local notation "VT" => BoundaryCoord×ℝ
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "cv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "base" => outgoingCylinderFiniteDiffeomorph x d n hn
variable {r : ℕ} (s : OrderedCore x d S hS hAb anchor (OutgoingNativeProductModel) (P043OutgoingCylinderAtlas.oldCharts x d n hn) (P043OutgoingCylinderAtlas.oldCharts_cover x d n hn) r)
  (hs : OrderedSigned x d S hS hAb anchor D26 (OutgoingNativeProductModel) (P043OutgoingCylinderAtlas.oldCharts x d n hn) (P043OutgoingCylinderAtlas.oldCharts_cover x d n hn) (outgoingCylinderFiniteDiffeomorph x d n hn) s)
  (p : Completion.Surface d.disk)
  (L : ReferenceLift S 𝓘(ℝ,BoundaryCoord) (fun y : (OutgoingBoundary x d n)=>y.val.2) true p)
  (a : axisPlane) (ha : a.val∈actualStrictTail S p) (hLa : a.val∈L.chart.target)
local notation "rad" => P043OriginalOutgoingAxisFrame.radius x d n S hS hAb p L a ha hLa
local notation "U" => P043OriginalOutgoingAxisTensor.sheetOpen x d n S hS hAb p L a ha hLa
local notation "hU" => P043OriginalOutgoingAxisFrame.sheet_target x d n S hS hAb p L a ha hLa
local notation "hr" => P043OriginalOutgoingAxisFrame.sheet_regular x d n S hS hAb p L a ha hLa
local notation "z0" => P043OriginalOutgoingAxisFrame.sheetPoint x d n S hS hAb p L a ha hLa
local notation "Post" => P043OriginalOutgoingAxisFrame.sheetPosting x d n S hS hAb p L a ha hLa
local notation "PostRead" => P043OriginalOutgoingAxisFrame.sheetPosting_read x d n S hS hAb p L a ha hLa
local notation "Norm" => P043OriginalOutgoingAxisTensor.normalization x d n S hS hAb pos anchor p L a ha hLa
local notation "T" => P043OriginalOutgoingInverseTensor.tensor x d n S hS hAb anchor hn B s

def deepPoint (z : U) : P043OriginalOutgoingInverseGeometry.deep x d n := by
  refine ⟨L.chart.symm z.val,inverse_regular L z.val (hU z.property) (hr z.property),?_⟩
  have ht := (P043OriginalOutgoingAxisFrame.sheet_strict x d n S hS hAb p L a ha hLa z.property).2
  rw [inverse_physical L z.val (hU z.property),actualAttachedTime_openEnd_all] at ht
  exact ht

theorem deep_active (z : U) :
    P043OriginalOutgoingInverseGeometry.activePoint x d n
      (deepPoint x d n S hS hAb p L a ha hLa z)=
      P043OriginalOutgoingActiveRead.activeOn x d n S p L U hU hr z0 z.val := by
  apply Subtype.ext
  exact (P043OriginalOutgoingActiveRead.activeOn_value x d n S p L U hU hr z0 z.val z.property).symm

theorem deep_posting (z : U) :
    P043OriginalOutgoingCylinderTensor.posting x d n S
      (P043OriginalOutgoingInverseGeometry.activePoint x d n
        (deepPoint x d n S hS hAb p L a ha hLa z))=Post z := by
  rw [deep_active]
  exact P043OriginalOutgoingActiveRead.posting_activeOn x d n S p L U hU hr z0 z.val z.property

theorem inverse_tangent (z : U) (v : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (P043OriginalOutgoingInverseGeometry.derivative x d n hn S hS anchor B
      (deepPoint x d n S hS hAb p L a ha hLa z)).symm
        (coverTangent n (S.atlas.charts p).chart ⟨z.val,hr z.property⟩ v)=
      mfderiv (𝓡 4) J L.chart.symm z.val v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  apply (P043OriginalOutgoingInverseGeometry.derivative x d n hn S hS anchor B
    (deepPoint x d n S hS hAb p L a ha hLa z)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,
    P043OriginalOutgoingInverseGeometry.derivative_read,deep_active]
  let A := P043OriginalOutgoingActiveRead.activeOn x d n S p L U hU hr z0
  have hd := mfderiv_comp z.val
    ((P043OriginalOutgoingCylinderTensor.point_smooth x d n S (A z.val)).mdifferentiableAt (by simp))
    ((P043OriginalOutgoingActiveRead.activeOn_smooth x d n S p L U hU hr z0
      z.val z.property).mdifferentiableAt (by simp))
  rw [P043OriginalOutgoingActiveRead.activeOn_derivative x d n S p L U hU hr z0
    z.val z.property] at hd
  exact (P043OriginalOutgoingActiveRead.tangent_eq x d n S p L U hU hr z0
    z.val z.property v).symm.trans
      (congrArg (fun D : Model 4→L[ℝ]Model 4=>D v) hd)

def value (z : Model 4) : NativeOrdered 4 r AdjointModel :=
  gOutgoing x d n S hn anchor B (L.chart.symm z) •
    (P043OriginalParallelFrame.field x d S hS hAb anchor p a.val Norm z).compContinuousMultilinearMap
      (P043NativeCoreLocalReading.field x d S hS hAb anchor J C cv s L.chart.symm z)

theorem value_smooth : ContDiffOn ℝ ∞
    (value x d n S hS hAb pos anchor hn B s p L a ha hLa) (full a rad) := by
  have hg := ((outgoing_g_smooth x d n S hn anchor B hS).comp_contMDiffOn
    L.chart.symm.contMDiffOn_toFun).contDiffOn.mono
      (P043OriginalOutgoingAxisTensor.full_target x d n S hS hAb p L a ha hLa)
  have hf := (P043OriginalParallelFrame.field_smooth x d S hS hAb anchor p a.val ha Norm).mono
    (fun _ hz=>(P043OriginalOutgoingAxisTensor.full_inside x d n S hS hAb p L a ha hLa hz).1.1)
  have hs0 := (P043NativeCoreLocalReading.field_smooth x d S hS hAb anchor J C cv s L.chart.symm).mono
    (P043OriginalOutgoingAxisTensor.full_target x d n S hS hAb p L a ha hLa)
  have hT := KnotHolonomy.P043RotationTensorPostSmooth.post_smooth hf hs0
  exact scalar_smooth (TensorSpace:=NativeOrdered 4 r AdjointModel) hg hT

theorem tensor_cast (P Q : Complement S.completion) (h : P=Q)
    (w : Fin r→Model 4) : realFibrePathIso x d S h (T P w)=T Q w := by
  subst Q
  rfl

include hs in
theorem value_read (z : Model 4) (hz : z∈full a rad∩originalNativeOffAxisSet S (.inl p)) :
    value x d n S hS hAb pos anchor hn B s p L a ha hLa z=
      rawNativeReading S T (.inl p) z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hoff : z∈OffAxisSource n (S.atlas.charts p).chart := hz.2
  have hnon : normalProjection z≠0 := by
    have ho := hoff
    rw [actualOffAxisSource_eq] at ho
    exact ho.2
  have hu : z∈U := regular_mem_punctured a rad z hz.1 hnon
  let zu : U := ⟨z,hu⟩
  let q := deepPoint x d n S hS hAb p L a ha hLa zu
  let e := Post zu
  have hp : e.val.2.val=coverPoint n (S.atlas.charts p).chart ⟨z,hr hu⟩ :=
    Subtype.ext (PostRead zu).1
  have hpoint : P043OriginalOutgoingInverseGeometry.posting x d n S q=e.val.2.val :=
    congrArg (fun e : ActualPulledEndCover x d S=>e.val.2.val)
      (deep_posting x d n S hS hAb p L a ha hLa zu)
  rw [rawNativeReading,dif_pos hz.2]
  apply ContinuousMultilinearMap.ext
  intro v
  have ht := P043OriginalOutgoingInverseTensor.tensor_frame_read
    x d n S hS hAb anchor hn B pos D26 s hs q
      (fun j=>coverTangent n (S.atlas.charts p).chart ⟨z,hr hu⟩ (v j))
  have hi : (fun j=>(P043OriginalOutgoingInverseGeometry.derivative x d n hn S hS anchor B q).symm
        (coverTangent n (S.atlas.charts p).chart ⟨z,hr hu⟩ (v j)))=
      (fun j=>mfderiv (𝓡 4) J L.chart.symm z (v j)) := by
    funext j
    exact inverse_tangent x d n S hS hAb anchor hn B p L a ha hLa zu (v j)
  rw [hi] at ht
  have hcast := tensor_cast x d n S hS hAb anchor hn B s
    (P043OriginalOutgoingInverseGeometry.posting x d n S q)
    (coverPoint n (S.atlas.charts p).chart ⟨z,hr hu⟩) (hpoint.trans hp)
    (fun j=>coverTangent n (S.atlas.charts p).chart ⟨z,hr hu⟩ (v j))
  change gOutgoing x d n S hn anchor B (L.chart.symm z) •
    P043OriginalParallelFrame.field x d S hS hAb anchor p a.val Norm z
      (tangent x d S hS hAb anchor J C cv s (L.chart.symm z)
        (fun j=>mfderiv (𝓡 4) J L.chart.symm z (v j)))=
    (S.atlas.charts p).fiberIsometry ⟨z,hr hu⟩
      (T (coverPoint n (S.atlas.charts p).chart ⟨z,hr hu⟩)
        (fun j=>coverTangent n (S.atlas.charts p).chart ⟨z,hr hu⟩ (v j)))
  rw [←hcast,ht,map_smul,map_smul]
  congr 1
  have hnrm := P043OriginalOutgoingAxisTensor.normalization_read
    x d n S hS hAb pos anchor p L a ha hLa zu
      (tangent x d S hS hAb anchor J C cv s (L.chart.symm z)
        (fun j=>mfderiv (𝓡 4) J L.chart.symm z (v j)))
  change P043OriginalParallelFrame.field x d S hS hAb anchor p a.val Norm z _=_ at hnrm
  rw [hnrm]
  change (KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.prescribed_regular_seed_frame x d S hS hAb anchor p ⟨z,hr hu⟩ e hp) _=_
  rw [P043OriginalOutgoingInverseFrameRead.normal_forward_physical]
  congr 1

include hs in
def localData : LocalSmoothData ((originalNativeAtlas S).domain (.inl p))
    (originalNativeOffAxisSet S (.inl p)) (rawNativeReading S T (.inl p)) a.val :=
  ⟨full a rad,full_open a rad,
    full_center a rad (P043OriginalOutgoingAxisFrame.radius_pos x d n S hS hAb p L a ha hLa),
    P043OriginalOutgoingAxisTensor.full_domain x d n S hS hAb p L a ha hLa,
    value x d n S hS hAb pos anchor hn B s p L a ha hLa,
    value_smooth x d n S hS hAb pos anchor hn B s p L a ha hLa,
    value_read x d n S hS hAb pos anchor hn B D26 s hs p L a ha hLa⟩

#print axioms value_smooth
#print axioms value_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingInverseNormal

end
end SourceAssemblyPart1


end P043SourceLocalInverseAssemblyPart1
