import P043CoreCapCylinderSeamSupport
import P043OriginalIncomingInverseGeometry
import P043OriginalOutgoingEndPosting
import P037ClosedRegularStoredOutgoingModel
import P037ClosedRegularStoredOutgoingGeometry
import P043SmoothInverseChart
import P043OriginalIncomingInverseTensor
import P043OriginalIncomingActiveRead
import P043NativeCoreLocalReading
import P043RotationTensorPostSmooth
import P043OriginalIncomingAxisTensor
import P043RotationOriginalLocalCore
import P043OriginalRegularPushforwardLocal
import P043CorePartialCompactSupport
import P043OriginalIncomingBandParameter
import P043OriginalEndChartRetarget
import P043OriginalLocalDataTransfer
import P043RotationOriginalCoreExt
import P043OriginalOutgoingInverseGeometry

set_option linter.unusedSectionVars false

set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

/-! Literal source/inverse helper assembly; original file scopes are isolated below. -/

/-! Original helper P043OriginalCapRangeGeometry; exact post-import bytes follow. -/
section SourceAssemblyPart1

/-! A retained original point lies in either cap image only through the
actual quotient seam. The seam parameter has the original raw clock
2+t, so it belongs to the corresponding genuine deep end. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function Manifold
open scoped Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalCapRangeGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingAttachment001 SourceActualIncomingUnknotCollar001 SourceActualTwoCapEndFrame
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open GG39bOriginalNative GG39bOriginalSeam
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

theorem seam_parameter (p : actualTwoCapPieces x d) (q : capAttachmentOriginalPiece x d S.completion)
    (he : leftInclusion (actualTwoCapOverlap x d S.completion) p=copy x d n S q) :
    ∃a : actualTwoCapParameters x d,actualTwoCapPoint x d a=p ∧
      actualTwoCapOriginalPoint x d S.completion a=q := by
  have hs := ((left_right_eq_iff (actualTwoCapOverlap x d S.completion) p q).mp he).1
  rw [actualTwoCapOverlap_source] at hs
  obtain ⟨a,ha⟩ := hs
  refine ⟨a,ha,?_⟩
  apply (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).injective
  exact (seam_exact x d n S a).symm.trans
    ((congrArg (leftInclusion (actualTwoCapOverlap x d S.completion)) ha).trans he)

theorem incoming (q : capAttachmentOriginalPiece x d S.completion)
    (hq : copy x d n S q∈range (fun b : incomingCapBall=>
      leftInclusion (actualTwoCapOverlap x d S.completion) (.inr b))) :
    q.val∈actualEndOpen S.completion false ∧ 1<actualAttachedTime d.disk q.val := by
  obtain ⟨b,hb⟩ := hq
  obtain ⟨a,ha,he⟩ := seam_parameter x d n S (.inr b) q hb
  cases a with
  | inl a =>
    change Sum.inl (capAttachmentCapPoint x d a)=Sum.inr b at ha
    cases ha
  | inr a =>
    rw [←he]
    constructor
    · change (actualEndDiffeomorph S.completion false (a.1,capAttachmentShift x d a.2)).val∈
        actualEndOpen S.completion false
      exact (actualEndDiffeomorph S.completion false (a.1,capAttachmentShift x d a.2)).property
    · change 1<actualAttachedTime d.disk
        (openEndMap (d:=d.disk) false (a.1,capAttachmentShift x d a.2))
      rw [actualAttachedTime_openEnd_all]
      change 1<2+a.2.val
      have ht : 0<a.2.val := a.2.property.1
      linarith only [ht]

theorem outgoing (q : capAttachmentOriginalPiece x d S.completion)
    (hq : copy x d n S q∈range (fun b : capAttachmentBall x d=>
      leftInclusion (actualTwoCapOverlap x d S.completion) (.inl b))) :
    q.val∈actualEndOpen S.completion true ∧ 1<actualAttachedTime d.disk q.val := by
  obtain ⟨b,hb⟩ := hq
  obtain ⟨a,ha,he⟩ := seam_parameter x d n S (.inl b) q hb
  cases a with
  | inl a =>
    rw [←he]
    constructor
    · change (actualEndDiffeomorph S.completion true (a.1,capAttachmentShift x d a.2)).val∈
        actualEndOpen S.completion true
      exact (actualEndDiffeomorph S.completion true (a.1,capAttachmentShift x d a.2)).property
    · change 1<actualAttachedTime d.disk
        (openEndMap (d:=d.disk) true (a.1,capAttachmentShift x d a.2))
      rw [actualAttachedTime_openEnd_all]
      change 1<2+a.2.val
      have ht : 0<a.2.val := a.2.property.1
      linarith only [ht]
  | inr a =>
    change Sum.inr (incomingAttachmentCapPoint x d a)=Sum.inl b at ha
    cases ha

#print axioms incoming
#print axioms outgoing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalCapRangeGeometry

end
end SourceAssemblyPart1

/-! Original helper P043OriginalIncomingLocalColour; exact post-import bytes follow. -/
section SourceAssemblyPart2

/-! Smoothness of the actual inverse incoming colour map along any
smooth regular parameter. Invertibility is supplied by its constructed
continuous linear equivalence, not by an output-core premise. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingLocalColour
open KnotHolonomy.ContractRevision20261109.SourceActualCapSphereRegularity (SphereTimeModel)
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG26CanonicalFibre
open P037OriginalFlat
open P043OriginalIncomingCylinderTensor P043OriginalIncomingInverseGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d)
local notation "J" => SphereTimeModel
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
variable (F : Model 4→deep) (U : Set (Model 4))
  (hF : ContMDiffOn (𝓡 4) J ∞ F U)

def field (z : Model 4) : V0→L[ℝ]AdjointModel :=
  (colour n x d S hS hAb anchor hR tau (F z)).toContinuousLinearMap

include hF in
theorem field_smooth : ContDiffOn ℝ ∞ (field x d n S hS hAb anchor hR tau F) U := by
  have hi : ContDiffOn ℝ ∞
      (fun z=>(colourInverse n x d S hS hAb anchor hR tau (F z)).toContinuousLinearMap) U := by
    have h := ((inverseColour_smooth x d n S hS hAb anchor hR tau).comp_contMDiffOn
      (activePoint_smooth.comp_contMDiffOn hF)).contDiffOn
    have he : (fun z=>(colourInverse n x d S hS hAb anchor hR tau (F z)).toContinuousLinearMap)=
        (fun z=>inverseColour x d n S hS hAb anchor hR tau (activePoint (F z))) := by
      funext z
      apply ContinuousLinearMap.ext
      exact colourInverse_read n x d S hS hAb anchor hR tau (F z)
    rw [he]
    exact h
  intro z hz
  have hinv : ((colourInverse n x d S hS hAb anchor hR tau (F z)).toContinuousLinearMap).IsInvertible :=
    ⟨colourInverse n x d S hS hAb anchor hR tau (F z),rfl⟩
  have h := hinv.contDiffAt_map_inverse.comp_contDiffWithinAt z (hi z hz)
  change ContDiffWithinAt ℝ ∞
    (fun y => (colour n x d S hS hAb anchor hR tau (F y)).toContinuousLinearMap) U z
  simpa only [Function.comp_def,P043OriginalIncomingLocalColour.field,
    P043OriginalIncomingInverseGeometry.colour,ContinuousLinearMap.inverse_equiv] using h

#print axioms field_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingLocalColour

end
end SourceAssemblyPart2

/-! Original helper P043OriginalOutgoingSeamClock; exact post-import bytes follow. -/
section SourceAssemblyPart3

/-! The preserved outgoing collar sheet and the actual positive-time
pulled end cover use the same lift of the original collar homotopy. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 380000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingSeamClock
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapCyclicCover SourceActualSeifertCap
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG01 Geometry.GG20 Geometry.GG22 Geometry.GG24 Geometry.GG25Canonical
open Geometry.GG41Original P037BandPoints
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)

def fromCover (b : ActualBoundaryCover x d n) (t : capAttachmentTimeOpen x d) :
    regularInterior x d n := outgoingRegularBoundaryProduct x d n (b,t)

theorem boundarySheet_fromCover (b : ActualBoundaryCover x d n)
    (t : capAttachmentTimeOpen x d) :
    boundarySheetAfterCollar x d n (fromCover x d n b t)=b := by
  let q := (actualBoundaryCoverProjection x d n b,t)
  let e : capCyclicCoverProjection x d n ⁻¹' {sourceCapBoundaryInclusion x d q.1} :=
    ⟨b.val.1,b.property⟩
  apply Subtype.ext
  apply Prod.ext
  · change ((actualCollarSheetEquiv x d n q).symm
      (actualCollarSheetEquiv x d n q e)).val=b.val.1
    rw [Equiv.symm_apply_apply]
  · rfl

theorem fromCover_posting (b : ActualBoundaryCover x d n)
    (t : capAttachmentTimeOpen x d) :
    actualGG24FromRegularSeam x d n S.completion (fromCover x d n b t)=
      P043OriginalOutgoingEndPosting.posting x d n S (b,capAttachmentShift x d t) := by
  change actualOutgoingTimeLift x d S.completion n
    (boundarySheetAfterCollar x d n (fromCover x d n b t),
      capAttachmentShift x d (fromCover x d n b t).val.val.1.2)=_
  rw [boundarySheet_fromCover]
  rfl

def seam (y : OutgoingRegularBoundary x d n) (t : capAttachmentTimeOpen x d) :
    regularInterior x d n := outgoingOriginalRegularProduct x d n (y,t)

theorem seam_posting (y : OutgoingRegularBoundary x d n)
    (t : capAttachmentTimeOpen x d) :
    actualGG24FromRegularSeam x d n S.completion (seam x d n y t)=
      P043OriginalOutgoingEndPosting.nativePosting x d n S (y,capAttachmentShift x d t) :=
  fromCover_posting x d n S ((outgoingRegularBoundaryEquiv x d n).symm y) t

variable (hn : 0<n)

theorem seam_value (y : OutgoingRegularBoundary x d n)
    (t : capAttachmentTimeOpen x d) :
    (seam x d n y t).val=outgoingFullProductHomeomorph x d n hn (y.val,t) := by
  change (outgoingOriginalRegularProduct x d n (y,t)).val=
    outgoingFullProductMap x d n (y.val,t)
  rw [outgoingFullProductMap,dif_neg y.property]

variable (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)

theorem band_seam_posting (p : OutgoingBoundary x d n × BandOffset B.gamma)
    (hp : p.1.val.2∉range d.representative) (b : regularInterior x d n)
    (hb : b.val=outgoingOriginalSeam x d n hn S anchor B p) :
    actualGG24FromRegularSeam x d n S.completion b=
      P043OriginalOutgoingEndPosting.nativePosting x d n S
        (⟨p.1,hp⟩,capAttachmentShift x d (bandAttachmentTime x d n hn S anchor B p.2)) := by
  have he : b=seam x d n ⟨p.1,hp⟩ (bandAttachmentTime x d n hn S anchor B p.2) := by
    apply Subtype.ext
    rw [seam_value x d n hn]
    exact hb
  rw [he]
  exact seam_posting x d n S _ _

#print axioms seam_posting
#print axioms band_seam_posting
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingSeamClock

end
end SourceAssemblyPart3

/-! Original helper P043OriginalIncomingInverseCharts; exact post-import bytes follow. -/
section SourceAssemblyPart4

/-! Genuine local physical inverses of the original incoming end map.
The inverse function theorem is applied on the real deep regular cover;
the resulting cylinder chart keeps the actual physical point map. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingInverseCharts
open KnotHolonomy.ContractRevision20261109.SourceActualCapSphereRegularity (SphereTimeModel)
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG41Original
open P037OriginalFlat P037ActualNative P037ActualProductDeck
open P043OriginalIncomingInverseGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hn : 0<n)
local notation "Y" => UnitS3
local notation "J" => SphereTimeModel
local notation "VT" => Model 3×ℝ
local notation "C" => P043IncomingCylinderAtlas.oldCharts

theorem posting_smooth :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiff J (𝓡 4) ∞ (posting n x d S) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (P043OriginalIncomingCylinderTensor.point_smooth x d n S).comp
    (activePoint_smooth)

theorem activePoint_derivative (p : deep) :
    (mfderiv J J (activePoint) p : VT→L[ℝ]VT)=ContinuousLinearMap.id ℝ VT := by
  have he : (Subtype.val ∘ activePoint)=ᶠ[𝓝 p]
      (Subtype.val : deep→Y×ℝ) := Filter.Eventually.of_forall (fun _=>rfl)
  have hd := he.mfderiv_eq (I:=J) (I':=J)
  rw [mfderiv_comp p
    ((contMDiff_subtype_val (I:=J) (n:=∞)
      (U:=P043OriginalIncomingCylinderTensor.active) (activePoint p)).mdifferentiableAt (by simp))
    ((activePoint_smooth p).mdifferentiableAt (by simp)),
    GC01.openSubtype_mfderiv_identity,GC01.openSubtype_mfderiv_identity] at hd
  exact hd

theorem posting_derivative (p : deep) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (derivative n x d S hS hn p).toContinuousLinearMap=
      mfderiv J (𝓡 4) (posting n x d S) p := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  change _=mfderiv J (𝓡 4)
    (P043OriginalIncomingCylinderTensor.point x d n S ∘ activePoint) p
  rw [mfderiv_comp p
    ((P043OriginalIncomingCylinderTensor.point_smooth x d n S (activePoint p)).mdifferentiableAt (by simp))
    ((activePoint_smooth p).mdifferentiableAt (by simp)),activePoint_derivative]
  apply ContinuousLinearMap.ext
  intro v
  exact derivative_read n x d S hS hn p v

include hS hn in
theorem posting_bijective_derivative (p : deep) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    Bijective (mfderiv J (𝓡 4) (posting n x d S) p : VT→L[ℝ]Model 4) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  rw [←posting_derivative x d n S hS hn p]
  exact (derivative n x d S hS hn p).bijective

def inclusion (p : deep) : PartialDiffeomorph J J (deep) (Y×ℝ) ∞ :=
  P037OpenPartial.inclusion J (deep) ⟨p⟩

def oldIndex (p : deep) :=
  (P043IncomingCylinderAtlas.oldCharts_cover p.val).choose

def domainChart (p : deep) : PartialDiffeomorph J (𝓡 4) (deep) (Model 4) ∞ :=
  (inclusion p).trans (C (oldIndex p))

theorem domainChart_mem (p : deep) : p∈(domainChart p).source :=
  ⟨mem_univ _,(P043IncomingCylinderAtlas.oldCharts_cover p.val).choose_spec⟩

theorem original_target_mem (p : deep) :
    posting n x d S p∈(originalRegularLocalChart S (posting n x d S p)).target := by
  have h := (originalRegularLocalChart S (posting n x d S p)).map_source
    (originalRegularLocalChart_mem S _ _ (regularCenter_mem S _))
  have he : originalRegularLocalChart S (posting n x d S p)
      (regularCenter S (posting n x d S p))=posting n x d S p := regularCenter_point S _
  rwa [he] at h

def physicalChart (p : deep) :
    PartialDiffeomorph J (𝓡 4) (deep) (Complement S.completion) ∞ :=
  P043SmoothInverseChart.Manifold.chart J (𝓡 4) (domainChart p)
    (originalRegularLocalChart S (posting n x d S p)).symm (posting n x d S)
    (posting_smooth x d n S) (posting_bijective_derivative x d n S hS hn)
    p (domainChart_mem p) (original_target_mem x d n S p)

theorem physicalChart_mem (p : deep) : p∈(physicalChart x d n S hS hn p).source :=
  P043SmoothInverseChart.Manifold.chart_mem J (𝓡 4) (domainChart p)
    (originalRegularLocalChart S (posting n x d S p)).symm (posting n x d S)
    (posting_smooth x d n S) (posting_bijective_derivative x d n S hS hn)
    p (domainChart_mem p) (original_target_mem x d n S p)

theorem physicalChart_read (p q : deep)
    (hq : q∈(physicalChart x d n S hS hn p).source) :
    physicalChart x d n S hS hn p q=posting n x d S q :=
  P043SmoothInverseChart.Manifold.chart_read J (𝓡 4) (domainChart p)
    (originalRegularLocalChart S (posting n x d S p)).symm (posting n x d S)
    (posting_smooth x d n S) (posting_bijective_derivative x d n S hS hn)
    p (domainChart_mem p) (original_target_mem x d n S p) q hq

def cylinderChart (p : deep) :
    PartialDiffeomorph J (𝓡 4) (Y×ℝ) (Complement S.completion) ∞ :=
  (inclusion p).symm.trans (physicalChart x d n S hS hn p)

theorem cylinderChart_mem (p : deep) :
    p.val∈(cylinderChart x d n S hS hn p).source := by
  have hs : p∈(inclusion p).source := mem_univ p
  have ht : p.val∈(inclusion p).target := (inclusion p).map_source hs
  have hi : (inclusion p).symm p.val=p := (inclusion p).left_inv hs
  have hp := physicalChart_mem x d n S hS hn p
  exact ⟨ht,(congrArg (fun y : deep=>y∈(physicalChart x d n S hS hn p).source) hi).mpr hp⟩

theorem cylinderChart_deep (p : deep) (q : Y×ℝ)
    (hq : q∈(cylinderChart x d n S hS hn p).source) : q∈deep := by
  have h : q∈(inclusion p).target := hq.1
  exact (congrArg (fun U : Set (Y×ℝ)=>q∈U)
    (P037OpenPartial.inclusion_target J deep ⟨p⟩)).mp h

theorem cylinderChart_read (p : deep) (q : Y×ℝ)
    (hq : q∈(cylinderChart x d n S hS hn p).source) :
    cylinderChart x d n S hS hn p q=
      posting n x d S ((inclusion p).symm q) :=
  physicalChart_read x d n S hS hn p _ hq.2

theorem inclusion_inverse_value (p : deep) (q : Y×ℝ)
    (hq : q∈(inclusion p).target) : ((inclusion p).symm q).val=q :=
  (inclusion p).right_inv hq

theorem inclusion_inverse_derivative (p : deep) (q : Y×ℝ)
    (hq : q∈(inclusion p).target) :
    (mfderiv J J (inclusion p).symm q : VT→L[ℝ]VT)=ContinuousLinearMap.id ℝ VT := by
  let inc := inclusion p
  have he : (Subtype.val ∘ inc.symm)=ᶠ[𝓝 q] (id : Y×ℝ→Y×ℝ) := by
    filter_upwards [inc.open_target.mem_nhds hq] with y hy
    exact inc.right_inv hy
  have hd := he.mfderiv_eq (I:=J) (I':=J)
  rw [mfderiv_comp q
    ((contMDiff_subtype_val (I:=J) (n:=∞) (U:=deep) (inc.symm q)).mdifferentiableAt (by simp))
    (inc.symm.mdifferentiableAt (by simp) hq),GC01.openSubtype_mfderiv_identity,mfderiv_id] at hd
  exact hd

theorem cylinderChart_derivative (p : deep) (q : Y×ℝ)
    (hq : q∈(cylinderChart x d n S hS hn p).source) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (mfderiv J (𝓡 4) (cylinderChart x d n S hS hn p) q : VT→L[ℝ]Model 4)=
      (derivative n x d S hS hn ((inclusion p).symm q)).toContinuousLinearMap := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let inc := inclusion p
  let P := physicalChart x d n S hS hn p
  have he : P=ᶠ[𝓝 (inc.symm q)] posting n x d S := by
    filter_upwards [P.open_source.mem_nhds hq.2] with y hy
    exact physicalChart_read x d n S hS hn p y hy
  have hinc : MDifferentiableAt J J (inc.symm : Y×ℝ→deep) q :=
    (inc.symm.contMDiffOn_toFun.contMDiffAt
      (inc.open_target.mem_nhds hq.1)).mdifferentiableAt (by simp)
  change (mfderiv J (𝓡 4) (P ∘ inc.symm) q : VT→L[ℝ]Model 4)=_
  calc
    (mfderiv J (𝓡 4) (P ∘ inc.symm) q : VT→L[ℝ]Model 4) =
        (mfderiv J (𝓡 4) P (inc.symm q) : VT→L[ℝ]Model 4).comp
          (mfderiv J J inc.symm q : VT→L[ℝ]VT) :=
      mfderiv_comp (I := J) (I' := J) (I'' := 𝓡 4)
        (f := (inc.symm : Y×ℝ→deep)) (g := (P : deep→Complement S.completion)) q
        (P.mdifferentiableAt (by simp) hq.2) hinc
    _ = (mfderiv J (𝓡 4) P (inc.symm q) : VT→L[ℝ]Model 4).comp
        (ContinuousLinearMap.id ℝ VT) :=
      congrArg (fun D : VT→L[ℝ]VT =>
        (mfderiv J (𝓡 4) P (inc.symm q) : VT→L[ℝ]Model 4).comp D)
        (inclusion_inverse_derivative p q hq.1)
    _ = (mfderiv J (𝓡 4) P (inc.symm q) : VT→L[ℝ]Model 4) :=
      ContinuousLinearMap.comp_id _
    _ = (mfderiv J (𝓡 4) (posting n x d S) (inc.symm q) : VT→L[ℝ]Model 4) :=
      he.mfderiv_eq (I := J) (I' := 𝓡 4)
    _ = (derivative n x d S hS hn (inc.symm q)).toContinuousLinearMap :=
      (posting_derivative x d n S hS hn (inc.symm q)).symm

#print axioms physicalChart
#print axioms cylinderChart_derivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingInverseCharts

end
end SourceAssemblyPart4

/-! Original helper P043OriginalIncomingInverseNormalRead; exact post-import bytes follow. -/
section SourceAssemblyPart5

/-! The inverse cylinder column reads in the literal original normal
chart through the inverse of the same physical colour and tangent maps.
The statement is on the actual regular sheet and in every tensor slot. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingInverseNormalRead
open KnotHolonomy.ContractRevision20261109.SourceActualCapSphereRegularity (SphereTimeModel)
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapEndFrame
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037ActualNative P037ActualProductDeck P026Ordinary
open P043RotationNativeCoordinates P043RotationPhysicalCutoff
open P043OriginalIncomingInverseGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P043OriginalEndReferenceTransport
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001 (incomingNativeSphereMap)
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (p : Completion.Surface d.disk)
  (L : ReferenceLift S (𝓡 3) (incomingNativeSphereMap n) false p)
  (U : TopologicalSpace.Opens (Model 4)) (hU : (U:Set (Model 4))⊆L.chart.target)
  (hreg : (U:Set (Model 4))⊆OffAxisSource n (S.atlas.charts p).chart)
  (hdeep : ∀z∈U,1<(L.chart.symm z).2)
  (tau : capAttachmentTimeOpen x d) (z0 : U) (hn : 0<n)
local notation "J" => SphereTimeModel
local notation "VT" => Model 3×ℝ
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "cv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "A" => P043OriginalIncomingActiveRead.activeOn x d n S p L U hU hreg z0
local notation "R" => P043OriginalIncomingReferenceParameter.referenceOn x d n S L U hU hreg tau z0
local notation "F" => P043OriginalIncomingLocalParallel.regularFrame x d n S hS hAb anchor hR p L U hU hreg tau z0

def deepPoint (z : U) : deep :=
  ⟨L.chart.symm z.val,
    (P043OriginalIncomingReferenceParameter.nativeBoundary x d n S L U hU hreg z).property,
    hdeep z.val z.property⟩

theorem deepPoint_active (z : U) :
    activePoint (deepPoint x d n S p L U hU hreg hdeep z)=A z.val := by
  apply Subtype.ext
  exact (P043OriginalIncomingActiveRead.activeOn_value x d n S p L U hU hreg z0 z.val z.property).symm

include z0 in
theorem deepPoint_posting (z : U) :
    posting n x d S (deepPoint x d n S p L U hU hreg hdeep z)=
      coverPoint n (S.atlas.charts p).chart ⟨z.val,hreg z.property⟩ := by
  unfold posting
  rw [deepPoint_active x d n S p L U hU hreg hdeep z0 z]
  exact P043OriginalIncomingLocalParallel.point_eq x d n S p L U hU hreg z0 z.val z.property

include z0 in
theorem derivative_lift (z : U) (v : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    derivative n x d S hS hn (deepPoint x d n S p L U hU hreg hdeep z)
      (mfderiv (𝓡 4) J L.chart.symm z.val v)=
        coverTangent n (S.atlas.charts p).chart ⟨z.val,hreg z.property⟩ v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  rw [derivative_read,deepPoint_active x d n S p L U hU hreg hdeep z0 z]
  have hd := mfderiv_comp z.val
    (((P043OriginalIncomingCylinderTensor.point_smooth x d n S) (A z.val)).mdifferentiableAt (by simp))
    ((P043OriginalIncomingActiveRead.activeOn_smooth x d n S p L U hU hreg z0 z.val z.property).mdifferentiableAt (by simp))
  change (mfderiv (𝓡 4) (𝓡 4) (P043OriginalIncomingCylinderTensor.point x d n S ∘ A) z.val :
    Model 4→L[ℝ]Model 4)=_ at hd
  rw [P043OriginalIncomingActiveRead.point_activeOn x d n S p L U hU hreg z0,
    P043OriginalIncomingActiveRead.activeOn_derivative x d n S p L U hU hreg z0 z.val z.property] at hd
  exact (congrArg (fun D : Model 4→L[ℝ]Model 4=>D v) hd).symm.trans
    (P043OriginalIncomingLocalParallel.tangent_eq x d n S p L U hU hreg z0 z.val z.property v)

include z0 in
theorem inverse_derivative_lift (z : U) (v : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (derivative n x d S hS hn (deepPoint x d n S p L U hU hreg hdeep z)).symm
      (coverTangent n (S.atlas.charts p).chart ⟨z.val,hreg z.property⟩ v)=
        mfderiv (𝓡 4) J L.chart.symm z.val v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  rw [←derivative_lift x d n S hS p L U hU hreg hdeep z0 hn z v,
    ContinuousLinearEquiv.symm_apply_apply]

theorem normal_modelInverse (z : U) (v : AdjointModel) :
    (F z).symm ((S.atlas.charts p).fiberIsometry ⟨z.val,hreg z.property⟩
      (actualOriginalFrame S.bundle (coverPoint n (S.atlas.charts p).chart ⟨z.val,hreg z.property⟩) v))=
      colourInverse n x d S hS hAb anchor hR tau
        (deepPoint x d n S p L U hU hreg hdeep z) v := by
  have h := P043OriginalIncomingInverseFrameRead.normal_inverse_physical
    x d S hS hAb anchor hR p ⟨z.val,hreg z.property⟩
    (P043OriginalIncomingReferenceParameter.original_mem x d n S L U hU hreg z0 z.val z.property)
    (R z.val) (actualOriginalFrame S.bundle
      (coverPoint n (S.atlas.charts p).chart ⟨z.val,hreg z.property⟩) v)
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  change (F z).symm ((S.atlas.charts p).fiberIsometry ⟨z.val,hreg z.property⟩
    (actualOriginalFrame S.bundle (coverPoint n (S.atlas.charts p).chart ⟨z.val,hreg z.property⟩) v))=_ at h
  rw [h,colourInverse_read]
  change initialFrame S hS hAb anchor
    (Geometry.P012IncomingFrame.inverseOperator x d S hS anchor hR hAb (R z.val)
      (actualGlobalToEndFrame S.bundle false
        (coverPoint n (S.atlas.charts p).chart ⟨z.val,hreg z.property⟩) v))=_
  rw [←deepPoint_posting x d n S p L U hU hreg hdeep z0 z,
    ←P043OriginalIncomingActiveRead.reference_activeOn x d n S p L U hU hreg tau z0 z.val,
    ←deepPoint_active x d n S p L U hU hreg hdeep z0 z]
  rfl

variable (B : GG41OriginalSelection x d n S hn anchor)
  (pos : PositiveNormalConvention S) (D26 : GG26Data x d S hS hAb anchor)
  {r : ℕ} (s : OrderedCore x d S hS hAb anchor J C cv r)
  (hs : OrderedSigned x d S hS hAb anchor D26 J C cv (incomingCylinderFiniteDiffeomorph n) s)
local notation "T" => P043OriginalIncomingInverseTensor.tensor x d n S hS hAb anchor hR tau hn B s

include hdeep pos hs in
theorem native_read (z : U) (v : Fin r→Model 4) :
    nativeRead S T (.inl p) ⟨z.val,hreg z.property⟩ v=
      gIncoming x d n S hn anchor B (L.chart.symm z.val) •
        F z (P043NativeCoreLocalReading.field x d S hS hAb anchor J C cv s L.chart.symm z.val v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  apply (F z).symm.injective
  change (F z).symm ((S.atlas.charts p).fiberIsometry ⟨z.val,hreg z.property⟩
    (actualOriginalFrame S.bundle (coverPoint n (S.atlas.charts p).chart ⟨z.val,hreg z.property⟩)
      (P043OriginalIncomingInverseTensor.modelTensor x d n S hS hAb anchor hR tau hn B s
        (coverPoint n (S.atlas.charts p).chart ⟨z.val,hreg z.property⟩)
        (fun a=>coverTangent n (S.atlas.charts p).chart ⟨z.val,hreg z.property⟩ (v a)))))=_
  rw [normal_modelInverse x d n S hS hAb anchor hR p L U hU hreg hdeep tau z0 z,
    ←deepPoint_posting x d n S p L U hU hreg hdeep z0 z,
    P043OriginalIncomingInverseTensor.modelTensor_read x d n S hS hAb anchor hR tau hn B pos D26 s hs]
  let q := deepPoint x d n S p L U hU hreg hdeep z
  let c : ℝ := gIncoming x d n S hn anchor B q.val
  let t0 : V0 := tangent x d S hS hAb anchor J C cv s q.val
    (fun a=>(derivative n x d S hS hn q).symm
      (coverTangent n (S.atlas.charts p).chart ⟨z.val,hreg z.property⟩ (v a)))
  let t1 : V0 := P043NativeCoreLocalReading.field x d S hS hAb anchor J C cv s L.chart.symm z.val v
  have hcolour : colourInverse n x d S hS hAb anchor hR tau q
      (colour n x d S hS hAb anchor hR tau q t0)=t0 :=
    ContinuousLinearEquiv.apply_symm_apply
      (colourInverse n x d S hS hAb anchor hR tau q) t0
  have hleft := (map_smul (colourInverse n x d S hS hAb anchor hR tau q) c
    (colour n x d S hS hAb anchor hR tau q t0)).trans
      (congrArg (fun u : V0=>c • u) hcolour)
  have hslots :
      (fun a : Fin r=>(derivative n x d S hS hn q).symm
        (coverTangent n (S.atlas.charts p).chart ⟨z.val,hreg z.property⟩ (v a)))=
      (fun a : Fin r=>mfderiv (𝓡 4) J L.chart.symm z.val (v a)) := by
    funext a
    exact inverse_derivative_lift x d n S hS p L U hU hreg hdeep z0 hn z (v a)
  have ht : t0=t1 := congrArg
    (fun a : Fin r→VT=>tangent x d S hS hAb anchor J C cv s q.val a) hslots
  have hright := (map_smul (F z).symm c ((F z) t1)).trans
    (congrArg (fun u : V0=>c • u) (LinearIsometryEquiv.symm_apply_apply (F z) t1))
  exact hleft.trans ((congrArg (fun u : V0=>c • u) ht).trans hright.symm)

#print axioms native_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingInverseNormalRead

end
end SourceAssemblyPart5

/-! Original helper P043OriginalIncomingInverseNormal; exact post-import bytes follow. -/
section SourceAssemblyPart6

/-! The inverse incoming SOURCE has a smooth representative on the
entire original normal box.  Its coefficient frame is the actual GG16
parallel extension of the same physical incoming frame. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingInverseNormal
open KnotHolonomy.ContractRevision20261109.SourceActualCapSphereRegularity (SphereTimeModel)
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingBallNative001
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open Geometry.GG13 Geometry.GG14 Geometry.GG16 Geometry.GG25Axis
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036LocalSmoothDescent KnotHolonomy.P036NativeLocalSmoothPullback
open KnotHolonomy.P043OriginalEndReferenceTransport
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P037OriginalFlat P037ActualNative P037ActualProductDeck
open P043RotationNativeCoordinates P043RotationPhysicalCutoff P043OriginalPuncturedWindow
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
private theorem scalar_smooth {X W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : X→ℝ} {g : X→W} {U : Set X}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun z=>f z • g z) U := hf.smul hg

open Geometry.GG25Canonical (axisPlane)
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n)
  (B : GG41OriginalSelection x d n S hn anchor)
  (pos : PositiveNormalConvention S) (D26 : GG26Data x d S hS hAb anchor)
local notation "J" => SphereTimeModel
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "cv" => P043IncomingCylinderAtlas.oldCharts_cover
variable {r : ℕ} (s : OrderedCore x d S hS hAb anchor J C cv r)
  (hs : OrderedSigned x d S hS hAb anchor D26 J C cv (incomingCylinderFiniteDiffeomorph n) s)
  (p : Completion.Surface d.disk)
  (L : ReferenceLift S (𝓡 3) (incomingNativeSphereMap n) false p)
  (a : axisPlane) (ha : a.val∈actualStrictTail S p) (hLa : a.val∈L.chart.target)
local notation "rad" => P043OriginalIncomingAxisFrame.radius x d n S hS hAb p L a ha hLa
local notation "U" => P043OriginalIncomingAxisFrame.sheetOpen x d n S hS hAb p L a ha hLa
local notation "hU" => P043OriginalIncomingAxisFrame.sheet_target x d n S hS hAb p L a ha hLa
local notation "hr" => P043OriginalIncomingAxisFrame.sheet_regular x d n S hS hAb p L a ha hLa
local notation "z0" => P043OriginalIncomingAxisFrame.sheetPoint x d n S hS hAb p L a ha hLa
local notation "Norm" => P043OriginalIncomingAxisTensor.normalization x d n S hS hAb anchor hR p L a ha hLa tau
local notation "T" => P043OriginalIncomingInverseTensor.tensor x d n S hS hAb anchor hR tau hn B s

theorem sheet_deep (z : Model 4) (hz : z∈U) : 1<(L.chart.symm z).2 := by
  have ht := (P043OriginalIncomingAxisFrame.sheet_strict x d n S hS hAb p L a ha hLa hz).2
  rw [inverse_physical L z (hU hz),actualAttachedTime_openEnd_all] at ht
  exact ht

def value (z : Model 4) : NativeOrdered 4 r AdjointModel :=
  gIncoming x d n S hn anchor B (L.chart.symm z) •
    (P043OriginalParallelFrame.field x d S hS hAb anchor p a.val Norm z).compContinuousMultilinearMap
      (P043NativeCoreLocalReading.field x d S hS hAb anchor J C cv s L.chart.symm z)

theorem value_smooth : ContDiffOn ℝ ∞
    (value x d n S hS hAb anchor hR tau hn B s p L a ha hLa) (full a rad) := by
  have hg := ((incoming_g_smooth x d n S hn anchor B).comp_contMDiffOn
    L.chart.symm.contMDiffOn_toFun).contDiffOn.mono
      (P043OriginalIncomingAxisTensor.full_target x d n S hS hAb p L a ha hLa)
  have hf := (P043OriginalParallelFrame.field_smooth x d S hS hAb anchor p a.val ha Norm).mono
    (fun _ hz=>(P043OriginalIncomingAxisTensor.full_inside x d n S hS hAb p L a ha hLa hz).1.1)
  have hs0 := (P043NativeCoreLocalReading.field_smooth x d S hS hAb anchor J C cv s L.chart.symm).mono
    (P043OriginalIncomingAxisTensor.full_target x d n S hS hAb p L a ha hLa)
  have hT := KnotHolonomy.P043RotationTensorPostSmooth.post_smooth hf hs0
  exact scalar_smooth (W:=NativeOrdered 4 r AdjointModel) hg hT

include pos hs in
theorem value_read (z : Model 4) (hz : z∈full a rad∩originalNativeOffAxisSet S (.inl p)) :
    value x d n S hS hAb anchor hR tau hn B s p L a ha hLa z=
      rawNativeReading S T (.inl p) z := by
  have hoff : z∈OffAxisSource n (S.atlas.charts p).chart := hz.2
  have hnon : normalProjection z≠0 := by
    rw [actualOffAxisSource_eq] at hoff
    exact hoff.2
  have hu : z∈U := regular_mem_punctured a rad z hz.1 hnon
  let zu : U := ⟨z,hu⟩
  have ht := P043OriginalIncomingInverseNormalRead.native_read
    x d n S hS hAb anchor hR p L U hU hr
    (sheet_deep x d n S hS hAb p L a ha hLa) tau z0 hn B pos D26 s hs zu
  rw [rawNativeReading,dif_pos hz.2]
  apply ContinuousMultilinearMap.ext
  intro v
  have hread : nativeTensorAt S T (.inl p) ⟨z,hz.2⟩ v=
      gIncoming x d n S hn anchor B (L.chart.symm z) •
        P043OriginalIncomingLocalParallel.regularFrame x d n S hS hAb anchor hR p L U hU hr tau z0 zu
          (P043NativeCoreLocalReading.field x d S hS hAb anchor J C cv s L.chart.symm z v) :=
    (nativeTensorAt_apply S T (.inl p) ⟨z,hz.2⟩ v).trans (ht v)
  change gIncoming x d n S hn anchor B (L.chart.symm z) •
    P043OriginalParallelFrame.field x d S hS hAb anchor p a.val Norm z
      (P043NativeCoreLocalReading.field x d S hS hAb anchor J C cv s L.chart.symm z v)=_
  exact (congrArg (fun A : AdjointModel=>gIncoming x d n S hn anchor B (L.chart.symm z) • A)
    (P043OriginalIncomingAxisTensor.normalization_read
      x d n S hS hAb anchor hR p L a ha hLa tau zu
      (P043NativeCoreLocalReading.field x d S hS hAb anchor J C cv s L.chart.symm z v))).trans hread.symm

include pos hs in
def localData : LocalSmoothData ((originalNativeAtlas S).domain (.inl p))
    (originalNativeOffAxisSet S (.inl p)) (rawNativeReading S T (.inl p)) a.val :=
  ⟨full a rad,full_open a rad,
    full_center a rad (P043OriginalIncomingAxisFrame.radius_pos x d n S hS hAb p L a ha hLa),
    P043OriginalIncomingAxisTensor.full_domain x d n S hS hAb p L a ha hLa,
    value x d n S hS hAb anchor hR tau hn B s p L a ha hLa,
    value_smooth x d n S hS hAb anchor hR tau hn B s p L a ha hLa,
    value_read x d n S hS hAb anchor hR tau hn B pos D26 s hs p L a ha hLa⟩

#print axioms value_smooth
#print axioms value_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingInverseNormal

end
end SourceAssemblyPart6

/-! Original helper P043OriginalIncomingInverseRegular; exact post-import bytes follow. -/
section SourceAssemblyPart7

/-! Ordinary original-chart witnesses for the actual incoming inverse
SOURCE column, using its proved local physical inverse and canonical
coefficient field. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingInverseRegular
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037ActualNative P037ActualProductDeck
open P043RotationNativeCoordinates P043RotationPhysicalCutoff
open P043OriginalIncomingInverseGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036LocalSmoothDescent KnotHolonomy.P036NativeLocalSmoothPullback
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P026Ordinary
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n) (B : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local notation "J" => SphereTimeModel
local notation "VT" => Model 3×ℝ
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "cv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "base" => incomingCylinderFiniteDiffeomorph n
variable {r : ℕ} (s : OrderedCore x d S hS hAb anchor J C cv r)
  (hs : OrderedSigned x d S hS hAb anchor D26 J C cv (incomingCylinderFiniteDiffeomorph n) s)
  (p0 : deep) (q : Complement S.completion)
local notation "D" => P043OriginalIncomingInverseCharts.cylinderChart x d n S hS hn p0
local notation "F" => P043OriginalRegularPushforwardLocal.inverseChart x d S J D q
local notation "U" => (F).source
local notation "inc" => P043OriginalIncomingInverseCharts.inclusion p0
local notation "T" => P043OriginalIncomingInverseTensor.tensor x d n S hS hAb anchor hR tau hn B s

def liftPoint (z : Model 4) : deep := (inc).symm (F z)

theorem lift_value (z : Model 4) (hz : z∈U) :
    (liftPoint x d n S hS hn p0 q z).val=F z := by
  have hD : F z∈(D).source := (D).map_target hz.2
  exact (inc).right_inv hD.1

theorem lift_square (z : Model 4) (hz : z∈U) :
    posting n x d S (liftPoint x d n S hS hn p0 q z)=originalRegularPoint S q z := by
  have hD : F z∈(D).source := (D).map_target hz.2
  exact (P043OriginalIncomingInverseCharts.cylinderChart_read x d n S hS hn p0
    (F z) hD).symm.trans
      (P043OriginalRegularPushforwardLocal.change_square x d S J D q z hz)

theorem lift_smooth : ContMDiffOn (𝓡 4) J ∞
    (liftPoint x d n S hS hn p0 q) U := by
  apply (inc).symm.contMDiffOn_toFun.comp (F).contMDiffOn_toFun
  intro z hz
  have hD : F z∈(D).source := (D).map_target hz.2
  exact hD.1

def colourField (z : Model 4) : V0→L[ℝ]AdjointModel :=
  P043OriginalIncomingLocalColour.field x d n S hS hAb anchor hR tau
    (liftPoint x d n S hS hn p0 q) z

theorem colourField_read (z : Model 4) (v : V0) :
    colourField x d n S hS hAb anchor hR tau hn p0 q z v=
      colour n x d S hS hAb anchor hR tau (liftPoint x d n S hS hn p0 q z) v := rfl

theorem colourField_smooth : ContDiffOn ℝ ∞
    (colourField x d n S hS hAb anchor hR tau hn p0 q) U :=
  P043OriginalIncomingLocalColour.field_smooth x d n S hS hAb anchor hR tau
    (liftPoint x d n S hS hn p0 q) U (lift_smooth x d n S hS hn p0 q)

def scalar (z : Model 4) : ℝ := gIncoming x d n S hn anchor B (F z)

theorem scalar_smooth : ContDiffOn ℝ ∞ (scalar x d n S hS anchor hn B p0 q) U :=
  ((incoming_g_smooth x d n S hn anchor B).comp_contMDiffOn (F).contMDiffOn_toFun).contDiffOn

theorem inverse_tangent (z : Model 4) (hz : z∈U) (v : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (derivative n x d S hS hn (liftPoint x d n S hS hn p0 q z)).symm
      (originalPreferredChartTangentMap S q z v)=mfderiv (𝓡 4) J F z v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  apply (derivative n x d S hS hn
    (liftPoint x d n S hS hn p0 q z)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have h := P043OriginalRegularPushforwardLocal.change_derivative x d S J D q z hz v
  have hD : F z∈(D).source := (D).map_target hz.2
  rw [P043OriginalIncomingInverseCharts.cylinderChart_derivative x d n S hS hn
    p0 (F z) hD] at h
  exact h.symm

include pos hs in
theorem global_read (z : Model 4) (hz : z∈U) (v : Fin r→Model 4) :
    (actualOriginalFrame S.bundle (originalRegularPoint S q z)).symm
      (T (originalRegularPoint S q z) (fun j=>originalPreferredChartTangentMap S q z (v j)))=
      scalar x d n S hS anchor hn B p0 q z •
        colourField x d n S hS hAb anchor hR tau hn p0 q z
          (P043NativeCoreLocalReading.field x d S hS hAb anchor J C cv s F z v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  rw [←lift_square x d n S hS hn p0 q z hz]
  change (actualOriginalFrame S.bundle
      (posting n x d S (liftPoint x d n S hS hn p0 q z))).symm
    (actualOriginalFrame S.bundle
      (posting n x d S (liftPoint x d n S hS hn p0 q z))
      (P043OriginalIncomingInverseTensor.modelTensor x d n S hS hAb anchor hR tau hn B s
        (posting n x d S (liftPoint x d n S hS hn p0 q z))
        (fun j=>originalPreferredChartTangentMap S q z (v j))))=_
  rw [LinearIsometryEquiv.symm_apply_apply]
  rw [P043OriginalIncomingInverseTensor.modelTensor_read x d n S hS hAb anchor hR tau hn B pos D26 s hs]
  have hv : (fun j=>(derivative n x d S hS hn
        (liftPoint x d n S hS hn p0 q z)).symm
        (originalPreferredChartTangentMap S q z (v j)))=
      (fun j=>mfderiv (𝓡 4) J F z (v j)) := by
    funext j
    exact inverse_tangent x d n S hS hn p0 q z hz (v j)
  rw [hv,lift_value x d n S hS hn p0 q z hz,colourField_read]
  rfl

include pos hs in
def localData (z : Model 4) (hz : z∈U) :
    LocalSmoothData ((originalNativeAtlas S).domain (.inr q))
      (originalNativeOffAxisSet S (.inr q)) (rawNativeReading S T (.inr q)) z :=
  P043OriginalRegularPushforwardLocal.localData x d S hS hAb anchor J D q C cv s
    (scalar x d n S hS anchor hn B p0 q)
    (scalar_smooth x d n S hS anchor hn B p0 q)
    (colourField x d n S hS hAb anchor hR tau hn p0 q)
    (colourField_smooth x d n S hS hAb anchor hR tau hn p0 q)
    T (global_read x d n S hS hAb pos anchor hR tau hn B D26 s hs p0 q) z hz

#print axioms global_read
#print axioms localData
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingInverseRegular

end
end SourceAssemblyPart7

/-! Original helper P043OriginalIncomingInverseSupport; exact post-import bytes follow. -/
section SourceAssemblyPart8

/-! Compact support of the actual incoming inverse column is the
continuous image of the input core's own compact support. The clock is
clamped only to define a continuous map outside the active cutoff region. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingInverseSupport
open KnotHolonomy.ContractRevision20261109.SourceActualCapSphereRegularity (SphereTimeModel)
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Unknotting.KnotType
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037ActualNative P037ActualProductDeck
open P043RotationNativeCoordinates P043RotationPhysicalCutoff
open P043OriginalIncomingInverseGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P026Ordinary
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001 (incomingNativeSphereMap)
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n)
  (B : GG41OriginalSelection x d n S hn anchor)
local notation "J" => SphereTimeModel
local notation "VT" => Model 3×ℝ
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "cv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
variable {r : ℕ} (s : OrderedCore x d S hS hAb anchor J C cv r)

def clamped (p : UnitS3×ℝ) : Completion.Ambient d.disk :=
  openEndMap (d:=d.disk) false
    (incomingNativeSphereMap n p.1,⟨max 2 p.2,lt_of_lt_of_le (show (0 : ℝ)<2 by norm_num) (le_max_left (2 : ℝ) p.2)⟩)

include S in
theorem clamped_continuous : Continuous (clamped x d n) := by
  apply (S.completion.innerOpenEnd_openEmbedding).continuous.comp
  apply Continuous.prodMk
  · exact (incomingNativeSphereMap n).continuous.comp continuous_fst
  · exact (continuous_const.max continuous_snd).subtype_mk _

theorem clamped_read (p : deep) (hp : 2≤p.val.2) :
    clamped x d n p.val=(posting n x d S p).val := by
  apply congrArg (openEndMap (d:=d.disk) false)
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact max_eq_right hp

def sourceSupport : Set (UnitS3×ℝ) :=
  (NativeCompactCore.core_compactlySupported s).choose

theorem sourceSupport_compact : IsCompact (sourceSupport x d n S hS hAb anchor s) :=
  (NativeCompactCore.core_compactlySupported s).choose_spec.1

theorem sourceSupport_zero (p : UnitS3×ℝ) (hp : p∉sourceSupport x d n S hS hAb anchor s) :
    tangent x d S hS hAb anchor J C cv s p=0 :=
  P043RotationPartialCopy.tangent_zero_outside x d S hS hAb anchor J C cv s
    (sourceSupport x d n S hS hAb anchor s)
    (NativeCompactCore.core_compactlySupported s).choose_spec.2 p hp

def supportSet : Set (Completion.Ambient d.disk) :=
  clamped x d n '' sourceSupport x d n S hS hAb anchor s

theorem supportSet_compact : IsCompact (supportSet x d n S hS hAb anchor s) :=
  (sourceSupport_compact x d n S hS hAb anchor s).image (clamped_continuous x d n S)

theorem supportSet_inside (q : Completion.Ambient d.disk)
    (hq : q∈supportSet x d n S hS hAb anchor s) :
    ∃ (y : UnitS3) (t : Completion.PositiveTime), 2≤t.val ∧
      q=openEndMap (d:=d.disk) false (incomingNativeSphereMap n y,t) := by
  obtain ⟨p,hp,rfl⟩ := hq
  exact ⟨p.1,⟨max 2 p.2,lt_of_lt_of_le (show (0 : ℝ)<2 by norm_num) (le_max_left (2 : ℝ) p.2)⟩,le_max_left _ _,rfl⟩

theorem section_zero (p : deep)
    (hp : (posting n x d S p).val∉supportSet x d n S hS hAb anchor s) :
    P043OriginalIncomingInverseTensor.weightedSection x d n S hS hAb anchor hn B s p=0 := by
  by_cases ht : p.val.2≤2
  · have hlow : p.val.2≤2+B.gamma/3 := by have hg : 0 < B.gamma := B.gamma_pos;linarith
    apply ContinuousMultilinearMap.ext
    intro v
    change gIncoming x d n S hn anchor B p.val •
      (tangent x d S hS hAb anchor J C cv s p.val v)=0
    rw [(incoming_lower x d n S hn anchor B p.val hlow).2]
    exact zero_smul ℝ _
  · have hnot : p.val∉sourceSupport x d n S hS hAb anchor s := by
      intro hk
      exact hp ⟨p.val,hk,clamped_read x d n S p (le_of_lt (lt_of_not_ge ht))⟩
    apply ContinuousMultilinearMap.ext
    intro v
    change gIncoming x d n S hn anchor B p.val •
      (tangent x d S hS hAb anchor J C cv s p.val v)=0
    have hv : tangent x d S hS hAb anchor J C cv s p.val v=0 :=
      congrArg (fun U : ContinuousMultilinearMap ℝ (fun _ : Fin r=>VT) V0 => U v)
        (sourceSupport_zero x d n S hS hAb anchor s p.val hnot)
    rw [hv]
    exact smul_zero _

theorem tensor_zero (q : Complement S.completion)
    (hq : q.val∉supportSet x d n S hS hAb anchor s) :
    P043OriginalIncomingInverseTensor.tensor x d n S hS hAb anchor hR tau hn B s q=0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have h := P043SignedCoverPushforward.descend_zero_outside (posting n x d S)
    (derivative n x d S hS hn) (colour n x d S hS hAb anchor hR tau)
    (P043OriginalIncomingInverseTensor.weightedSection x d n S hS hAb anchor hn B s)
    (Subtype.val ⁻¹' supportSet x d n S hS hAb anchor s)
    (section_zero x d n S hS hAb anchor hn B s) q hq
  apply ContinuousMultilinearMap.ext
  intro v
  change actualOriginalFrame S.bundle q
    (P043OriginalIncomingInverseTensor.modelTensor x d n S hS hAb anchor hR tau hn B s q v)=0
  change P043OriginalIncomingInverseTensor.modelTensor x d n S hS hAb anchor hR tau hn B s q=0 at h
  rw [h]
  exact map_zero _

#print axioms supportSet_compact
#print axioms tensor_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingInverseSupport

end
end SourceAssemblyPart8

/-! Original helper P043OriginalIncomingInverseCoverage; exact post-import bytes follow. -/
section SourceAssemblyPart9

/-! Complete local coverage of the incoming inverse SOURCE on the
unchanged original atlas: genuine regular physical inverses, retargeted
full normal lifts at every branch point, and zero outside actual support. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingInverseCoverage
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingBallNative001
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261125.P003 BoundaryConnectionRestriction
open BoundaryNativeEndFullChart BoundaryFullNativeCover
open Geometry.GG13 Geometry.GG14 Geometry.GG16 Geometry.GG25Axis
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037ActualNative P037ActualProductDeck P037SameWitness
open P043RotationNativeCoordinates P043RotationPhysicalCutoff
open P043OriginalIncomingInverseGeometry P043OriginalIncomingInverseSupport
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036LocalSmoothDescent KnotHolonomy.P036NativeLocalSmoothPullback
open KnotHolonomy.P036NativeChartGlobalization KnotHolonomy.P043OriginalEndReferenceTransport
open KnotHolonomy.P043OriginalFullEndLift
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
open Geometry.GG25Canonical (axisPlane)
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local notation "Y" => UnitS3
local notation "J" => SphereTimeModel
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "cv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "base" => incomingCylinderFiniteDiffeomorph n
variable {r : ℕ} (s : OrderedCore x d S hS hAb anchor J C cv r)
  (hs : OrderedSigned x d S hS hAb anchor D26 J C cv (incomingCylinderFiniteDiffeomorph n) s)
local notation "T" => P043OriginalIncomingInverseTensor.tensor x d n S hS hAb anchor hR tau hn w.B s
local notation "K" => supportSet x d n S hS hAb anchor s
local notation "A" => originalNativeAtlas S

theorem regular_lift (q : Complement S.completion) (hq : q.val∈K) :
    ∃p : deep,posting n x d S p=q := by
  obtain ⟨y,t,ht,he⟩ := supportSet_inside x d n S hS hAb anchor s q.val hq
  have hyr : incomingNativeSphereMap n y∉range unknotRepresentative := by
    rintro ⟨c,hc⟩
    apply q.property
    refine ⟨endSurfacePoint (d:=d.disk) false t c,?_⟩
    rw [surfaceMap_endSurfacePoint,he]
    exact congrArg (openEndMap (d:=d.disk) false) (Prod.ext hc rfl)
  have ht1 : (1 : ℝ)<t.val := lt_of_lt_of_le (show (1 : ℝ)<2 by norm_num) ht
  let p : deep := ⟨(y,t.val),fun hy=>hyr
    ((KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryNative001.incomingNativeSphereMap_divisor_iff n y).mpr hy),ht1⟩
  refine ⟨p,?_⟩
  apply Subtype.ext
  change (P043OriginalIncomingCylinderTensor.point x d n S (activePoint p)).val=q.val
  exact he.symm

set_option maxHeartbeats 2400000 in
include pos hs in
private theorem p043IncomingCoverageOrdinaryNonempty (q : Complement S.completion) (z : Model 4)
    (hz : z∈(A).domain (.inr q)) (hp : (A).projection (.inr q) z∈K) :
    Nonempty (LocalSmoothData ((A).domain (.inr q)) (originalNativeOffAxisSet S (.inr q))
    (rawNativeReading S T (.inr q)) z) := by
  classical
  let q0 := originalRegularPoint S q z
  obtain ⟨p,hp0⟩ := regular_lift x d n S hS hAb anchor s q0 hp
  let D := P043OriginalIncomingInverseCharts.cylinderChart x d n S hS hn p
  have hd : D p.val=q0 := by
    rw [P043OriginalIncomingInverseCharts.cylinderChart_read x d n S hS hn p p.val
      (P043OriginalIncomingInverseCharts.cylinderChart_mem x d n S hS hn p)]
    have hi : (P043OriginalIncomingInverseCharts.inclusion p).symm p.val=p :=
      (P043OriginalIncomingInverseCharts.inclusion p).left_inv (mem_univ p)
    rw [hi]
    exact hp0
  have hcenter := P043OriginalRegularPushforwardLocal.change_center x d S J D q z hz p.val
    (P043OriginalIncomingInverseCharts.cylinderChart_mem x d n S hS hn p) hd
  exact ⟨P043OriginalIncomingInverseRegular.localData x d n S hS hAb pos anchor hR tau hn w.B D26 s hs
    p q z hcenter⟩

include pos hs in
def ordinaryData (q : Complement S.completion) (z : Model 4)
    (hz : z∈(A).domain (.inr q)) (hp : (A).projection (.inr q) z∈K) :
    LocalSmoothData ((A).domain (.inr q)) (originalNativeOffAxisSet S (.inr q))
      (rawNativeReading S T (.inr q)) z := @Classical.choice
  (LocalSmoothData ((A).domain (.inr q)) (originalNativeOffAxisSet S (.inr q))
    (rawNativeReading S T (.inr q)) z) (p043IncomingCoverageOrdinaryNonempty x d n S hS hAb pos anchor hR tau hn w D26 s hs q z hz hp)

include pos hs in
def offAxisData (j : OriginalNativeChart S) (z : OriginalNativeOffAxis S j)
    (hp : (A).projection j z.val∈K) :
    LocalSmoothData ((A).domain j) (originalNativeOffAxisSet S j) (rawNativeReading S T j) z.val := by
  let q := originalNativePoint S j z
  let y := regularCenter S q
  have he : (A).projection j z.val=(A).projection (.inr q) y :=
    (congrArg Subtype.val (regularCenter_point S q)).symm
  have hq : (A).projection (.inr q) y∈K := he ▸ hp
  exact P043OriginalLocalDataTransfer.atSamePoint S T j (.inr q) z.val y z.property.1
    (regularCenter_mem S q) he
    (ordinaryData x d n S hS hAb pos anchor hR tau hn w D26 s hs q y (regularCenter_mem S q) hq)

set_option maxHeartbeats 9600000 in
set_option diagnostics false in
include pos hs in
private theorem p043IncomingCoverageAxisNonempty (p : Completion.Surface d.disk) (z : Model 4)
    (hz : z∈(A).domain (.inl p)) (hz0 : normalProjection z=0)
    (hp : (A).projection (.inl p) z∈K) :
    Nonempty (LocalSmoothData ((A).domain (.inl p)) (originalNativeOffAxisSet S (.inl p))
    (rawNativeReading S T (.inl p)) z) := by
  classical
  obtain ⟨y,t,ht,he⟩ := supportSet_inside x d n S hS hAb anchor s
    ((A).projection (.inl p) z) hp
  change uniformizingMap S.completion n (S.atlas.charts p).chart z=
    openEndMap (d:=d.disk) false (incomingNativeSphereMap n y,t) at he
  have ht1 : 1<t.val := by linarith
  have hyk : incomingNativeSphereMap n y∈range unknotRepresentative := by
    by_contra hyr
    let p0 : deep := ⟨(y,t.val),fun hy=>hyr
      ((KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryNative001.incomingNativeSphereMap_divisor_iff n y).mpr hy),ht1⟩
    have hp0 : (posting n x d S p0).val=uniformizingMap S.completion n (S.atlas.charts p).chart z := by
      change (P043OriginalIncomingCylinderTensor.point x d n S (activePoint p0)).val=_
      exact he.symm
    have hoff : z∈OffAxisSource n (S.atlas.charts p).chart :=
      ⟨hz,by rw [←hp0];exact (posting n x d S p0).property⟩
    exact ((originalOffAxis_iff_normalProjection_ne_zero S.bundle (S.atlas.charts p)).mp hoff).2 hz0
  obtain ⟨c,hc⟩ := hyk
  obtain ⟨p1,L,hL,hdeep⟩ := P043OriginalIncomingBandParameter.all_time_axis
    x d n S hn anchor w hS y c hc.symm t ht1
  have hphys : uniformizingMap S.completion n (S.atlas.charts p).chart z=
      fullEndTubePoint (d:=d.disk) false (BoundaryActualNormalIsometry.axisBasePoint (c,t)) := by
    rw [he]
    simp only [fullEndTubePoint,BoundaryActualNormalIsometry.axisBasePoint,KnotHolonomy.Family.KnotTubeMap.tubeMap_zero]
    exact congrArg (openEndMap (d:=d.disk) false) (Prod.ext hc.symm rfl)
  have htarget : fullEndTubePoint (d:=d.disk) false (BoundaryActualNormalIsometry.axisBasePoint (c,t))∈
      (S.atlas.charts p).chart.chart.target :=
    hphys ▸ (S.atlas.charts p).chart.chart.map_source hz
  let L' := atChartTime L hS y t ht1 c hL hc.symm t ht1 p htarget
  have hcenter : (y,t.val)∈L'.chart.source :=
    atChartTime_center L hS y t ht1 c hL hc.symm t ht1 p htarget
  have hvalue : L'.chart (y,t.val)=z :=
    atChartTime_value L hS y t ht1 c hL hc.symm t ht1 p htarget z hz hz0 hphys
  let a : axisPlane := ⟨z,hz0⟩
  have ha : a.val∈actualStrictTail S p := by
    refine ⟨hz,?_⟩
    change 1<actualAttachedTime d.disk (uniformizingMap S.completion n (S.atlas.charts p).chart z)
    rw [he,actualAttachedTime_openEnd_all]
    exact ht1
  have hLa : a.val∈L'.chart.target := by
    change z∈L'.chart.target
    exact (congrArg (fun q : Model 4 => q∈L'.chart.target) hvalue).mp
      (L'.chart.map_source hcenter)
  exact ⟨P043OriginalIncomingInverseNormal.localData x d n S hS hAb anchor hR tau hn w.B pos D26 s hs
    p L' a ha hLa⟩


include pos hs in
def axisData (p : Completion.Surface d.disk) (z : Model 4)
    (hz : z∈(A).domain (.inl p)) (hz0 : normalProjection z=0)
    (hp : (A).projection (.inl p) z∈K) :
    LocalSmoothData ((A).domain (.inl p)) (originalNativeOffAxisSet S (.inl p))
      (rawNativeReading S T (.inl p)) z := @Classical.choice
  (LocalSmoothData ((A).domain (.inl p)) (originalNativeOffAxisSet S (.inl p))
    (rawNativeReading S T (.inl p)) z) (p043IncomingCoverageAxisNonempty x d n S hS hAb pos anchor hR tau hn w D26 s hs p z hz hz0 hp)

include pos hs in
def localData : P043RotationOriginalLocalCore.LocalData S T := by
  classical
  letI : T2Space (Completion.Ambient d.disk) := S.completion.ambientT2
  intro j z hz
  by_cases hp : (A).projection j z∈K
  · cases j with
    | inr q => exact ⟨ordinaryData x d n S hS hAb pos anchor hR tau hn w D26 s hs q z hz hp⟩
    | inl p =>
      by_cases hz0 : normalProjection z=0
      · exact ⟨axisData x d n S hS hAb pos anchor hR tau hn w D26 s hs p z hz hz0 hp⟩
      · have hoff := (originalOffAxis_iff_normalProjection_ne_zero S.bundle (S.atlas.charts p)).mpr ⟨hz,hz0⟩
        exact ⟨offAxisData x d n S hS hAb pos anchor hR tau hn w D26 s hs (.inl p) ⟨z,hoff⟩ hp⟩
  · exact ⟨zeroLocalData S T K (supportSet_compact x d n S hS hAb anchor s).isClosed
      (tensor_zero x d n S hS hAb anchor hR tau hn w.B s) j z hz hp⟩

#print axioms regular_lift
#print axioms localData
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingInverseCoverage

end
end SourceAssemblyPart9

/-! Original helper P043OriginalIncomingInverseCore; exact post-import bytes follow. -/
section SourceAssemblyPart10

/-! Full original SOURCE inverse core of the incoming physical end.
The actual descended tensor is extended through every original normal
axis using the proved local models and its literal compact support. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingInverseCore
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037ActualNative P037ActualProductDeck P037SameWitness
open P043RotationNativeCoordinates P043OriginalIncomingInverseSupport
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local notation "J" => SphereTimeModel
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "cv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "base" => incomingCylinderFiniteDiffeomorph n
variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
  (s : OrderedCore x d S hS hAb anchor J C cv r)
  (hs : OrderedSigned x d S hS hAb anchor D26 J C cv (incomingCylinderFiniteDiffeomorph n) s)
local notation "T" => P043OriginalIncomingInverseTensor.tensor x d n S hS hAb anchor hR tau hn w.B s
local notation "K" => supportSet x d n S hS hAb anchor s

def core : OriginalCore S r R :=
  P043RotationOriginalLocalCore.core S T
    (P043OriginalIncomingInverseCoverage.localData x d n S hS hAb pos anchor hR tau hn w D26 s hs)
    K (supportSet_compact x d n S hS hAb anchor s)
    (tensor_zero x d n S hS hAb anchor hR tau hn w.B s) R

theorem core_physical :
    physicalTensor S R (core x d n S hS hAb pos anchor hR tau hn w D26 R s hs)=T :=
  P043RotationOriginalLocalCore.core_physical S T
    (P043OriginalIncomingInverseCoverage.localData x d n S hS hAb pos anchor hR tau hn w D26 s hs)
    K (supportSet_compact x d n S hS hAb anchor s)
    (tensor_zero x d n S hS hAb anchor hR tau hn w.B s) R

theorem core_read (j : OriginalNativeChart S) (z : OriginalNativeOffAxis S j)
    (v : Fin r→Model 4) :
    (core x d n S hS hAb pos anchor hR tau hn w D26 R s hs).val j z.val v=nativeRead S T j z v :=
  P043RotationOriginalLocalCore.core_read S T
    (P043OriginalIncomingInverseCoverage.localData x d n S hS hAb pos anchor hR tau hn w D26 s hs)
    K (supportSet_compact x d n S hS hAb anchor s)
    (tensor_zero x d n S hS hAb anchor hR tau hn w.B s) R j z v

#print axioms core
#print axioms core_physical
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingInverseCore

end
end SourceAssemblyPart10

/-! Original helper P043OriginalIncomingInverseLinearity; exact post-import bytes follow. -/
section SourceAssemblyPart11

/-! Linearity of the actual incoming SOURCE inverse. Every physical
representative is chosen independently of the input tensor; equality of
the full original cores follows from physical reconstruction injectivity. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingInverseCore
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037ActualNative P037ActualProductDeck P037SameWitness
open P039FlatSignedSource P043RotationNativeCoordinates
open P043OriginalIncomingInverseGeometry P043OriginalIncomingInverseTensor
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P026Ordinary
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local notation "J" => SphereTimeModel
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "cv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "base" => incomingCylinderFiniteDiffeomorph n
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

section P043IncomingInverseTensorLinearityScalarScope
local instance p043IncomingInverseOrderedCoreSMul {r : ℕ} :
    SMul ℝ (OrderedCore x d S hS hAb anchor J C cv r) :=
  (Submodule.module (OrderedCore x d S hS hAb anchor J C cv r)).toSMul

theorem tensor_add {r : ℕ} (s t : OrderedCore x d S hS hAb anchor J C cv r) :
    tensor x d n S hS hAb anchor hR tau hn w.B (s+t)=
      tensor x d n S hS hAb anchor hR tau hn w.B s+tensor x d n S hS hAb anchor hR tau hn w.B t := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  by_cases h : ∃p : deep,posting n x d S p=q
  · change actualOriginalFrame S.bundle q
      (modelTensor x d n S hS hAb anchor hR tau hn w.B (s+t) q v)=
      actualOriginalFrame S.bundle q (modelTensor x d n S hS hAb anchor hR tau hn w.B s q v)+
      actualOriginalFrame S.bundle q (modelTensor x d n S hS hAb anchor hR tau hn w.B t q v)
    simp only [modelTensor,P043SignedCoverPushforward.descend,dif_pos h,
      P043SignedCoverPushforward.pushed_apply]
    let p : deep := Classical.choose h
    let v' : Fin r→Model 3×ℝ :=
      fun a=>(derivative n x d S hS hn p).symm (v a)
    let a : ℝ := P043RotationPhysicalCutoff.gIncoming x d n S hn anchor w.B p.val
    change actualOriginalFrame S.bundle q
        (colour n x d S hS hAb anchor hR tau p
          (a • tangent x d S hS hAb anchor J C cv (s+t) p.val v'))=
      actualOriginalFrame S.bundle q
        (colour n x d S hS hAb anchor hR tau p
          (a • tangent x d S hS hAb anchor J C cv s p.val v'))+
      actualOriginalFrame S.bundle q
        (colour n x d S hS hAb anchor hR tau p
          (a • tangent x d S hS hAb anchor J C cv t p.val v'))
    have hT : tangent x d S hS hAb anchor J C cv (s+t) p.val v'=
        tangent x d S hS hAb anchor J C cv s p.val v'+
          tangent x d S hS hAb anchor J C cv t p.val v' :=
      DFunLike.congr_fun
        (P043RotationNativeSourceLinearity.tangent_add x d S hS hAb anchor J C cv s t p.val) v'
    have hW := (congrArg (fun z : V0=>a•z) hT).trans
      (smul_add a (tangent x d S hS hAb anchor J C cv s p.val v')
        (tangent x d S hS hAb anchor J C cv t p.val v'))
    have hC := (congrArg (colour n x d S hS hAb anchor hR tau p) hW).trans
      (map_add (colour n x d S hS hAb anchor hR tau p)
        (a • tangent x d S hS hAb anchor J C cv s p.val v')
        (a • tangent x d S hS hAb anchor J C cv t p.val v'))
    exact (congrArg (actualOriginalFrame S.bundle q) hC).trans
      (map_add (actualOriginalFrame S.bundle q)
        (colour n x d S hS hAb anchor hR tau p
          (a • tangent x d S hS hAb anchor J C cv s p.val v'))
        (colour n x d S hS hAb anchor hR tau p
          (a • tangent x d S hS hAb anchor J C cv t p.val v')))
  · change tensor x d n S hS hAb anchor hR tau hn w.B (s+t) q v=
      tensor x d n S hS hAb anchor hR tau hn w.B s q v+
        tensor x d n S hS hAb anchor hR tau hn w.B t q v
    have hst : tensor x d n S hS hAb anchor hR tau hn w.B (s+t) q v=0 :=
      DFunLike.congr_fun (tensor_outside x d n S hS hAb anchor hR tau hn w.B (s+t) q h) v
    have hs : tensor x d n S hS hAb anchor hR tau hn w.B s q v=0 :=
      DFunLike.congr_fun (tensor_outside x d n S hS hAb anchor hR tau hn w.B s q h) v
    have ht : tensor x d n S hS hAb anchor hR tau hn w.B t q v=0 :=
      DFunLike.congr_fun (tensor_outside x d n S hS hAb anchor hR tau hn w.B t q h) v
    have hsum := (congrArg₂ (fun a b : ASDAdjoint.Fiber S.bundle q=>a+b) hs ht).trans
      (add_zero (0 : ASDAdjoint.Fiber S.bundle q))
    exact hst.trans hsum.symm

theorem tensor_smul {r : ℕ} (c : ℝ) (s : OrderedCore x d S hS hAb anchor J C cv r) :
    tensor x d n S hS hAb anchor hR tau hn w.B (c•s)=
      c•tensor x d n S hS hAb anchor hR tau hn w.B s := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  by_cases h : ∃p : deep,posting n x d S p=q
  · change actualOriginalFrame S.bundle q
      (modelTensor x d n S hS hAb anchor hR tau hn w.B (c•s) q v)=
      c•actualOriginalFrame S.bundle q (modelTensor x d n S hS hAb anchor hR tau hn w.B s q v)
    simp only [modelTensor,P043SignedCoverPushforward.descend,dif_pos h,
      P043SignedCoverPushforward.pushed_apply]
    let p : deep := Classical.choose h
    let v' : Fin r→Model 3×ℝ :=
      fun a=>(derivative n x d S hS hn p).symm (v a)
    let a : ℝ := P043RotationPhysicalCutoff.gIncoming x d n S hn anchor w.B p.val
    change actualOriginalFrame S.bundle q
        (colour n x d S hS hAb anchor hR tau p
          (a • tangent x d S hS hAb anchor J C cv (c•s) p.val v'))=
      c•actualOriginalFrame S.bundle q
        (colour n x d S hS hAb anchor hR tau p
          (a • tangent x d S hS hAb anchor J C cv s p.val v'))
    have hT : tangent x d S hS hAb anchor J C cv (c•s) p.val v'=
        c•tangent x d S hS hAb anchor J C cv s p.val v' :=
      DFunLike.congr_fun
        (P043RotationNativeSourceLinearity.tangent_smul x d S hS hAb anchor J C cv c s p.val) v'
    have hW := (congrArg (fun z : V0=>a•z) hT).trans
      (smul_comm a c (tangent x d S hS hAb anchor J C cv s p.val v'))
    have hC := (congrArg (colour n x d S hS hAb anchor hR tau p) hW).trans
      (map_smul (colour n x d S hS hAb anchor hR tau p) c
        (a • tangent x d S hS hAb anchor J C cv s p.val v'))
    exact (congrArg (actualOriginalFrame S.bundle q) hC).trans
      (map_smul (actualOriginalFrame S.bundle q) c
        (colour n x d S hS hAb anchor hR tau p
          (a • tangent x d S hS hAb anchor J C cv s p.val v')))
  · change tensor x d n S hS hAb anchor hR tau hn w.B (c•s) q v=
      c•tensor x d n S hS hAb anchor hR tau hn w.B s q v
    have hcs : tensor x d n S hS hAb anchor hR tau hn w.B (c•s) q v=0 :=
      DFunLike.congr_fun (tensor_outside x d n S hS hAb anchor hR tau hn w.B (c•s) q h) v
    have hs : tensor x d n S hS hAb anchor hR tau hn w.B s q v=0 :=
      DFunLike.congr_fun (tensor_outside x d n S hS hAb anchor hR tau hn w.B s q h) v
    have hzero := (congrArg (fun z : ASDAdjoint.Fiber S.bundle q=>c•z) hs).trans (smul_zero c)
    exact hcs.trans hzero.symm

end P043IncomingInverseTensorLinearityScalarScope

variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 1)
local notation "SC" => SignedCore x d S hS hAb anchor D26 J C cv base
local notation "inc" => signedInclusion x d S hS hAb anchor D26 J C cv base

def sourceCore (s : SC) : OriginalCore S 1 R1 :=
  core x d n S hS hAb pos anchor hR tau hn w D26 R1 (inc s)
    (signedInclusion_signed x d S hS hAb anchor D26 J C cv base s)

theorem sourceCore_physical (s : SC) :
    physicalTensor S R1 (sourceCore x d n S hS hAb pos anchor hR tau hn w D26 R1 s)=
      tensor x d n S hS hAb anchor hR tau hn w.B (inc s) :=
  core_physical x d n S hS hAb pos anchor hR tau hn w D26 R1 (inc s)
    (signedInclusion_signed x d S hS hAb anchor D26 J C cv base s)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 300000 in
def sourceLinear : SC→ₗ[ℝ]OriginalCore S 1 R1 where
  toFun := sourceCore x d n S hS hAb pos anchor hR tau hn w D26 R1
  map_add' s t := by
    apply KnotHolonomy.P043RotationOriginalCoreExt.physicalTensor_injective S R1
    have hLeft := sourceCore_physical x d n S hS hAb pos anchor hR tau hn w D26 R1 (s+t)
    have hInput := congrArg
      (fun q : OrderedCore x d S hS hAb anchor J C cv 1 =>
        tensor x d n S hS hAb anchor hR tau hn w.B q)
      ((signedInclusion x d S hS hAb anchor D26 J C cv base).map_add s t)
    have hTensor := tensor_add x d n S hS hAb anchor hR tau hn w (inc s) (inc t)
    have hRead := congrArg₂ (fun a b : CovariantTensor S.bundle 1 => a+b)
      (sourceCore_physical x d n S hS hAb pos anchor hR tau hn w D26 R1 s)
      (sourceCore_physical x d n S hS hAb pos anchor hR tau hn w D26 R1 t)
    have hPhysical := (physicalTensorLinear S R1).map_add
      (sourceCore x d n S hS hAb pos anchor hR tau hn w D26 R1 s)
      (sourceCore x d n S hS hAb pos anchor hR tau hn w D26 R1 t)
    exact hLeft.trans (hInput.trans (hTensor.trans (hRead.symm.trans hPhysical.symm)))
  map_smul' c s := by
    change sourceCore x d n S hS hAb pos anchor hR tau hn w D26 R1 (c•s)=
      c•sourceCore x d n S hS hAb pos anchor hR tau hn w D26 R1 s
    apply KnotHolonomy.P043RotationOriginalCoreExt.physicalTensor_injective S R1
    have hLeft := sourceCore_physical x d n S hS hAb pos anchor hR tau hn w D26 R1 (c•s)
    have hInput := congrArg
      (fun q : OrderedCore x d S hS hAb anchor J C cv 1 =>
        tensor x d n S hS hAb anchor hR tau hn w.B q)
      ((signedInclusion x d S hS hAb anchor D26 J C cv base).map_smul c s)
    have hTensor := tensor_smul x d n S hS hAb anchor hR tau hn w c (inc s)
    have hRead := congrArg (fun q : CovariantTensor S.bundle 1 => c•q)
      (sourceCore_physical x d n S hS hAb pos anchor hR tau hn w D26 R1 s)
    have hPhysical := (physicalTensorLinear S R1).map_smul c
      (sourceCore x d n S hS hAb pos anchor hR tau hn w D26 R1 s)
    exact hLeft.trans (hInput.trans (hTensor.trans (hRead.symm.trans hPhysical.symm)))

theorem sourceLinear_physical (s : SC) :
    physicalTensor S R1 (sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 s)=
      tensor x d n S hS hAb anchor hR tau hn w.B (inc s) :=
  sourceCore_physical x d n S hS hAb pos anchor hR tau hn w D26 R1 s

#print axioms sourceLinear
#print axioms sourceLinear_physical
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingInverseCore

end
end SourceAssemblyPart11

/-! Original helper P043OriginalOutgoingInverseCharts; exact post-import bytes follow. -/
section SourceAssemblyPart12

/-! Genuine local physical inverses of the original outgoing end map.
The inverse function theorem is applied on the real deep regular cover;
the resulting cylinder chart keeps the actual physical point map. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingInverseCharts
open Geometry.GG41Product
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG41Original
open P037OriginalFlat P037ActualNative P037ActualProductDeck
open P043OriginalOutgoingInverseGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hn : 0<n) (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)
local notation "Y" => OutgoingBoundary x d n
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ Y := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)
local notation "J" => OutgoingNativeProductModel
local notation "VT" => BoundaryCoord×ℝ
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn

theorem posting_smooth :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiff J (𝓡 4) ∞ (posting x d n S) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (P043OriginalOutgoingCylinderTensor.point_smooth x d n S).comp
    (activePoint_smooth x d n)

theorem activePoint_derivative (p : deep x d n) :
    (mfderiv J J (activePoint x d n) p : VT→L[ℝ]VT)=ContinuousLinearMap.id ℝ VT := by
  have he : (Subtype.val ∘ activePoint x d n)=ᶠ[𝓝 p]
      (Subtype.val : deep x d n→Y×ℝ) := Filter.Eventually.of_forall (fun _=>rfl)
  have hd := he.mfderiv_eq (I:=J) (I':=J)
  rw [mfderiv_comp p
    ((contMDiff_subtype_val (I:=J) (n:=∞)
      (U:=P043OriginalOutgoingCylinderTensor.active x d n) (activePoint x d n p)).mdifferentiableAt (by simp))
    ((activePoint_smooth x d n p).mdifferentiableAt (by simp)),
    GC01.openSubtype_mfderiv_identity,GC01.openSubtype_mfderiv_identity] at hd
  exact hd

theorem posting_derivative (p : deep x d n) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (derivative x d n hn S hS anchor B p).toContinuousLinearMap=
      mfderiv J (𝓡 4) (posting x d n S) p := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  change _=mfderiv J (𝓡 4)
    (P043OriginalOutgoingCylinderTensor.point x d n S ∘ activePoint x d n) p
  rw [mfderiv_comp p
    ((P043OriginalOutgoingCylinderTensor.point_smooth x d n S (activePoint x d n p)).mdifferentiableAt (by simp))
    ((activePoint_smooth x d n p).mdifferentiableAt (by simp)),activePoint_derivative]
  apply ContinuousLinearMap.ext
  intro v
  exact derivative_read x d n hn S hS anchor B p v

include hS hn anchor B in
theorem posting_bijective_derivative (p : deep x d n) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    Bijective (mfderiv J (𝓡 4) (posting x d n S) p : VT→L[ℝ]Model 4) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  rw [←posting_derivative x d n S hS hn anchor B p]
  exact (derivative x d n hn S hS anchor B p).bijective

def inclusion (p : deep x d n) : PartialDiffeomorph J J (deep x d n) (Y×ℝ) ∞ :=
  P037OpenPartial.inclusion J (deep x d n) ⟨p⟩

def oldIndex (p : deep x d n) :=
  (P043OutgoingCylinderAtlas.oldCharts_cover x d n hn p.val).choose

def domainChart (p : deep x d n) : PartialDiffeomorph J (𝓡 4) (deep x d n) (Model 4) ∞ :=
  (inclusion x d n p).trans (C (oldIndex x d n hn p))

theorem domainChart_mem (p : deep x d n) : p∈(domainChart x d n hn p).source :=
  ⟨mem_univ _,(P043OutgoingCylinderAtlas.oldCharts_cover x d n hn p.val).choose_spec⟩

theorem original_target_mem (p : deep x d n) :
    posting x d n S p∈(originalRegularLocalChart S (posting x d n S p)).target := by
  have h := (originalRegularLocalChart S (posting x d n S p)).map_source
    (originalRegularLocalChart_mem S _ _ (regularCenter_mem S _))
  have he : originalRegularLocalChart S (posting x d n S p)
      (regularCenter S (posting x d n S p))=posting x d n S p := regularCenter_point S _
  rwa [he] at h

def physicalChart (p : deep x d n) :
    PartialDiffeomorph J (𝓡 4) (deep x d n) (Complement S.completion) ∞ :=
  P043SmoothInverseChart.Manifold.chart J (𝓡 4) (domainChart x d n hn p)
    (originalRegularLocalChart S (posting x d n S p)).symm (posting x d n S)
    (posting_smooth x d n S) (posting_bijective_derivative x d n S hS hn anchor B)
    p (domainChart_mem x d n hn p) (original_target_mem x d n S p)

theorem physicalChart_mem (p : deep x d n) : p∈(physicalChart x d n S hS hn anchor B p).source :=
  P043SmoothInverseChart.Manifold.chart_mem J (𝓡 4) (domainChart x d n hn p)
    (originalRegularLocalChart S (posting x d n S p)).symm (posting x d n S)
    (posting_smooth x d n S) (posting_bijective_derivative x d n S hS hn anchor B)
    p (domainChart_mem x d n hn p) (original_target_mem x d n S p)

theorem physicalChart_read (p q : deep x d n)
    (hq : q∈(physicalChart x d n S hS hn anchor B p).source) :
    physicalChart x d n S hS hn anchor B p q=posting x d n S q :=
  P043SmoothInverseChart.Manifold.chart_read J (𝓡 4) (domainChart x d n hn p)
    (originalRegularLocalChart S (posting x d n S p)).symm (posting x d n S)
    (posting_smooth x d n S) (posting_bijective_derivative x d n S hS hn anchor B)
    p (domainChart_mem x d n hn p) (original_target_mem x d n S p) q hq

def cylinderChart (p : deep x d n) :
    PartialDiffeomorph J (𝓡 4) (Y×ℝ) (Complement S.completion) ∞ :=
  (inclusion x d n p).symm.trans (physicalChart x d n S hS hn anchor B p)

theorem cylinderChart_mem (p : deep x d n) :
    p.val∈(cylinderChart x d n S hS hn anchor B p).source := by
  have hs : p∈(inclusion x d n p).source := mem_univ p
  have ht : p.val∈(inclusion x d n p).target := (inclusion x d n p).map_source hs
  have hi : (inclusion x d n p).symm p.val=p := (inclusion x d n p).left_inv hs
  have hp := physicalChart_mem x d n S hS hn anchor B p
  exact ⟨ht,(congrArg (fun y : deep x d n =>
    y∈(physicalChart x d n S hS hn anchor B p).source) hi).mpr hp⟩

theorem cylinderChart_deep (p : deep x d n) (q : Y×ℝ)
    (hq : q∈(cylinderChart x d n S hS hn anchor B p).source) : q∈deep x d n := by
  have h : q∈(inclusion x d n p).target := hq.1
  exact (congrArg (fun U : Set (Y×ℝ) => q∈U)
    (P037OpenPartial.inclusion_target J (deep x d n) ⟨p⟩)).mp h

theorem cylinderChart_read (p : deep x d n) (q : Y×ℝ)
    (hq : q∈(cylinderChart x d n S hS hn anchor B p).source) :
    cylinderChart x d n S hS hn anchor B p q=
      posting x d n S ((inclusion x d n p).symm q) :=
  physicalChart_read x d n S hS hn anchor B p _ hq.2

theorem inclusion_inverse_value (p : deep x d n) (q : Y×ℝ)
    (hq : q∈(inclusion x d n p).target) : ((inclusion x d n p).symm q).val=q :=
  (inclusion x d n p).right_inv hq

theorem inclusion_inverse_derivative (p : deep x d n) (q : Y×ℝ)
    (hq : q∈(inclusion x d n p).target) :
    (mfderiv J J (inclusion x d n p).symm q : VT→L[ℝ]VT)=ContinuousLinearMap.id ℝ VT := by
  let inc := inclusion x d n p
  have he : (Subtype.val ∘ inc.symm)=ᶠ[𝓝 q] (id : Y×ℝ→Y×ℝ) := by
    filter_upwards [inc.open_target.mem_nhds hq] with y hy
    exact inc.right_inv hy
  have hd := he.mfderiv_eq (I:=J) (I':=J)
  rw [mfderiv_comp q
    ((contMDiff_subtype_val (I:=J) (n:=∞) (U:=deep x d n) (inc.symm q)).mdifferentiableAt (by simp))
    (inc.symm.mdifferentiableAt (by simp) hq),GC01.openSubtype_mfderiv_identity,mfderiv_id] at hd
  exact hd

theorem cylinderChart_derivative (p : deep x d n) (q : Y×ℝ)
    (hq : q∈(cylinderChart x d n S hS hn anchor B p).source) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (mfderiv J (𝓡 4) (cylinderChart x d n S hS hn anchor B p) q : VT→L[ℝ]Model 4)=
      (derivative x d n hn S hS anchor B ((inclusion x d n p).symm q)).toContinuousLinearMap := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let inc := inclusion x d n p
  let P := physicalChart x d n S hS hn anchor B p
  have he : P=ᶠ[𝓝 (inc.symm q)] posting x d n S := by
    filter_upwards [P.open_source.mem_nhds hq.2] with y hy
    exact physicalChart_read x d n S hS hn anchor B p y hy
  have hinc : MDifferentiableAt J J (inc.symm : Y×ℝ→deep x d n) q :=
    (inc.symm.contMDiffOn_toFun.contMDiffAt
      (inc.open_target.mem_nhds hq.1)).mdifferentiableAt (by simp)
  change (mfderiv J (𝓡 4) (P ∘ inc.symm) q : VT→L[ℝ]Model 4)=_
  calc
    (mfderiv J (𝓡 4) (P ∘ inc.symm) q : VT→L[ℝ]Model 4) =
        (mfderiv J (𝓡 4) P (inc.symm q) : VT→L[ℝ]Model 4).comp
          (mfderiv J J inc.symm q : VT→L[ℝ]VT) :=
      mfderiv_comp (I := J) (I' := J) (I'' := 𝓡 4)
        (f := (inc.symm : Y×ℝ→deep x d n)) (g := (P : deep x d n→Complement S.completion)) q
        (P.mdifferentiableAt (by simp) hq.2) hinc
    _ = (mfderiv J (𝓡 4) P (inc.symm q) : VT→L[ℝ]Model 4).comp
        (ContinuousLinearMap.id ℝ VT) :=
      congrArg (fun D : VT→L[ℝ]VT =>
        (mfderiv J (𝓡 4) P (inc.symm q) : VT→L[ℝ]Model 4).comp D)
        (inclusion_inverse_derivative x d n p q hq.1)
    _ = (mfderiv J (𝓡 4) P (inc.symm q) : VT→L[ℝ]Model 4) :=
      ContinuousLinearMap.comp_id _
    _ = (mfderiv J (𝓡 4) (posting x d n S) (inc.symm q) : VT→L[ℝ]Model 4) :=
      he.mfderiv_eq (I := J) (I' := 𝓡 4)
    _ = (derivative x d n hn S hS anchor B (inc.symm q)).toContinuousLinearMap :=
      (posting_derivative x d n S hS hn anchor B (inc.symm q)).symm

#print axioms physicalChart
#print axioms cylinderChart_derivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingInverseCharts

end
end SourceAssemblyPart12
