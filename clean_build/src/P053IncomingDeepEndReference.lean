import P053ActualCastValueBridge
import P053OriginalEndFrameTransport
import P053OriginalDeepEndGeometry

/- Original unverified module: P053IncomingDeepEndFrames; public declarations retained. -/
/- Original source P053IncomingDeepEndParallel.lean; SHA256 67a82b2ea15345503e3bdc3010699b3deeb9f3f55cb529bea1f5533386bc61fa. -/
/-! The original incoming cap gauge, sampled on one genuine attachment
slice, is parallel on the whole physical product end. The actual original
end connection has the same boundary pullback at all positive times.
The four-dimensional derivative includes arbitrary time components.
The reference attachment parameter remains inside its original domain. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingDeepEnd
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeCoverCoefficientCurvature
open NativeEndHilbertAlongMap NativeCovariantCalculus NativeProductEndAdjointFrame
open NativeProductEndSmoothOneForm NativeProductEndCoordinateChart PositiveWeightSupply
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapComplement
open SourceActualTwoCapEndFrame SourceActualTwoCapEndFrameSmooth
open SourceActualTwoCapFrameConnection SourceActualTwoCapComplement
open SourceActualIncomingRadialProjection001 SourceActualIncomingBoundaryNative001
open Geometry.GG41Product
open P026Ordinary P037OriginalProduct P053OriginalEndFull
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local notation "Ip" => (𝓡 3).prod 𝓘(ℝ,ℝ)


def referenceParameter (c : capAttachmentTimeOpen x d)
    (p : Complement unknotRepresentative × Completion.PositiveTime) :
    Geometry.P012IncomingFrame.IncomingPuncturedCollarParameters x d := (p.1,c)


def isometry (c : capAttachmentTimeOpen x d)
    (p : Complement unknotRepresentative × Completion.PositiveTime) :
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  P026IncomingGlobal.isometry x d S hS hAb anchor hR
    (incomingSourcePoint x d n S p)
    (incomingAttachmentComplementPoint x d (referenceParameter x d c p))


theorem isometry_smoothAt (c : capAttachmentTimeOpen x d)
    (Y : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → Complement unknotRepresentative × Completion.PositiveTime)
    (z : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (hY : ContMDiffAt (𝓡 4) SphereTimeModel ∞ Y z) :
    ContDiffAt ℝ ∞
      (fun y => (isometry x d S hS hAb anchor hR c (Y y)).toContinuousLinearEquiv.toContinuousLinearMap) z := by
  letI : NeZero n := ⟨hS.metric.1.ne'⟩
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let R := fun y => referenceParameter x d c (Y y)
  have hRmap : ContMDiffAt (𝓡 4) Ip ∞ R z := hY.fst.prodMk contMDiffAt_const
  have hQ := (Geometry.P012IncomingFrame.incomingWholePuncturedCapPosting_smooth x d).contMDiffAt.comp z hRmap
  have hP := (incomingSourcePoint_smooth x d n S).contMDiffAt.comp z hY
  exact P026IncomingGlobal.isometry_smoothAt x d S hS hAb anchor hR
    (fun y => incomingSourcePoint x d n S (Y y))
    (fun y => incomingAttachmentComplementPoint x d (R y)) z
    (productPoint_mem S.completion false (incomingPhysicalParameter n (Y z))) hP hQ


/-- The PDE is derived from the actual P012 gauge at the reference slice
and the original end condition; no parallelism premise is introduced. -/
theorem parallel_along (c : capAttachmentTimeOpen x d)
    (Y : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → Complement unknotRepresentative × Completion.PositiveTime)
    (z : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (hY : ContMDiffAt (𝓡 4) SphereTimeModel ∞ Y z)
    (ht : 1 < (Y z).2.val) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (v : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (A : AdjointModel),
    fderiv ℝ (fun y => isometry x d S hS hAb anchor hR c (Y y) A) z v +
      actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint
        (incomingSourcePoint x d n S (Y z))
        (mfderiv (𝓡 4) (𝓡 4) (fun y => incomingSourcePoint x d n S (Y y)) z v)
        (isometry x d S hS hAb anchor hR c (Y z) A) = 0 := by
  letI : NeZero n := ⟨hS.metric.1.ne'⟩
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro v A
  let R := fun y => referenceParameter x d c (Y y)
  let P := fun y => incomingSourcePoint x d n S (Y y)
  let P0 := fun y => Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting
    x d n S.completion (R y)
  have hRmap : ContMDiffAt (𝓡 4) Ip ∞ R z := hY.fst.prodMk contMDiffAt_const
  have hP : ContMDiffAt (𝓡 4) (𝓡 4) ∞ P z :=
    (incomingSourcePoint_smooth x d n S).contMDiffAt.comp z hY
  have hP0 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ P0 z :=
    (Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting_smooth
      x d n S.completion).contMDiffAt.comp z hRmap
  have hp : (P z).val ∈ actualEndOpen S.completion false :=
    productPoint_mem S.completion false (incomingPhysicalParameter n (Y z))
  have hp0 : (P0 z).val ∈ actualEndOpen S.completion false :=
    Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting_mem
      x d n S.completion (R z)
  have htime : 1 < actualAttachedTime d.disk (P z).val := by
    change 1 < actualAttachedTime d.disk
      (nativeProductEndPoint S.completion false (incomingPhysicalParameter n (Y z))).val
    rw [productPoint_clock]
    exact ht
  let a : physicalEndOpen S.completion false := ⟨P z,hp⟩
  have hb : (fun y => endBoundary S.completion false a (P y)) =ᶠ[𝓝 z]
      (fun y => endBoundary S.completion false a (P0 y)) := by
    apply Filter.Eventually.of_forall
    intro y
    exact (productPoint_boundary S.completion false a (incomingPhysicalParameter n (Y y))).trans
      (Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting_endBoundary
        x d n S.completion a (R y)).symm
  have hc := coefficient_along_eq S.completion S.boundary false a a P P0 z hp hp0 hP hP0 hb v
  let K := fun y => Geometry.P012IncomingFrame.frameOperator x d S hS anchor hR hAb (R y) A
  have hK : ContDiffAt ℝ ∞ K z :=
    (((Geometry.P012IncomingFrame.frameOperator_smooth x d S hS anchor hR hAb).clm_apply
      (contMDiff_const (c := A))).contMDiffAt.comp z hRmap).contDiffAt
  have hk0 := P026IncomingGlobal.gauge_parallel_along x d S hS hAb anchor hR
    a P0 R z hRmap v A (Filter.EventuallyEq.rfl)
  have hk : fderiv ℝ K z v +
      actualEndBoundaryCoefficient (G := S.completion) S.boundary false a (P z)
        (mfderiv (𝓡 4) (𝓡 4) P z v) (K z) = 0 := by
    rw [hc]
    exact hk0
  exact actualEndParallel_toGlobal S.bundle S.adjoint S.reference S.nativeAdjoint
    S.boundary hS.ends false a P K z hp htime hP hK v hk

#print axioms isometry_smoothAt
#print axioms parallel_along
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingDeepEnd

end -- close the original noncomputable section

/- Original source P053IncomingDeepEndFibreReadback.lean; SHA256 3dfb386fad1a5879ba12d91076ed3c3c6830f8156a154a13bd0c5abddc95a3e0. -/
/-! Exact readback of the original incoming band fibre after transport to
an arbitrary positive physical end time. The reference native gauge is
evaluated at the same original attachment parameter. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingDeepEnd
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeCoverCoefficientCurvature PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapComplement
open SourceActualTwoCapEndFrame SourceActualIncomingNativeCapGauge001 SourceActualIncomingRadialProjection001
open SourceActualTwoCapFrameConnection SourceActualTwoCapComplement
open Geometry.GG01 Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre Window812 P026Ordinary
open P037OriginalProduct P037OriginalFlat P037SameWitness P037BandPoints
open P053OriginalDeepEnd P053OriginalEndFull
open KnotHolonomy.ContractRevision20261125.P003 BoundaryEndColour BoundaryConnectionRestriction
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
  (anchor : Circle) (w : Paired x d n S hn anchor) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)


def referenceAttachment : capAttachmentTimeOpen x d :=
  bandAttachmentTime x d n hn S anchor w.B (referenceOffset x d n S hn anchor w)

private theorem originalGlobal_cast {p q : Complement S.completion} (h : p = q)
    (J : InitialFibre x d S hS hAb anchor ≃ₗᵢ[ℝ] Fiber S.bundle p)
    (v : InitialFibre x d S hS hAb anchor) :
    (actualOriginalFrame S.bundle q).symm ((h ▸ J) v) =
      (actualOriginalFrame S.bundle p).symm (J v) := by
  subst q
  rfl



private theorem originalGlobal_heq {p q : Complement S.completion} (h : p = q)
    {a : Fiber S.bundle q} {b : Fiber S.bundle p} (hh : HEq a b) :
    (actualOriginalFrame S.bundle q).symm a =
      (actualOriginalFrame S.bundle p).symm b := by
  subst q
  exact congrArg (actualOriginalFrame S.bundle p).symm (eq_of_heq hh)

theorem actual_fibre_value_readback (y : Complement unknotRepresentative)
    (s : BandOffset w.B.gamma) (v : InitialFibre x d S hS hAb anchor) :
    HEq (incomingRegularBandFibre x d n S hn anchor w hS hAb hR y s v)
      (((initialFrame S hS hAb anchor).symm.trans
        (p012IncomingPhysicalFrame x d S hS anchor hR hAb
          (incomingOriginalSeam x d n hn S anchor w.B (y.val,s)).val
          (incomingRegularBandSeam_normal x d n S hn anchor w y s))) v) := by
  p053_actual_cast_neutral_bridge
    KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalProduct.incomingRegularBandFibre
    using P053.ActualCastValueBridge.dependent_cast_readback


/-- Seal the original P012 frame readback before substituting the full band seam. -/
theorem physicalFrame_global_coordinates
    (z : IncomingNativeFilledSeam x d n) (hz : z.val.2 ≠ 0) (A : AdjointModel) :
    (actualOriginalFrame S.bundle (p012IncomingPhysicalPoint x d S z hz)).symm
      (p012IncomingPhysicalFrame x d S hS anchor hR hAb z hz A) =
    P026IncomingGlobal.isometry x d S hS hAb anchor hR
      (p012IncomingPhysicalPoint x d S z hz)
      (incomingAttachmentComplementPoint x d (p012IncomingRegularParameter x d n z hz)) A := by
  have h := P026IncomingGlobal.physical_read x d S hS hAb anchor hR
    (p012IncomingRegularParameter x d n z hz) A
  change actualOriginalFrame S.bundle (p012IncomingPhysicalPoint x d S z hz)
    (P026IncomingGlobal.isometry x d S hS hAb anchor hR
      (p012IncomingPhysicalPoint x d S z hz)
      (incomingAttachmentComplementPoint x d (p012IncomingRegularParameter x d n z hz)) A) =
    p012IncomingPhysicalFrame x d S hS anchor hR hAb z hz A at h
  exact (congrArg (actualOriginalFrame S.bundle (p012IncomingPhysicalPoint x d S z hz)).symm h).symm.trans
    (LinearIsometryEquiv.symm_apply_apply _ _)


theorem referenceBand_global_coordinates (y : Complement unknotRepresentative)
    (A : AdjointModel) :
    (actualOriginalFrame S.bundle (incomingSourcePoint x d n S
      (y,bandPositiveTime x d n S hn anchor w (referenceOffset x d n S hn anchor w)))).symm
      (incomingRegularBandFibre x d n S hn anchor w hS hAb hR y
        (referenceOffset x d n S hn anchor w) (initialFrame S hS hAb anchor A)) =
    isometry x d S hS hAb anchor hR (referenceAttachment x d n S hn anchor w)
      (y,bandPositiveTime x d n S hn anchor w (referenceOffset x d n S hn anchor w)) A := by
  let s := referenceOffset x d n S hn anchor w
  let z := (incomingOriginalSeam x d n hn S anchor w.B (y.val,s)).val
  let hz := incomingRegularBandSeam_normal x d n S hn anchor w y s
  let r := p012IncomingRegularParameter x d n z hz
  have hr : r = (y,referenceAttachment x d n S hn anchor w) :=
    original_regular_parameter x d n S hn anchor w y s
  have hp := incomingRegularBandSourcePoint_eq x d n S hn anchor w y s
  have hc := originalGlobal_heq x d n S hp
    (actual_fibre_value_readback x d n S hn anchor w hS hAb hR y s
      (initialFrame S hS hAb anchor A))
  have hv :
      (((initialFrame S hS hAb anchor).symm.trans
        (p012IncomingPhysicalFrame x d S hS anchor hR hAb z hz))
        (initialFrame S hS hAb anchor A)) =
      p012IncomingPhysicalFrame x d S hS anchor hR hAb z hz A :=
    (LinearIsometryEquiv.trans_apply _ _ _).trans
      (congrArg (p012IncomingPhysicalFrame x d S hS anchor hR hAb z hz)
        (LinearIsometryEquiv.symm_apply_apply _ _))
  have hg := congrArg (actualOriginalFrame S.bundle (p012IncomingPhysicalPoint x d S z hz)).symm hv
  refine hc.trans (hg.trans ((physicalFrame_global_coordinates x d n S anchor hS hAb hR z hz A).trans ?_))
  exact congrArg₂ (fun p r => P026IncomingGlobal.isometry x d S hS hAb anchor hR p
    (incomingAttachmentComplementPoint x d r) A) hp hr


theorem incomingColour_global_coordinates
    (p : Complement unknotRepresentative × Completion.PositiveTime)
    (a : Fiber S.bundle (incomingSourcePoint x d n S p)) :
    incomingColour x d n S p a = BoundaryAdjointModel.modelIdentification.val
      (actualGlobalToEndFrame S.bundle false (incomingSourcePoint x d n S p)
        ((actualOriginalFrame S.bundle (incomingSourcePoint x d n S p)).symm a)) :=
  P053OriginalEndColour.endColour_global_coordinates S.bundle false
    (incomingPhysicalParameter n p).2 (incomingPhysicalParameter n p).1
    (productPoint_mem S.completion false (incomingPhysicalParameter n p)) a

theorem inverse_incomingColour_global_coordinates
    (p : Complement unknotRepresentative × Completion.PositiveTime) (b : HilbertSU2) :
    (actualOriginalFrame S.bundle (incomingSourcePoint x d n S p)).symm
      ((incomingColour x d n S p).symm b) =
    (actualGlobalToEndFrame S.bundle false (incomingSourcePoint x d n S p)).symm
      (BoundaryAdjointModel.modelIdentification.val.symm b) :=
  P053OriginalEndColour.inverse_endColour_global_coordinates S.bundle false
    (incomingPhysicalParameter n p).2 (incomingPhysicalParameter n p).1
    (productPoint_mem S.completion false (incomingPhysicalParameter n p)) b

theorem isometry_end_coordinates (c : capAttachmentTimeOpen x d)
    (p : Complement unknotRepresentative × Completion.PositiveTime) (A : AdjointModel) :
    actualGlobalToEndFrame S.bundle false (incomingSourcePoint x d n S p)
      (isometry x d S hS hAb anchor hR c p A) =
    Geometry.P012IncomingFrame.frameOperator x d S hS anchor hR hAb (p.1,c) A :=
  LinearIsometryEquiv.apply_symm_apply _ _


theorem referenceBand_end_coordinates (y : Complement unknotRepresentative)
    (A : AdjointModel) :
    incomingColour x d n S
      (y,bandPositiveTime x d n S hn anchor w (referenceOffset x d n S hn anchor w))
      (incomingRegularBandFibre x d n S hn anchor w hS hAb hR y
        (referenceOffset x d n S hn anchor w) (initialFrame S hS hAb anchor A)) =
      BoundaryAdjointModel.modelIdentification.val
        (Geometry.P012IncomingFrame.frameOperator x d S hS anchor hR hAb
          (y,referenceAttachment x d n S hn anchor w) A) := by
  let p := (y,bandPositiveTime x d n S hn anchor w (referenceOffset x d n S hn anchor w))
  have h := incomingColour_global_coordinates x d n S p
    (incomingRegularBandFibre x d n S hn anchor w hS hAb hR y
      (referenceOffset x d n S hn anchor w) (initialFrame S hS hAb anchor A))
  have hg := congrArg (fun a => BoundaryAdjointModel.modelIdentification.val
    (actualGlobalToEndFrame S.bundle false (incomingSourcePoint x d n S p) a))
      (referenceBand_global_coordinates x d n S hn anchor w hS hAb hR y A)
  exact h.trans (hg.trans (congrArg BoundaryAdjointModel.modelIdentification.val
    (isometry_end_coordinates x d n S anchor hS hAb hR
      (referenceAttachment x d n S hn anchor w) p A)))



#print axioms actual_fibre_value_readback
#print axioms physicalFrame_global_coordinates
#print axioms referenceBand_global_coordinates
#print axioms referenceBand_end_coordinates
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingDeepEnd
end
