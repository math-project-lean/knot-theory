import P043OrdinaryMetricReadback
import P053N12RetainedNormalizedCover

/-! Actual unchanged normalized ordinary charts cover every regular
original physical point in the beta-restricted retained piece. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
open Set Function Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OrdinaryPhysicalCoverage
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualTwoCapDivisor001
open Geometry.GG02.NormalizedFamily809 Geometry.GG06.Rescue809
open Geometry.GG02.OriginalFrame809 Geometry.GG02.Reentry983 Geometry.GG02.OriginalBeta809
open P026Ordinary
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

theorem point_projection (β : ℝ)
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain)
    (z : E4) (hz : z∈(retained809OrdinaryNormalizedChart x d n S β q a).domain) :
    ∃ p : capAttachmentOriginalPiece x d S.completion,
      p.val=(ordinaryPoint x d S q a z).val ∧
      (retained809OrdinaryNormalizedChart x d n S β q a).projection z=
        rightInclusion (actualTwoCapOverlap x d S.completion) p := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let L := retained950NativeGauge (retained809OrdinaryWeight x d n S q a.val)
  obtain ⟨_,p,hp,hproj⟩ := retained949_ordinary_parameter_readback
    x d n S q (L.symm z) hz.1
  refine ⟨p,?_,hproj⟩
  rw [ordinaryPoint_val x d S β q a z hz]
  exact hp.symm

theorem projection_eq_of_point_eq (β : ℝ)
    (q r : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain)
    (b : (retained949RegularChart x d n S r).domain)
    (z w : E4)
    (hz : z∈(retained809OrdinaryNormalizedChart x d n S β q a).domain)
    (hw : w∈(retained809OrdinaryNormalizedChart x d n S β r b).domain)
    (h : ordinaryPoint x d S q a z=ordinaryPoint x d S r b w) :
    (retained809OrdinaryNormalizedChart x d n S β q a).projection z=
      (retained809OrdinaryNormalizedChart x d n S β r b).projection w := by
  obtain ⟨p,hp,hz'⟩ := point_projection x d n S β q a z hz
  obtain ⟨s,hs,hw'⟩ := point_projection x d n S β r b w hw
  rw [hz',hw']
  congr 1
  exact Subtype.ext (hp.trans ((congrArg Subtype.val h).trans hs.symm))

theorem regular_coverage (β : ℝ) (p : Complement S.completion)
    (hp : p.val∈capAttachmentOriginalPiece x d S.completion)
    (hβ : p.val∈KnotHolonomy.ContractRevision20261109.SourceTruncatedCollarGluing.cutOpen
      S.completion (1+β)) :
    ∃ q : capAttachmentOriginalPiece x d S.completion,
    ∃ a : (retained949RegularChart x d n S q).domain,
    ∃ z : E4, z∈(retained809OrdinaryNormalizedChart x d n S β q a).domain ∧
      ordinaryPoint x d S q a z=p := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let q : capAttachmentOriginalPiece x d S.completion := ⟨p.val,hp⟩
  let inc := rightInclusion (actualTwoCapOverlap x d S.completion)
  let C := retained949RegularCoordinate x d n S q
  have hnot : inc q∉actualTwoCapDivisor x d S.completion := by
    intro h
    exact p.property ((actualTwoCapDivisor_original_readback x d S.completion q).mp h)
  have ht : inc q∈C.target := by
    rw [retained949_regular_range]
    exact ⟨q,⟨mem_chart_source E4 q,hnot⟩,rfl⟩
  let y := C.symm (inc q)
  have hy : y∈(retained949RegularChart x d n S q).domain := C.map_target ht
  have he : (retained949RegularChart x d n S q).projection y=inc q := C.right_inv ht
  let a : (retained949RegularChart x d n S q).domain := ⟨y,hy⟩
  have hb : (retained949RegularChart x d n S q).projection a.val∈
      actual950RetainedBetaImage x d S.completion β := by
    rw [he]
    exact (actual950_retained_beta_readback x d S.completion β q).mpr hβ
  let L := retained950NativeGauge (retained809OrdinaryWeight x d n S q a.val)
  have hc := retained809_ordinary_normalized_center x d n S β q a hb
  refine ⟨q,a,L a.val,hc.1,?_⟩
  apply Subtype.ext
  rw [ordinaryPoint_val x d S β q a (L a.val) hc.1]
  change (retained949OrdinaryParameter x d n S q) (L.symm (L a.val))=p.val
  rw [ContinuousLinearEquiv.symm_apply_apply]
  obtain ⟨_,r,hr,hproj⟩ := retained949_ordinary_parameter_readback x d n S q a.val a.property
  have hrq : r=q := (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).injective
    (hproj.symm.trans he)
  exact hr.trans (congrArg Subtype.val hrq)

#print axioms regular_coverage
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OrdinaryPhysicalCoverage
