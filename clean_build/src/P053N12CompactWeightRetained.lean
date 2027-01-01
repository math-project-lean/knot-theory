import P053N12OriginalFullBaseWeight
import P053N12RetainedScalarSmooth
import P026TruthAuditOrdinaryCoefficientReadback
/-! Full-axis local scalar readback from the exact original weight to every
unchanged retained normalized chart, including the ordinary chart branch. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactWeight
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open KnotHolonomy.P043OriginalWeight KnotHolonomy.P002I02
open Geometry.GG06.Rescue809 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.OriginalFrame809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry996

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

def retainedCopiedValue : ActualTwoCapAttachment x d S.completion → ℝ :=
  Function.extend (rightInclusion (actualTwoCapOverlap x d S.completion))
    (fun q : capAttachmentOriginalPiece x d S.completion =>
      (originalBaseWeight S hphi).val q.val) 1

theorem retainedCopiedValue_right (q : capAttachmentOriginalPiece x d S.completion) :
    retainedCopiedValue x d n S hphi (rightInclusion (actualTwoCapOverlap x d S.completion) q)=
      (originalBaseWeight S hphi).val q.val :=
  (rightInclusion_injective (actualTwoCapOverlap x d S.completion)).extend_apply _ _ q

theorem retainedCopiedValue_normal (β : ℝ) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p) (z : E4)
    (hz : z∈(retained809NormalizedChart x d n S hn β p a).domain) :
    retainedCopiedValue x d n S hphi ((retained809NormalizedChart x d n S hn β p a).projection z)=
      (originalBaseWeight S hphi).val
        (ASDGeometry.uniformizingMap S.completion n (S.atlas.charts p).chart
          ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm z)) := by
  obtain ⟨h, hp, _, _⟩ := retained996_readback x d n S hn β p a z hz
  rw [hp]
  exact retainedCopiedValue_right x d n S hphi _

theorem retainedCopiedValue_normal_smooth (β : ℝ) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p) :
    ContDiffOn ℝ ∞
      (retainedCopiedValue x d n S hphi ∘ (retained809NormalizedChart x d n S hn β p a).projection)
      (retained809NormalizedChart x d n S hn β p a).domain := by
  apply (P043RotationRetained.scalar_smooth x d n S hn β p a
    (fun z => (originalBaseWeight S hphi).val ((originalNativeAtlas S).projection (.inl p) z))
    ((originalBaseWeight S hphi).smooth (.inl p))).congr
  intro z hz
  exact retainedCopiedValue_normal x d n S hn hphi β p a z hz

theorem retainedCopiedValue_ordinary (β : ℝ)
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain) (z : E4)
    (hz : z∈(retained809OrdinaryNormalizedChart x d n S β q a).domain) :
    retainedCopiedValue x d n S hphi ((retained809OrdinaryNormalizedChart x d n S β q a).projection z)=
      S.weight (P026Ordinary.ordinaryPoint x d S q a z) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  obtain ⟨_,r,hr,hp⟩ := retained949_ordinary_parameter_readback x d n S q
    ((retained950NativeGauge (retained809OrdinaryWeight x d n S q a.val)).symm z) hz.1
  have hproj : (retained809OrdinaryNormalizedChart x d n S β q a).projection z=
      rightInclusion (actualTwoCapOverlap x d S.completion) r := hp
  have hval : (P026Ordinary.ordinaryPoint x d S q a z).val=r.val :=
    (P026Ordinary.ordinaryPoint_val x d S β q a z hz).trans hr
  rw [hproj,retainedCopiedValue_right,←hval,originalBaseWeight_readback]

theorem retainedCopiedValue_ordinary_smooth (β : ℝ)
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain) :
    ContDiffOn ℝ ∞
      (retainedCopiedValue x d n S hphi ∘
        (retained809OrdinaryNormalizedChart x d n S β q a).projection)
      (retained809OrdinaryNormalizedChart x d n S β q a).domain := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  have hs : ContDiffOn ℝ ∞ (fun z => S.weight (P026Ordinary.ordinaryPoint x d S q a z))
      (retained809OrdinaryNormalizedChart x d n S β q a).domain := by
    intro z hz
    exact (contMDiffAt_iff_contDiffAt.mp
      (hphi.1.1.contMDiffAt.comp z
        (P026Ordinary.ordinaryPoint_contMDiffAt x d S β q a z hz))).contDiffWithinAt
  apply hs.congr
  intro z hz
  exact retainedCopiedValue_ordinary x d n S hphi β q a z hz

theorem retainedCopiedValue_smooth (β : ℝ) (j : Normalized809Index x d n S)
    (hj : ∃ r,j=Sum.inr (Sum.inr r)) :
    ContDiffOn ℝ ∞
      (retainedCopiedValue x d n S hphi ∘ (normalized809Family x d n S hn β j).projection)
      (normalized809Family x d n S hn β j).domain := by
  obtain ⟨r,rfl⟩ := hj
  cases r with
  | inl p => exact retainedCopiedValue_normal_smooth x d n S hn hphi β p.1 p.2
  | inr q => exact retainedCopiedValue_ordinary_smooth x d n S hphi β q.1 q.2

#print axioms retainedCopiedValue_normal_smooth
#print axioms retainedCopiedValue_ordinary_smooth
#print axioms retainedCopiedValue_smooth

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactWeight
