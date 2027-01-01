import P043RotationPhysicalCutoffGerms
import P053N12CompactWeightCover
import P037OriginalAllRetainedSource
import P037OriginalSourceDomain

/-! Geometric supports of the actual f and g entries. The f entry lies
in the full original retained SOURCE cover. The g entry lies in the actual
cap piece, including the tips, using the preserved original seam. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationPhysicalCutoff
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.OriginalBeta809
open GG39bOriginalNative P037OriginalSourceSections
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

theorem f_support : tsupport (fC x d n S hn anchor B)⊆
    openCore x d n S (sameBandLevels x d n S hn anchor B) := by
  intro p hp
  by_contra h
  exact (notMem_tsupport_iff_eventuallyEq.mpr
    (compact_upper_germ x d n S hn anchor B p h).1) hp

theorem f_support_retained_cover (p : ActualTwoCapAttachment x d S.completion)
    (hp : p∈tsupport (fC x d n S hn anchor B)) :
    ∃ (j : Normalized809Index x d n S) (z : E4),
      (∃ r,j=Sum.inr (Sum.inr r)) ∧
      z∈(normalized809Family x d n S hn B.D.charts.beta j).domain ∧
      (normalized809Family x d n S hn B.D.charts.beta j).projection z=p := by
  obtain ⟨q,hq,rfl⟩ := f_support x d n S hn anchor B hp
  have hb : copy x d n S q∈actual950RetainedBetaImage x d S.completion B.D.charts.beta := by
    apply (actual950_retained_beta_readback x d S.completion B.D.charts.beta q).mpr
    change actualAttachedTime d.disk q.val < (1+B.D.charts.beta)+1
    have hbeta : B.D.charts.beta=B.gamma := B.same_beta
    rw [hbeta]
    change actualAttachedTime d.disk q.val < 2+2*B.gamma/3 at hq
    have hgamma : 0<B.gamma := B.gamma_pos
    linarith
  obtain ⟨j,hj,z,hz,hp⟩ :=
    P037OriginalSourceCover.retained_normalized_cover x d n S hn B.D.charts.beta q hb
  exact ⟨j,z,hj,hz,hp⟩

theorem f_support_sourceDomain (i : Normalized809Index x d n S) (z : E4)
    (hz : z∈(normalized809Family x d n S hn B.D.charts.beta i).domain)
    (hp : (normalized809Family x d n S hn B.D.charts.beta i).projection z∈
      tsupport (fC x d n S hn anchor B)) :
    z∈sourceDomain (hn:=hn) (β:=B.D.charts.beta) (allRetainedIndex x d n S) i := by
  obtain ⟨j,y,hj,hy,hp⟩ := f_support_retained_cover x d n S hn anchor B _ hp
  exact sourceDomain_of_source_point B.D.charts B.g B.sameD5
    (allRetainedIndex x d n S) i z ⟨j,hj⟩ y hz hy hp.symm

theorem g_support_in_cap (p : ActualTwoCapAttachment x d S.completion)
    (hp : p∈tsupport (gC x d n S hn anchor B)) :
    p∈range (leftInclusion (actualTwoCapOverlap x d S.completion)) := by
  obtain ⟨q,rfl⟩ := collarQuotient_surjective (actualTwoCapOverlap x d S.completion) p
  cases q with
  | inl q=>exact ⟨q,rfl⟩
  | inr q=>
    by_cases hq : actualAttachedTime d.disk q.val≤(sameBandLevels x d n S hn anchor B).low
    · exact False.elim ((notMem_tsupport_iff_eventuallyEq.mpr
        (compact_lower_germ x d n S hn anchor B (copy x d n S q) ⟨q,hq,rfl⟩).2) hp)
    · apply P043CompactWeight.retained_far_in_cap x d n S q
      change ¬ actualAttachedTime d.disk q.val≤2+B.gamma/3 at hq
      have hgamma : 0<B.gamma := B.gamma_pos
      linarith

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationPhysicalCutoff
