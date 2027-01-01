import P053N12CompactWeightLocal
import GG39bOriginalSeamReadback
import P053N12RetainedNormalizedCover
/-! Cover consequences for the new compact weight, using only the original
two-cap quotient and its already verified original end and seam maps. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
open Set Function Filter Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactWeight
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open SourceActualIncomingAttachment001
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.OriginalBeta809
open GG39bOriginalNative

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

theorem retained_far_parameter (p : capAttachmentOriginalPiece x d S.completion)
    (hp : 2 < actualAttachedTime d.disk p.val) :
    ∃ q : actualTwoCapParameters x d, actualTwoCapOriginalPoint x d S.completion q=p := by
  obtain ⟨side,q,hq⟩ := Geometry.GG13StrictEndLocation.actualAttachedTime_gt_one_mem_end
    S.completion p.val (by linarith)
  have ht : actualAttachedTime d.disk p.val=q.2.val := by
    rw [←hq]
    exact actualAttachedTime_openEnd_all d.disk side q
  have hb : q.2.val < (1+capAttachmentWidth x d)+1 := by
    rw [←ht]
    exact p.property
  let t : capAttachmentTimeOpen x d := ⟨q.2.val-2,by rw [ht] at hp;constructor <;> linarith⟩
  have hshift : capAttachmentShift x d t=q.2 := by
    apply Subtype.ext
    change 2+(q.2.val-2)=q.2.val
    ring
  cases side with
  | false =>
      refine ⟨.inr (q.1,t),?_⟩
      apply Subtype.ext
      change openEndMap (d:=d.disk) false (q.1,capAttachmentShift x d t)=p.val
      rw [hshift]
      exact hq
  | true =>
      refine ⟨.inl (q.1,t),?_⟩
      apply Subtype.ext
      change openEndMap (d:=d.disk) true (q.1,capAttachmentShift x d t)=p.val
      rw [hshift]
      exact hq

theorem retained_far_in_cap (p : capAttachmentOriginalPiece x d S.completion)
    (hp : 2 < actualAttachedTime d.disk p.val) :
    copy x d n S p ∈ range (leftInclusion (actualTwoCapOverlap x d S.completion)) := by
  obtain ⟨q,rfl⟩ := retained_far_parameter x d n S p hp
  exact ⟨actualTwoCapPoint x d q,GG39bOriginalSeam.seam_exact x d n S q⟩

theorem cutoff_support_retained_cover (p : ActualTwoCapAttachment x d S.completion)
    (hp : p ∈ tsupport (compactCutoff x d n S hn anchor B).scalar) :
    ∃ (j : Normalized809Index x d n S) (z : E4),
      (∃ r,j=Sum.inr (Sum.inr r)) ∧
      z∈(normalized809Family x d n S hn B.D.charts.beta j).domain ∧
      (normalized809Family x d n S hn B.D.charts.beta j).projection z=p := by
  obtain ⟨q,hq,rfl⟩ := (compactCutoff x d n S hn anchor B).support hp
  have hg : 0 < B.gamma := B.gamma_pos
  have hb : copy x d n S q∈actual950RetainedBetaImage x d S.completion B.D.charts.beta := by
    apply (actual950_retained_beta_readback x d S.completion B.D.charts.beta q).mpr
    change actualAttachedTime d.disk q.val < (1+B.D.charts.beta)+1
    have hb : B.D.charts.beta = B.gamma := B.same_beta
    rw [hb]
    change actualAttachedTime d.disk q.val < 2+5*B.gamma/6 at hq
    linarith
  obtain ⟨j,hj,z,hz,hp⟩ :=
    P037OriginalSourceCover.retained_normalized_cover x d n S hn B.D.charts.beta q hb
  exact ⟨j,z,hj,hz,hp⟩

theorem complementCutoff_support_in_cap (p : ActualTwoCapAttachment x d S.completion)
    (hp : p ∈ tsupport (fun q => 1-(compactCutoff x d n S hn anchor B).scalar q)) :
    p ∈ range (leftInclusion (actualTwoCapOverlap x d S.completion)) := by
  obtain ⟨q,rfl⟩ := collarQuotient_surjective (actualTwoCapOverlap x d S.completion) p
  cases q with
  | inl q => exact ⟨q,rfl⟩
  | inr q =>
      by_cases hq : actualAttachedTime d.disk q.val ≤ (compactLevels x d n S hn anchor B).low
      · have he : ∀ᶠ y in 𝓝 (copy x d n S q),
            (compactCutoff x d n S hn anchor B).scalar y=1 :=
          (compactCutoff x d n S hn anchor B).one_nhds.filter_mono
            (nhds_le_nhdsSet (show copy x d n S q∈closedCore x d n S
              (compactLevels x d n S hn anchor B) from ⟨q,hq,rfl⟩))
        have hz : ∀ᶠ y in 𝓝 (copy x d n S q),
            (fun y => 1-(compactCutoff x d n S hn anchor B).scalar y) y=0 := by
          filter_upwards [he] with y hy
          simp only [hy,sub_self]
        exact False.elim ((notMem_tsupport_iff_eventuallyEq.mpr hz) hp)
      · apply retained_far_in_cap x d n S q
        have hg : 0<B.gamma := B.gamma_pos
        change ¬ actualAttachedTime d.disk q.val ≤ 2+2*B.gamma/3 at hq
        linarith

#print axioms retained_far_parameter
#print axioms cutoff_support_retained_cover
#print axioms complementCutoff_support_in_cap

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactWeight
