import P053N12CompactWeightCaps
import P037OutgoingOriginalCapMetric
/-! Exact native smoothness of the descended cap scalar on the original
normalized incoming and outgoing charts. Smoothness is checked upstairs in
the unchanged native cap manifolds, including both singular axes. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactWeight
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001
open SourceActualIncomingGlobalMetric001
open P037IncomingAuxiliary P037IncomingGeometry P037Postings
open P030ExactHodge
open Geometry Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.OriginalFrame809 Geometry.GG02.Reentry983
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry1002
open P037OutgoingOriginalCap P037OutgoingCapDeck P037OutgoingAtlas GG39bNativeCapScalar

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

def capCopiedValue (delta mu : Bool → ℝ) : ActualTwoCapAttachment x d S.completion → ℝ :=
  Function.extend (leftInclusion (actualTwoCapOverlap x d S.completion))
    (coarseCapValue x d n hn S hS anchor B delta mu) 1

theorem capCopiedValue_left (delta mu : Bool → ℝ) (p : actualTwoCapPieces x d) :
    capCopiedValue x d n hn S hS anchor B delta mu
      (leftInclusion (actualTwoCapOverlap x d S.completion) p)=
      coarseCapValue x d n hn S hS anchor B delta mu p :=
  (leftInclusion_injective (actualTwoCapOverlap x d S.completion)).extend_apply _ _ p

theorem capCopiedValue_incoming (delta mu : Bool → ℝ) (β : ℝ)
    (p : incomingCapBall) (z : E4) :
    capCopiedValue x d n hn S hS anchor B delta mu
      ((normalized809Family x d n S hn β (.inr (.inl p))).projection z)=
      incomingNativeCapValue x d n hn S anchor B (delta false) (mu false)
        (incomingOriginalChart p z) := by
  change capCopiedValue x d n hn S hS anchor B delta mu
      (leftInclusion (actualTwoCapOverlap x d S.completion)
        (.inr (incomingNativeBallMap n (incomingOriginalChart p z)))) = _
  rw [capCopiedValue_left]
  exact incomingCoarseValue_readback x d n hn S anchor B _ _ _

theorem incomingNativeCapValue_smooth (delta mu : ℝ) :
    ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (incomingNativeCapValue x d n hn S anchor B delta mu) := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  have hp : ContMDiff (𝓡 4) (𝓡 4) ∞ (capPoint x d) := by
    exact contMDiffOn_univ.mp
      ((shortCapPosting_source x d B.gamma B.gamma_pos B.gamma_lt_width.le) ▸
        (shortCapPosting x d B.gamma B.gamma_pos B.gamma_lt_width.le).contMDiffOn_toFun)
  exact (P043N01CapWeights.Incoming.value_smooth x d n hn S anchor B delta mu).comp hp

theorem capCopiedValue_incoming_smooth (delta mu : Bool → ℝ) (β : ℝ)
    (p : incomingCapBall) :
    ContDiffOn ℝ ∞
      (capCopiedValue x d n hn S hS anchor B delta mu ∘
        (normalized809Family x d n S hn β (.inr (.inl p))).projection)
      (normalized809Family x d n S hn β (.inr (.inl p))).domain := by
  apply ((incomingNativeCapValue_smooth x d n hn S anchor B (delta false) (mu false)).comp_contMDiffOn
    (incomingOriginalChart p).contMDiffOn_toFun).contDiffOn.congr
  intro z _
  exact capCopiedValue_incoming x d n hn S hS anchor B delta mu β p z

local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : IsManifold (modelWithCornersEuclideanHalfSpace 4) ∞ (CapFilledCarrier x d n) :=
  capFilledIsManifold x d n (NeZero.pos n)

theorem raw_projection_value (q : actual962FullPiece x d n) (z : E4)
    (hz : z∈(actual966ChartAt x d n S hn q).domain) :
    (actual966ChartAt x d n S hn q).projection z=
      outgoingProjection x d n S (rawPoint x d n hn S q z hz) := by
  have hs := actual973_chart_source_subset x d n S hn q hz
  have h := outgoing_raw_center_projection x d n S hn q (rawPoint x d n hn S q z hz)
    ((actual962Chart x d n hn q).map_source hs)
  simpa only [rawPoint,(actual962Chart x d n hn q).left_inv hs] using h

theorem capCopiedValue_outgoing (delta mu : Bool → ℝ)
    (q : actual962FullPiece x d n) (z : E4)
    (hz : z∈(outgoing809NormalizedChart x d n S hn q).domain) :
    capCopiedValue x d n hn S hS anchor B delta mu
      ((outgoing809NormalizedChart x d n S hn q).projection z)=
      P043N01CapWeights.Outgoing.value x d n hn S hS anchor B (delta true) (mu true)
        (leftInclusion (outgoingActualNativeOverlap x d n hn)
          ((capChart x d n hn (capIndex x d n q)).symm (toRawCoordinates x d n hn S q z))) := by
  let z' := toRawCoordinates x d n hn S q z
  have hraw := raw_projection_value x d n hn S q z' hz.1
  change capCopiedValue x d n hn S hS anchor B delta mu
    ((actual966ChartAt x d n S hn q).projection z') = _
  rw [hraw]
  change capCopiedValue x d n hn S hS anchor B delta mu
      (leftInclusion (actualTwoCapOverlap x d S.completion)
        (.inl (outgoingCoarseProjection x d n (rawPoint x d n hn S q z' hz.1)))) = _
  rw [capCopiedValue_left]
  change outgoingCoarseValue x d n hn S hS anchor B (delta true) (mu true)
      (outgoingCoarseProjection x d n (rawPoint x d n hn S q z' hz.1)) = _
  rw [outgoingCoarseValue_readback]
  apply congrArg (P043N01CapWeights.Outgoing.value x d n hn S hS anchor B (delta true) (mu true))
  apply congrArg (leftInclusion (outgoingActualNativeOverlap x d n hn))
  apply Subtype.ext
  exact (raw_cap_inverse_value x d n hn S q z' hz.1).symm

theorem outgoingNativeCapValue_smooth (delta mu : ℝ) :
    ContMDiff (modelWithCornersEuclideanHalfSpace 4) 𝓘(ℝ) ∞
      (outgoingNativeCapValue x d n hn S hS anchor B delta mu) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  have hp : ContMDiff (modelWithCornersEuclideanHalfSpace 4) 𝓘(ℝ,E4) ∞
      (leftInclusion (outgoingActualNativeOverlap x d n hn)) := by
    exact contMDiffOn_univ.mp
      ((outgoingCapPosting_source x d n hn S anchor B hS) ▸
        (outgoingCapPosting x d n hn S anchor B hS).contMDiffOn_toFun)
  exact (P043N01CapWeights.Outgoing.value_smooth x d n hn S hS anchor B delta mu).comp hp

theorem capCopiedValue_outgoing_smooth (delta mu : Bool → ℝ)
    (q : actual962FullPiece x d n) :
    ContDiffOn ℝ ∞
      (capCopiedValue x d n hn S hS anchor B delta mu ∘
        (outgoing809NormalizedChart x d n S hn q).projection)
      (outgoing809NormalizedChart x d n S hn q).domain := by
  have hc := ((outgoingNativeCapValue_smooth x d n hn S hS anchor B (delta true) (mu true)).comp_contMDiffOn
    (capChart x d n hn (capIndex x d n q)).contMDiffOn_invFun).contDiffOn
  apply (hc.comp (toRawCoordinates x d n hn S q).contDiff.contDiffOn
    (fun z hz => normalized_mem_cap_target x d n hn S q z hz)).congr
  intro z hz
  exact capCopiedValue_outgoing x d n hn S hS anchor B delta mu q z hz

theorem cap_normalized_cover (p : actualTwoCapPieces x d) (β : ℝ) :
    ∃ (j : Normalized809Index x d n S) (z : E4),
      (∀ r,j≠Sum.inr (Sum.inr r)) ∧
      z∈(normalized809Family x d n S hn β j).domain ∧
      (normalized809Family x d n S hn β j).projection z=
        leftInclusion (actualTwoCapOverlap x d S.completion) p := by
  cases p with
  | inl p =>
      obtain ⟨q,hq⟩ := outgoingCoarseProjection_surjective x d n p
      refine ⟨.inl q,outgoingGauge x d n S hn q ((actual962Chart x d n hn q).symm q.val),
        (by intro r; simp),outgoing_normalized_center_mem x d n S hn q,?_⟩
      change (actual966ChartAt x d n S hn q).projection
        ((outgoingGauge x d n S hn q).symm
          (outgoingGauge x d n S hn q ((actual962Chart x d n hn q).symm q.val))) = _
      rw [(outgoingGauge x d n S hn q).symm_apply_apply,
        outgoing_raw_center_projection x d n S hn q q (actual962_center_target x d n hn q)]
      change leftInclusion (actualTwoCapOverlap x d S.completion) (.inl (outgoingCoarseProjection x d n q))=_
      rw [hq]
  | inr p =>
      obtain ⟨q,hq⟩ := incomingNativeBallMap_surjective n hn p
      refine ⟨.inr (.inl q),q.val,(by intro r; simp),?_,?_⟩
      · exact (Geometry.GG02.incoming863_chart_geometry q).2.2.1
      · have he : incomingOriginalChart q q.val=q := by
          apply Subtype.ext
          exact (Incoming809.incoming949_chart_exact q).2.2 q.val (by
            rw [(Incoming809.incoming949_chart_exact q).1]
            exact q.property)
        change leftInclusion (actualTwoCapOverlap x d S.completion)
          (.inr (incomingNativeBallMap n (incomingOriginalChart q q.val)))=_
        rw [he,hq]

theorem capCopiedValue_smooth (delta mu : Bool → ℝ) (β : ℝ)
    (j : Normalized809Index x d n S) (hj : ∀r,j≠Sum.inr (Sum.inr r)) :
    ContDiffOn ℝ ∞
      (capCopiedValue x d n hn S hS anchor B delta mu ∘
        (normalized809Family x d n S hn β j).projection)
      (normalized809Family x d n S hn β j).domain := by
  cases j with
  | inl q => exact capCopiedValue_outgoing_smooth x d n hn S hS anchor B delta mu q
  | inr j =>
      cases j with
      | inl p => exact capCopiedValue_incoming_smooth x d n hn S hS anchor B delta mu β p
      | inr r => exact False.elim (hj r rfl)

theorem cap_projection_range (β : ℝ) (j : Normalized809Index x d n S)
    (hj : ∀r,j≠Sum.inr (Sum.inr r)) (z : E4)
    (hz : z∈(normalized809Family x d n S hn β j).domain) :
    (normalized809Family x d n S hn β j).projection z∈
      range (leftInclusion (actualTwoCapOverlap x d S.completion)) := by
  cases j with
  | inl q =>
      have he := raw_projection_value x d n hn S q (toRawCoordinates x d n hn S q z) hz.1
      refine ⟨.inl (outgoingCoarseProjection x d n
        (rawPoint x d n hn S q (toRawCoordinates x d n hn S q z) hz.1)),he.symm⟩
  | inr j =>
      cases j with
      | inl p => exact ⟨.inr (incomingNativeBallMap n (incomingOriginalChart p z)),rfl⟩
      | inr r => exact False.elim (hj r rfl)

#print axioms capCopiedValue_incoming_smooth
#print axioms capCopiedValue_outgoing_smooth
#print axioms cap_normalized_cover

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactWeight
