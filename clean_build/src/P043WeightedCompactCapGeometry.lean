import P043N01SameQActiveWeights
import P043RotationPhysicalCutoffCover
import P043RotationOutgoingInteriorAtlas
import P043RotationOutgoingCapParameter
import P043RotationIncomingCapSourceBase

/-! The exact N01 compact weight agrees with the actual cap weight on
every active g entry. The overlap is read through the unchanged seam,
including its branch axes; no new weight matching premise is used. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043WeightedCompactCapGeometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
  (incoming949Chart)
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open Geometry.GG02 Geometry.GG02.Incoming809 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open P037SameWitness P037IncomingAuxiliary P037IncomingGeometry P037OutgoingOriginalCap
open P043CompactWeight P043RotationPhysicalCutoff GG39bOriginalNative
open KnotHolonomy.P043OriginalWeight
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (w : Paired x d n S hn anchor) (hS : S.GeometryConditions)
  {reducible : Bool→Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool→ℝ)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "rate" => effectiveRate (reducible:=reducible) (delta:=S.delta)
local notation "weightC" => pairedCompactWeight x d n S hn hS anchor w hphi mu
local notation "weightA" => originalBaseWeight S hphi
local notation "g" => gC x d n S hn anchor w.B
local notation "incl" => leftInclusion (actualTwoCapOverlap x d S.completion)

theorem cap_active_weight (p : actualTwoCapPieces x d) (hg : g (incl p)≠0) :
    (weightC).val (incl p)=coarseCapValue x d n hn S hS anchor w.B rate mu p := by
  by_cases hp : incl p∈openCore x d n S (compactLevels x d n S hn anchor w.B)
  · obtain ⟨q,hq,he⟩ := hp
    have hlow : 2+w.B.gamma/3<actualAttachedTime d.disk q.val := by
      by_contra hl
      have hz := (compact_lower_germ x d n S hn anchor w.B (copy x d n S q)
        ⟨q,by change actualAttachedTime d.disk q.val≤2+w.B.gamma/3; exact le_of_not_gt hl,rfl⟩).2.eq_of_nhds
      exact hg ((congrArg (gC x d n S hn anchor w.B) he).symm.trans hz)
    have hgamma : 0 < w.B.gamma := w.B.gamma_pos
    have hupper : actualAttachedTime d.disk q.val < 2+5*w.B.gamma/6 := hq
    have hfar : 2 < actualAttachedTime d.disk q.val := by
      linarith only [hlow, hgamma]
    have hParameter := retained_far_parameter x d n S q hfar
    let a : actualTwoCapParameters x d := Classical.choose hParameter
    have ha : actualTwoCapOriginalPoint x d S.completion a=q :=
      Classical.choose_spec hParameter
    have hcopy : copy x d n S (actualTwoCapOriginalPoint x d S.completion a)=incl p :=
      (congrArg (copy x d n S) ha).trans he
    have hcap : actualTwoCapPoint x d a=p :=
      (leftInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).injective
        ((GG39bOriginalSeam.seam_exact x d n S a).trans hcopy)
    have htime : actualAttachedTime d.disk q.val=2+parameterOffset x d a :=
      (congrArg (fun t : capAttachmentOriginalPiece x d S.completion =>
        actualAttachedTime d.disk t.val) ha).symm.trans (parameter_height x d n S a)
    have hu : parameterOffset x d a<5*w.B.gamma/6 := by
      linarith only [hupper, htime]
    have hl : w.B.gamma/4≤parameterOffset x d a := by
      linarith only [hlow, htime, hgamma]
    calc
      (weightC).val (incl p)=(weightA).val q.val :=
        (congrArg (weightC).val he).symm.trans
          (P043N01SameQActiveWeights.compact_original_active x d n S hn hS anchor w hphi mu q hupper)
      _=(weightA).val (actualTwoCapOriginalPoint x d S.completion a).val :=
        (congrArg (fun t : capAttachmentOriginalPiece x d S.completion =>
          (weightA).val t.val) ha).symm
      _=coarseCapValue x d n hn S hS anchor w.B rate mu (actualTwoCapPoint x d a) :=
        (coarseCapValue_original_collar x d n hn S hS anchor w.B hphi mu a hl hu.le).symm
      _=coarseCapValue x d n hn S hS anchor w.B rate mu p := congrArg _ hcap
  · exact P043N01SameQActiveWeights.compact_cap_exterior x d n S hn hS anchor w hphi mu p hp

variable (hAb : EndpointIndexContracts.AbelianBoundary S)
  (D26 : GG26Data x d S hS hAb anchor)
local notation "Qi" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26 (rate false) (mu false)
local notation "Qo" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 (rate true) (mu true)

theorem incoming_point_weight (p : incomingCapBall)
    (hg : g (incl (.inr (incomingNativeBallMap n p)))≠0) :
    (weightC).val (incl (.inr (incomingNativeBallMap n p)))=
      (Qi).weight.val (physicalProjection x d n (capPoint x d p)) :=
  (cap_active_weight x d n S hn anchor w hS hphi mu (.inr (incomingNativeBallMap n p)) hg).trans
    ((incomingCoarseValue_readback x d n hn S anchor w.B (rate false) (mu false) p).trans
      (P043IncomingPhysicalChannel.original_weight x d n hn S hS hAb anchor w.B D26
        (rate false) (mu false) (capPoint x d p)).symm)

theorem outgoing_point_weight (p : actual962FullPiece x d n)
    (hg : g (incl (.inl (outgoingCoarseProjection x d n p)))≠0) :
    (weightC).val (incl (.inl (outgoingCoarseProjection x d n p)))=
      (Qo).weight.val (outgoingNativeToPhysical x d n hn
        (leftInclusion (outgoingActualNativeOverlap x d n hn) (capIndex x d n p))) :=
  (cap_active_weight x d n S hn anchor w hS hphi mu (.inl (outgoingCoarseProjection x d n p)) hg).trans
    ((outgoingCoarseValue_readback x d n hn S hS anchor w.B (rate true) (mu true) p).trans
      (P043OutgoingPhysical.original_weight x d n hn S hS hAb anchor w.B D26
        (rate true) (mu true) (leftInclusion (outgoingActualNativeOverlap x d n hn) (capIndex x d n p))).symm)

theorem incoming_chart_weight (a : incomingCapBall) (z : E4)
    (hz : z∈(incoming949Chart x d n S hn a).domain)
    (hg : g ((incoming949Chart x d n S hn a).projection z)≠0) :
    (weightC).val ((incoming949Chart x d n S hn a).projection z)=
      (Qi).weight.val ((Qi).atlas.projection () z) := by
  let p := _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge.incomingOriginalChart a z
  have hp : p.val=z := (Incoming809.incoming949_chart_exact a).2.2 z hz
  have hw := incoming_point_weight x d n S hn anchor w hS hphi mu hAb D26 p hg
  have he := P043IncomingPhysicalAtlas.projection_original x d n (capPoint x d p)
  rw [radialHomeomorph_cap,hp] at he
  change (weightC).val (incl (.inr (incomingNativeBallMap n p)))=_
  exact hw.trans (congrArg (Qi).weight.val he.symm)

theorem outgoing_chart_weight (a : actual962FullPiece x d n) (z : E4)
    (hz : z∈(_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalWeight809.outgoing809NormalizedChart x d n S hn a).domain)
    (hg : g ((_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalWeight809.outgoing809NormalizedChart x d n S hn a).projection z)≠0) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B;
    (weightC).val ((_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalWeight809.outgoing809NormalizedChart x d n S hn a).projection z)=
      (Qo).weight.val (outgoingNativeToPhysical x d n hn
        (P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS a z)) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
  let p : actual962FullPiece x d n := _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.P037NativeCapArrows.outgoingParameter x d n hn S a z
  have he : (_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalWeight809.outgoing809NormalizedChart x d n S hn a).projection z=
      incl (.inl (outgoingCoarseProjection x d n p)) :=
    P043RotationOutgoingInterior.parameter_projection x d n hn S a z hz
  have hG : g (incl (.inl (outgoingCoarseProjection x d n p)))≠0 := by
    intro hzero
    exact hg ((congrArg (gC x d n S hn anchor w.B) he).trans hzero)
  have hW := outgoing_point_weight x d n S hn anchor w hS hphi mu hAb D26 p hG
  have hLeft := congrArg (weightC).val he
  have hParameter := P043RotationOutgoingCapParameter.parameter_value x d n hn S anchor w.B hS a z
  have hParamWeight := congrArg (fun v =>
    (Qo).weight.val (outgoingNativeToPhysical x d n hn v)) hParameter
  exact hLeft.trans (hW.trans hParamWeight.symm)

#print axioms cap_active_weight
#print axioms incoming_chart_weight
#print axioms outgoing_chart_weight
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043WeightedCompactCapGeometry
