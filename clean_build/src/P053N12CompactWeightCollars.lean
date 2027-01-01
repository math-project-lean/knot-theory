import P053N12OriginalCapParameter

import P053N12CompactWeightCaps
import P053N12OriginalEndReadback
import P053N12CompactWeightCover
/-! Literal larger-collar equality of the descended cap weights and the
original full-axis weight. The actual cap clocks are reflected: u=-s and
the unchanged original raw time is 2+s. -/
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
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001 SourceActualIncomingAttachment001
open P037IncomingAuxiliary P037IncomingGeometry P037IncomingShort P037Postings
open Geometry Geometry.GG41Original Geometry.GG02.Outgoing809
open Geometry.GG41 Geometry.GG41OutgoingPhysicalMeasure
open Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary P037OutgoingAtlas
open KnotHolonomy.P043OriginalWeight

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

theorem incomingCoarseValue_collar (δ μ : ℝ) (p : UnitS3×capAttachmentTimeOpen x d)
    (hl : B.gamma/4≤p.2.val) (hu : p.2.val≤5*B.gamma/6) :
    incomingCoarseValue x d n hn S anchor B δ μ (incomingAttachmentCapPoint x d p)=
      Real.exp (-δ*(2+p.2.val)) := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  obtain ⟨y,hy⟩ := incomingNativeSphereMap_surjective n hn p.1
  have hg : 0<B.gamma := B.gamma_pos
  have hm : incomingNativeBallMap n (incomingAttachmentCapPoint x d (y,p.2))=
      incomingAttachmentCapPoint x d p := by
    have he : incomingNativeBallMap n (incomingAttachmentCapPoint x d (y,p.2)) =
        incomingAttachmentCapPoint x d (incomingNativeSphereMap n y,p.2) := by
      apply Subtype.ext
      exact incomingProductCap_projection x d n (y,p.2)
    rw [hy] at he
    exact he
  rw [←hm,incomingCoarseValue_readback]
  change P043N01CapWeights.Incoming.value x d n hn S anchor B δ μ
    (capPoint x d (incomingAttachmentCapPoint x d (y,p.2)))=_
  rw [actual_native_seam x d n]
  let q : ShortTail B.gamma := (y,⟨-p.2.val,by change -B.gamma < -p.2.val; linarith⟩)
  have he : shortTailPosting x d B.gamma B.gamma_pos B.gamma_lt_width.le q=
      tailPoint x d (productLeg x d (y,p.2)) := by
    rw [shortTailPosting_value]
    apply congrArg (tailPoint x d)
    exact Prod.ext rfl (Subtype.ext rfl)
  rw [←he,P043N01CapWeights.Incoming.value_larger_collar x d n hn S anchor B δ μ q]
  · congr 1
    change -δ*(2-(-p.2.val))=-δ*(2+p.2.val)
    ring
  · change -5*B.gamma/6≤-p.2.val
    linarith
  · change -p.2.val≤-B.gamma/4
    linarith

local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : IsManifold (modelWithCornersEuclideanHalfSpace 4) ∞ (CapFilledCarrier x d n) :=
  capFilledIsManifold x d n (NeZero.pos n)

theorem outgoingCoarseValue_collar (δ μ : ℝ) (p : UnitS3×capAttachmentTimeOpen x d)
    (hl : B.gamma/4≤p.2.val) (hu : p.2.val≤5*B.gamma/6) :
    outgoingCoarseValue x d n hn S hS anchor B δ μ (capAttachmentCapPoint x d p)=
      Real.exp (-δ*(2+p.2.val)) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  obtain ⟨y,hy⟩ := GG39bBoundaryDescent.outgoingProjection_surjective x d n p.1
  have hg : 0<B.gamma := B.gamma_pos
  let z : OutgoingBoundary x d n × gg40NegativeTime B.gamma :=
    (y,⟨-p.2.val,by constructor <;> linarith [p.2.property.1]⟩)
  let a := negativeCap x d n hn S anchor B hS z
  have hm : outgoingCoarseProjection x d n a=capAttachmentCapPoint x d p := by
    apply Subtype.ext
    change (capBranchedProjection x d n a.val).val=_
    rw [negativeCap_value]
    change (capBranchedProjection x d n
      (outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le
        (actualGG40SignedToRaw x d n hn S anchor B z))).val=_
    rw [outgoingAcceptedProductCap_projection]
    apply congrArg (fun q => (capAttachmentCapPoint x d q).val)
    apply Prod.ext
    · exact hy
    · apply Subtype.ext
      change -(-p.2.val)=p.2.val
      exact neg_neg _
  rw [←hm,outgoingCoarseValue_readback]
  change P043N01CapWeights.Outgoing.value x d n hn S hS anchor B δ μ
    (leftInclusion (outgoingActualNativeOverlap x d n hn) a)=_
  have hcore : actualOutgoingNativeClosedCoreMap x d n hn a.val=
      leftInclusion (outgoingActualNativeOverlap x d n hn) a := by
    classical
    unfold actualOutgoingNativeClosedCoreMap
    rw [dif_pos a.property]
  rw [←hcore]
  change P043N01CapWeights.Outgoing.value x d n hn S hS anchor B δ μ
    (actualOutgoingNativeClosedCoreMap x d n hn
      (negativeCap x d n hn S anchor B hS z).val)=_
  rw [negativeCap_value,actualGG40SignedNegativeCap_eq_gluedPoint]
  let q : OutgoingBoundary x d n × gg40SignedTailTime B.gamma :=
    (y,⟨-p.2.val,z.2.property.1⟩)
  change P043N01CapWeights.Outgoing.value x d n hn S hS anchor B δ μ
    (outgoingTailPosting x d n hn S anchor B hS q)=_
  rw [P043N01CapWeights.Outgoing.value_larger_collar x d n hn S hS anchor B δ μ q]
  · congr 1
    change -δ*(2-(-p.2.val))=-δ*(2+p.2.val)
    ring
  · change -5*B.gamma/6≤-p.2.val
    linarith
  · change -p.2.val≤-B.gamma/4
    linarith

variable {reducible : Bool→Prop} {delta : Bool→ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight) (mu : Bool→ℝ)

theorem coarseCapValue_original_collar (p : actualTwoCapParameters x d)
    (hl : B.gamma/4≤parameterOffset x d p) (hu : parameterOffset x d p≤5*B.gamma/6) :
    coarseCapValue x d n hn S hS anchor B (effectiveRate (reducible:=reducible) (delta:=delta)) mu (actualTwoCapPoint x d p)=
      (originalBaseWeight S hphi).val (actualTwoCapOriginalPoint x d S.completion p).val := by
  cases p with
  | inl p =>
      change outgoingCoarseValue x d n hn S hS anchor B _ _ (capAttachmentCapPoint x d p)=_
      rw [outgoingCoarseValue_collar x d n hn S hS anchor B _ _ p hl hu]
      exact (originalBaseWeight_openEnd S hphi true (p.1,capAttachmentShift x d p.2)
        (by change 1<2+p.2.val; linarith [p.2.property.1])).symm
  | inr p =>
      change incomingCoarseValue x d n hn S anchor B _ _ (incomingAttachmentCapPoint x d p)=_
      rw [incomingCoarseValue_collar x d n hn S anchor B _ _ p hl hu]
      exact (originalBaseWeight_openEnd S hphi false (p.1,capAttachmentShift x d p.2)
        (by change 1<2+p.2.val; linarith [p.2.property.1])).symm

#print axioms incomingCoarseValue_collar
#print axioms outgoingCoarseValue_collar
#print axioms coarseCapValue_original_collar

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactWeight
