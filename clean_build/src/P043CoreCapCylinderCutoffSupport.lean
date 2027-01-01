import P043CoreCapCylinderSeamSupport
import P043RotationIncomingCapCutoff
import P043RotationOutgoingCapCutoff
import P043RotationIncomingCylinderPosting
import P043RotationOutgoingCylinderPosting
import P043RotationPhysicalCylinderCutoff

/-! Closed supports and literal matching of the original cap/cylinder f
entries. Native ramification points are included using the actual finite
fibre orbits; no inverse smoothness of a coarse projection is assumed. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderSupport
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualIncomingBallNative001
open GG39bOriginalNative GG39bNativeCapScalar GG39bOriginalSeam
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product Geometry.GG02.Outgoing809
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open Geometry.GG41OutgoingPhysicalMeasure
open P043RotationPhysicalCutoff P043CompactWeight
open P037OriginalFlat P037ActualNative P037ActualProductDeck
open P037IncomingAuxiliary P037IncomingGeometry P037IncomingShort
open P037Postings P037OutgoingAtlas P037OutgoingCapDeck

universe u v w

theorem partial_target_mapsTo {X : Type v} {Y : Type w}
    (F : PartialEquiv X Y) (a : X → X) (b : Y → Y)
    (hs : MapsTo a F.source F.source)
    (he : ∀ p∈F.source,F (a p)=b (F p)) : MapsTo b F.target F.target := by
  intro p hp
  have hq := F.map_target hp
  have hh := he (F.symm p) hq
  rw [F.right_inv hp] at hh
  exact hh ▸ F.map_source (hs hq)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n]
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

namespace Incoming
local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "F" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor B
local notation "L" => shortCapPosting x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "R" => shortTailPosting x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "base" => shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n
local notation "cbase" => incomingCylinderFiniteDiffeomorph n
local notation "fN" => P043RotationIncomingCapCutoff.f x d n S hn anchor B
local notation "fZ" => fIncoming x d n S hn anchor B

theorem target_deck (k : ZMod n) : letI := CS; MapsTo (base k) (F).target (F).target := by
  letI := CS
  exact partial_target_mapsTo (F).toPartialEquiv (cbase k) (base k)
    (P043RotationIncomingCylinderPosting.source_deck x d n S hn anchor B k)
    (fun p hp => P043RotationIncomingCylinderPosting.equivariant x d n S hn anchor B k p
      (by simpa only [P043RotationIncomingCylinderPosting.toCap_source,mem_setOf_eq] using hp))

theorem projected_collar_mem (a : incomingCapBall)
    (p : UnitS3×capAttachmentTimeOpen x d)
    (he : incomingAttachmentCapPoint x d p=incomingNativeBallMap n a)
    (ht : p.2.val<B.gamma) : letI := CS; capPoint x d a∈(F).target := by
  letI := CS
  obtain ⟨y,hy⟩ := incomingNativeSphereMap_surjective n hn p.1
  let a0 := incomingAttachmentCapPoint x d (y,p.2)
  have hc : incomingNativeBallMap n a0=incomingNativeBallMap n a := by
    calc
      incomingNativeBallMap n a0 =
          incomingAttachmentCapPoint x d (incomingNativeSphereMap n y,p.2) := by
        apply Subtype.ext
        exact incomingProductCap_projection x d n (y,p.2)
      _ = incomingAttachmentCapPoint x d p := by rw [hy]
      _ = incomingNativeBallMap n a := he
  obtain ⟨k,hk⟩ := P026GG28CapAssociated.incomingAction_fibre n hn a0 a hc.symm
  let q : ShortTail B.gamma := (y,⟨-p.2.val,by change -B.gamma< -p.2.val;linarith only [ht]⟩)
  have hq : capPoint x d a0=shortTailPoint x d B.gamma B.gamma_lt_width.le q :=
    actual_native_seam x d n (y,p.2)
  have hs : (q.1,2-q.2.val)∈(F).source := by
    rw [P043RotationIncomingCylinderPosting.toCap_source]
    change 2-(-p.2.val)<2+B.gamma
    linarith only [ht]
  have hm := (F).map_source hs
  rw [P043RotationIncomingCylinderPosting.toCap_posted,←hq] at hm
  have hd := target_deck x d n S hn anchor B k hm
  rw [incomingFinite_cap x d n hn S anchor B k a0,hk] at hd
  exact hd

theorem cap_f_support : letI := CS; tsupport fN⊆(F).target := by
  letI := CS
  intro p hp
  have hc : p∈(L).target∪(R).target :=
    (P043RotationIncomingCapCutoff.postings_cover x d n S hn anchor B).symm ▸ mem_univ p
  rcases hc with hc|hc
  · rw [←(L).image_source_eq_target] at hc
    obtain ⟨a,ha,rfl⟩ := hc
    have hpull := tsupport_open_posting (capPoint x d) (capPoint_isOpenEmbedding x d).isOpenMap
      fN a hp
    have he : fN ∘ capPoint x d=fC x d n S hn anchor B ∘ incomingProjection x d n S :=
      funext (P043RotationIncomingCapCutoff.f_cap x d n S hn anchor B)
    rw [he] at hpull
    have hphy := tsupport_comp_subset_preimage (fC x d n S hn anchor B)
      (incoming_projection_continuous x d n S) hpull
    obtain ⟨z,hz,ht⟩ := incoming_projection_parameter x d n S hn anchor B a hphy
    exact projected_collar_mem x d n S hn anchor B a z hz (by have hgamma : 0<B.gamma := B.gamma_pos; linarith)
  · rw [P043RotationIncomingCylinderPosting.toCap_target]
    exact hc

theorem cylinder_f_support : letI := CS; tsupport fZ⊆(F).source := by
  letI := CS
  have hb : tsupport fZ⊆{p : IncomingCylinder | p.2≤2+2*B.gamma/3} := by
    apply closure_minimal
    · intro p hp
      change p.2≤2+2*B.gamma/3
      by_contra h
      have ht : 2+2*B.gamma/3≤p.2 := (lt_of_not_ge h).le
      have hz : fZ p=0 := (incoming_upper x d n S hn anchor B p ht).1
      exact hp hz
    · exact isClosed_le continuous_snd continuous_const
  intro p hp
  rw [P043RotationIncomingCylinderPosting.toCap_source]
  have ht := hb hp
  change p.2<2+B.gamma
  change p.2≤2+2*B.gamma/3 at ht
  have hgamma : 0<B.gamma := B.gamma_pos
  linarith

theorem f_match (p : IncomingCylinder) (hp : p.2<2+B.gamma) : letI := CS;
    fZ p=fN (F p) := by
  letI := CS
  rw [P043RotationIncomingCylinderPosting.toCap_value x d n S hn anchor B p hp,
    P043RotationIncomingCapCutoff.f_tail]
  congr 1
  apply Prod.ext
  · rfl
  · change p.2=2-(2-p.2)
    ring
end Incoming

namespace Outgoing
variable (hS : S.GeometryConditions)
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "F" => P043RotationOutgoingCylinderPosting.toCap x d n hn S anchor B hS
local notation "L" => outgoingCapPosting x d n hn S anchor B hS
local notation "R" => outgoingTailPosting x d n hn S anchor B hS
local notation "U" => nativeAuxCapInterior x d n
local notation "Tail" => OutgoingBoundary x d n×gg40SignedTailTime B.gamma
local notation "Neg" => OutgoingBoundary x d n×gg40NegativeTime B.gamma
local notation "base" => outgoingCapFiniteDiffeomorph x d S hS anchor hn B
local notation "cbase" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "fN" => P043RotationOutgoingCapCutoff.f x d n S hn anchor B hS
local notation "fZ" => fOutgoing x d n S hn anchor B

theorem target_deck (k : ZMod n) : letI := CS; MapsTo (base k) (F).target (F).target := by
  letI := CS
  exact partial_target_mapsTo (F).toPartialEquiv (cbase k) (base k)
    (P043RotationOutgoingCylinderPosting.source_deck x d n hn S anchor B hS k)
    (fun p hp => P043RotationOutgoingCylinderPosting.equivariant x d n hn S anchor B hS k p
      (by simpa only [P043RotationOutgoingCylinderPosting.toCap_source,mem_setOf_eq] using hp))

theorem negative_posted (z : Neg) : letI := CS;
    leftInclusion (outgoingActualNativeOverlap x d n hn) (negativeCap x d n hn S anchor B hS z)=
      actualGG40SignedTailPosting x d n hn S anchor B (z.1,⟨z.2.val,z.2.property.1⟩) := by
  letI := CS
  have hcore : actualOutgoingNativeClosedCoreMap x d n hn
      (negativeCap x d n hn S anchor B hS z).val=
      leftInclusion (outgoingActualNativeOverlap x d n hn) (negativeCap x d n hn S anchor B hS z) := by
    classical
    unfold actualOutgoingNativeClosedCoreMap
    rw [dif_pos (negativeCap x d n hn S anchor B hS z).property]
  rw [←hcore,negativeCap_value]
  exact actualGG40SignedNegativeCap_eq_gluedPoint x d n hn S anchor B z

theorem projected_collar_mem (a : U) (p : UnitS3×capAttachmentTimeOpen x d)
    (he : capAttachmentCapPoint x d p=outgoingCoarseProjection x d n a)
    (ht : p.2.val<B.gamma) : letI := CS;
      leftInclusion (outgoingActualNativeOverlap x d n hn) a∈(F).target := by
  letI := CS
  obtain ⟨y,hy⟩ := GG39bBoundaryDescent.outgoingProjection_surjective x d n p.1
  let z : Neg := (y,⟨-p.2.val,by constructor <;> linarith [p.2.property.1]⟩)
  let a0 := negativeCap x d n hn S anchor B hS z
  have hc : outgoingCoarseProjection x d n a0=outgoingCoarseProjection x d n a := by
    calc
      outgoingCoarseProjection x d n a0=capAttachmentCapPoint x d p := by
        apply Subtype.ext
        change (capBranchedProjection x d n a0.val).val=_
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
      _=outgoingCoarseProjection x d n a := he
  have hc' : capBranchedProjection x d n a.val=capBranchedProjection x d n a0.val := by
    apply Subtype.ext
    exact (congrArg (fun b : capAttachmentBall x d=>b.val) hc).symm
  obtain ⟨k,hk⟩ := (Geometry.GG02.originalFullCapProjection_fiber_iff_orbit x d n hn a.val a0.val).mp hc'
  have hkval : (k.val : ZMod n).val=k.val := ZMod.val_natCast_of_lt k.isLt
  have ha : capIterate x d n (k.val : ZMod n).val a0=a := by
    apply Subtype.ext
    rw [hkval]
    exact (outgoingCapIterate_val x d n k.val a0).trans hk.symm
  let q : Tail := (y,⟨-p.2.val,z.2.property.1⟩)
  have hs : (q.1,2-q.2.val)∈(F).source := by
    rw [P043RotationOutgoingCylinderPosting.toCap_source]
    change 2-(-p.2.val)<2+B.gamma
    linarith only [ht]
  have hm := (F).map_source hs
  rw [P043RotationOutgoingCylinderPosting.toCap_posted] at hm
  have hm' : leftInclusion (outgoingActualNativeOverlap x d n hn) a0∈(F).target := by
    rw [negative_posted x d n S hn anchor B hS z]
    exact hm
  have hd := target_deck x d n S hn anchor B hS (k.val : ZMod n) hm'
  rw [finite_cap_posting x d n hn S anchor B hS,ha] at hd
  exact hd

theorem cap_f_support : letI := CS; tsupport fN⊆(F).target := by
  letI := CS
  intro p hp
  have hc : p∈(L).target∪(R).target :=
    (P043RotationOutgoingCapCutoff.postings_cover x d n S hn anchor B hS).symm ▸ mem_univ p
  rcases hc with hc|hc
  · rw [←(L).image_source_eq_target] at hc
    obtain ⟨a,ha,rfl⟩ := hc
    have hpull := tsupport_open_posting (leftInclusion (outgoingActualNativeOverlap x d n hn))
      (leftInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).isOpenMap fN a hp
    have he : fN ∘ leftInclusion (outgoingActualNativeOverlap x d n hn)=
        fC x d n S hn anchor B ∘ outgoingProjection x d n S :=
      funext (P043RotationOutgoingCapCutoff.f_cap x d n S hn anchor B hS)
    rw [he] at hpull
    have hphy := tsupport_comp_subset_preimage (fC x d n S hn anchor B)
      (outgoing_projection_continuous x d n S) hpull
    obtain ⟨z,hz,ht⟩ := outgoing_projection_parameter x d n S hn anchor B a hphy
    exact projected_collar_mem x d n S hn anchor B hS a z hz (by have hgamma : 0<B.gamma := B.gamma_pos; linarith)
  · rw [P043RotationOutgoingCylinderPosting.toCap_target]
    exact hc

theorem cylinder_f_support : letI := CS; tsupport fZ⊆(F).source := by
  letI := CS
  have hb : tsupport fZ⊆{p : OutgoingCylinder x d n | p.2≤2+2*B.gamma/3} := by
    apply closure_minimal
    · intro p hp
      change p.2≤2+2*B.gamma/3
      by_contra h
      have ht : 2+2*B.gamma/3≤p.2 := (lt_of_not_ge h).le
      have hz : fZ p=0 := (outgoing_upper x d n S hn anchor B p ht).1
      exact hp hz
    · exact isClosed_le continuous_snd continuous_const
  intro p hp
  rw [P043RotationOutgoingCylinderPosting.toCap_source]
  have ht := hb hp
  change p.2<2+B.gamma
  change p.2≤2+2*B.gamma/3 at ht
  have hgamma : 0<B.gamma := B.gamma_pos
  linarith

theorem f_match (p : OutgoingCylinder x d n) (hp : p.2<2+B.gamma) : letI := CS;
    fZ p=fN (F p) := by
  letI := CS
  rw [P043RotationOutgoingCylinderPosting.toCap_value x d n hn S anchor B hS p hp,
    P043RotationOutgoingCapCutoff.f_tail]
  congr 1
  apply Prod.ext
  · rfl
  · change p.2=2-(2-p.2)
    ring
end Outgoing

#print axioms Incoming.cap_f_support
#print axioms Incoming.cylinder_f_support
#print axioms Outgoing.cap_f_support
#print axioms Outgoing.cylinder_f_support
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderSupport
