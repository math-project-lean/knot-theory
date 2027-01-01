import P043OriginalIncomingBandParameter
import P037OutgoingNativeCapArrow
import P037FullBandCenterIncidence

/-! The literal outgoing full-native cap coordinates provide the retained
reference lift for every branch-axis point. Only true native inverses are
used; the coarse branched projection is never inverted. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingBandParameter
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualTwoCapDivisor001
open Geometry.GG41Original Geometry.GG41Product Geometry.GG02.NormalizedFamily809
open Geometry.GG02
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983
open Geometry.GG02.Outgoing809 Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open P037BandMaps P037BandPoints P037FullOriginalBand P037FullOriginalCapCenters
open P037FullBandIncidence P037OutgoingOriginalCap P037NativeCapArrows P037Postings
open P037PairedNative P037SameWitness P043OriginalRetainedLift
open KnotHolonomy.P043OriginalEndReferenceTransport
open KnotHolonomy.ContractRevision20261125.P003 BoundaryConnectionRestriction

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n]
  (hS : S.GeometryConditions) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "Y" => OutgoingBoundary x d n
local notation "JO" => OutgoingNativeProductModel
local notation "K" => modelWithCornersEuclideanHalfSpace 4
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : IsManifold K ∞ (CapFilledCarrier x d n) := capFilledIsManifold x d n (NeZero.pos n)

def coordinate (c : actual962FullPiece x d n) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    PartialDiffeomorph JO (𝓡 4) (Y×ℝ) E4 ∞ := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  exact (outgoingCapCylinder x d n hn S anchor B hS).symm.trans
    ((outgoingCapPosting x d n hn S anchor B hS).symm.trans
      (outgoingParameter x d n hn S c).symm)

theorem cap_inverse_band (q : Y×BandOffset B.gamma) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    (outgoingCapPosting x d n hn S anchor B hS).symm
      ((outgoingCapCylinder x d n hn S anchor B hS).symm (q.1,2+q.2.val))=
      capIndex x d n (outgoingCenter x d n hn S anchor B q) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  have hc : outgoingCapPoint x d n hn S anchor B q∈
      (outgoingCapCylinder x d n hn S anchor B hS).source := by
    rw [outgoingCapCylinder_source]
    exact ⟨q,rfl⟩
  have hi : (outgoingCapCylinder x d n hn S anchor B hS).symm (q.1,2+q.2.val)=
      outgoingCapPoint x d n hn S anchor B q := by
    have h := (outgoingCapCylinder x d n hn S anchor B hS).left_inv hc
    change (outgoingCapCylinder x d n hn S anchor B hS).symm
      (outgoingCapCylinder x d n hn S anchor B hS (outgoingCapPoint x d n hn S anchor B q))=_ at h
    rwa [outgoingCapCylinder_value] at h
  change (outgoingCapPosting x d n hn S anchor B hS).symm
    ((outgoingCapCylinder x d n hn S anchor B hS).symm (q.1,2+q.2.val))=_
  rw [hi,←outgoing_center_own_cap x d n hn S anchor B q]
  exact (outgoingCapPosting x d n hn S anchor B hS).left_inv (by
    rw [outgoingCapPosting_source]
    trivial)

theorem coordinate_domain (c : actual962FullPiece x d n) (p : Y×ℝ)
    (hp : p∈(coordinate x d n S hn hS anchor B c).source) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    coordinate x d n S hn hS anchor B c p∈
      (outgoing809NormalizedChart x d n S hn c).domain := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  rw [←outgoingParameter_source]
  exact (outgoingParameter x d n hn S c).map_target hp.2.2

theorem coordinate_projection (beta : ℝ) (c : actual962FullPiece x d n)
    (q : Y×BandOffset B.gamma)
    (hq : (q.1,2+q.2.val)∈(coordinate x d n S hn hS anchor B c).source) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    (normalized809Family x d n S hn beta (.inl c)).projection
      (coordinate x d n S hn hS anchor B c (q.1,2+q.2.val))=
      rightInclusion (actualTwoCapOverlap x d S.completion)
        (outgoingRetainedPoint x d n hn S anchor B q) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  have hd := coordinate_domain x d n S hn hS anchor B c _ hq
  have he := (outgoingParameter x d n hn S c).right_inv hq.2.2
  change outgoingParameter x d n hn S c
    (coordinate x d n S hn hS anchor B c (q.1,2+q.2.val))=
      (outgoingCapPosting x d n hn S anchor B hS).symm
        ((outgoingCapCylinder x d n hn S anchor B hS).symm (q.1,2+q.2.val)) at he
  rw [cap_inverse_band] at he
  rw [outgoingParameter_point x d n hn S c _ hd] at he
  change (outgoing809NormalizedChart x d n S hn c).projection _=_
  rw [normalizedPoint_original_projection x d n hn S c _ hd,he]
  exact outgoing_compact_copy x d n hn S anchor B q

def parameter (beta : ℝ) (c : actual962FullPiece x d n) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    BandParameter (S:=S) (hn:=hn) (beta:=beta) (i:=.inl c)
      𝓘(ℝ,BoundaryCoord) (fun y : Y => y.val.2) true := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  exact {
    chart := coordinate x d n S hn hS anchor B c
    positive := by
      intro p hp
      have hband : p∈(outgoingCapCylinder x d n hn S anchor B hS).target := hp.1
      rw [outgoingCapCylinder_target] at hband
      have hg : 0<B.gamma := B.gamma_pos
      change 2+B.gamma/3<p.2 ∧ p.2<2+2*B.gamma/3 at hband
      linarith
    physical := by
      intro p hp
      have hband : p∈(outgoingCapCylinder x d n hn S anchor B hS).target := hp.1
      rw [outgoingCapCylinder_target] at hband
      change 2+B.gamma/3<p.2 ∧ p.2<2+2*B.gamma/3 at hband
      let q : Y×BandOffset B.gamma := (p.1,⟨p.2-2,by
        change B.gamma/3<p.2-2 ∧ p.2-2<2*B.gamma/3
        constructor <;> linarith [hband.1,hband.2]⟩)
      have he : (q.1,2+q.2.val)=p := by
        apply Prod.ext
        · rfl
        · change 2+(p.2-2)=p.2
          ring
      refine ⟨outgoingRetainedPoint x d n hn S anchor B q,?_,?_⟩
      · change openEndMap (d:=d.disk) true (q.1.val.2,rawTime x d n hn S anchor B q.2)=_
        apply congrArg (openEndMap (d:=d.disk) true)
        apply Prod.ext
        · rfl
        · exact Subtype.ext (congrArg Prod.snd he)
      · rw [←he]
        exact coordinate_projection x d n S hn hS anchor B beta c q (he.symm ▸ hp) }

theorem coordinate_center (q : Y×BandOffset B.gamma) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    (q.1,2+q.2.val)∈(coordinate x d n S hn hS anchor B
      (outgoingCenter x d n hn S anchor B q)).source ∧
    coordinate x d n S hn hS anchor B (outgoingCenter x d n hn S anchor B q)
      (q.1,2+q.2.val)=
      normalizedCenter x d n hn S (outgoingCenter x d n hn S anchor B q) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  let c := outgoingCenter x d n hn S anchor B q
  have hnrm := normalizedCenter_mem x d n hn S c
  have hps : normalizedCenter x d n hn S c∈(outgoingParameter x d n hn S c).source := by
    rw [outgoingParameter_source]
    exact hnrm
  have hpv : outgoingParameter x d n hn S c (normalizedCenter x d n hn S c)=capIndex x d n c :=
    (outgoingParameter_point x d n hn S c _ hnrm).trans (normalizedPoint_at_center x d n hn S c)
  have hct : (q.1,2+q.2.val)∈(outgoingCapCylinder x d n hn S anchor B hS).target := by
    rw [outgoingCapCylinder_target]
    have hb : B.gamma/3<q.2.val ∧ q.2.val<2*B.gamma/3 := q.2.property
    constructor <;> linarith [hb.1,hb.2]
  have hc : (outgoingCapCylinder x d n hn S anchor B hS).symm (q.1,2+q.2.val)=
      outgoingCapPoint x d n hn S anchor B q := by
    have h := (outgoingCapCylinder x d n hn S anchor B hS).left_inv (by
      rw [outgoingCapCylinder_source]
      exact ⟨q,rfl⟩)
    change (outgoingCapCylinder x d n hn S anchor B hS).symm
      (outgoingCapCylinder x d n hn S anchor B hS (outgoingCapPoint x d n hn S anchor B q))=_ at h
    rwa [outgoingCapCylinder_value] at h
  have hcp : (outgoingCapCylinder x d n hn S anchor B hS).symm (q.1,2+q.2.val)∈
      (outgoingCapPosting x d n hn S anchor B hS).target := by
    rw [hc,←outgoing_center_own_cap x d n hn S anchor B q]
    exact (outgoingCapPosting x d n hn S anchor B hS).map_source (by
      rw [outgoingCapPosting_source]
      trivial)
  constructor
  · refine ⟨hct,hcp,?_⟩
    change (outgoingCapPosting x d n hn S anchor B hS).symm
      ((outgoingCapCylinder x d n hn S anchor B hS).symm (q.1,2+q.2.val))∈
        (outgoingParameter x d n hn S c).target
    rw [cap_inverse_band,←hpv]
    exact (outgoingParameter x d n hn S c).map_source hps
  · change (outgoingParameter x d n hn S c).symm
      ((outgoingCapPosting x d n hn S anchor B hS).symm
        ((outgoingCapCylinder x d n hn S anchor B hS).symm (q.1,2+q.2.val)))=
          normalizedCenter x d n hn S c
    rw [cap_inverse_band,←hpv]
    exact (outgoingParameter x d n hn S c).left_inv hps

theorem center_axis (beta : ℝ) (q : Y×BandOffset B.gamma) (c : Circle)
    (hy : q.1.val.2=d.representative c) :
    (normalized809Family x d n S hn beta
      (.inl (outgoingCenter x d n hn S anchor B q))).projection
      (normalizedCenter x d n hn S (outgoingCenter x d n hn S anchor B q))∈
      actualTwoCapDivisor x d S.completion := by
  have hreg : (outgoingRetainedPoint x d n hn S anchor B q).val∈
      range (Completion.surfaceMap d.disk) := by
    refine ⟨endSurfacePoint (d:=d.disk) true (rawTime x d n hn S anchor B q.2) c,?_⟩
    rw [surfaceMap_endSurfacePoint]
    change openEndMap (d:=d.disk) true (d.representative c,_)=
      openEndMap (d:=d.disk) true (q.1.val.2,_)
    exact congrArg (openEndMap (d:=d.disk) true) (Prod.ext hy.symm rfl)
  have hcopy := (actualTwoCapDivisor_original_readback x d S.completion
    (outgoingRetainedPoint x d n hn S anchor B q)).mpr hreg
  exact (outgoing_center_projection x d n hn S anchor B beta q).symm ▸ hcopy

/-- Geometric reference adapter for the literal preserved normal SOURCE lift. -/
theorem reference_axis_of_lift (hGeom : S.GeometryConditions) (beta : ℝ) (y : Y) (c : Circle)
    (hy : y.val.2=d.representative c)
    (L0 : P037OriginalSourceSections.SourceLiftAt (hn:=hn) (β:=beta)
      (index:=P037OriginalSourceSections.allRetainedIndex x d n S)
      (.inl (outgoingCenter x d n hn S anchor B
        (y,P043OriginalIncomingBandParameter.referenceOffset x d n S hn anchor B)))
      (normalizedCenter x d n hn S (outgoingCenter x d n hn S anchor B
        (y,P043OriginalIncomingBandParameter.referenceOffset x d n S hn anchor B)))) :
    ∃ (s : Completion.Surface d.disk)
      (L : ReferenceLift S 𝓘(ℝ,BoundaryCoord) (fun y : Y => y.val.2) true s),
      (y,(P043OriginalIncomingBandParameter.referenceTime x d n S hn anchor B).val)∈L.chart.source := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  let q : Y×BandOffset B.gamma :=
    (y,P043OriginalIncomingBandParameter.referenceOffset x d n S hn anchor B)
  let C := outgoingCenter x d n hn S anchor B q
  let z := normalizedCenter x d n hn S C
  have axis : (normalized809Family x d n S hn beta (.inl C)).projection z∈
      actualTwoCapDivisor x d S.completion := by
    exact center_axis x d n S hn anchor B beta q c hy
  obtain ⟨s,a,A,hA⟩ := normal_arrow_at (.inl C) z L0 axis
  let P := parameter x d n S hn hGeom anchor B beta C
  refine ⟨s,referenceLift A P,?_⟩
  change (q.1,2+q.2.val)∈(referenceChart A P).source
  have hc := coordinate_center x d n S hn hGeom anchor B q
  refine ⟨hc.1,?_⟩
  change coordinate x d n S hn hGeom anchor B C (q.1,2+q.2.val)∈(originalDiffeomorph A).source
  rw [hc.2,originalDiffeomorph_source]
  exact hA

variable (w : Paired x d n S hn anchor)

include hS in
/-- The unchanged paired P037 input supplies the reference SOURCE lift. -/
theorem reference_axis (y : Y) (c : Circle) (hy : y.val.2=d.representative c) :
    ∃ (s : Completion.Surface d.disk)
      (L : ReferenceLift S 𝓘(ℝ,BoundaryCoord) (fun y : Y => y.val.2) true s),
      (y,(P043OriginalIncomingBandParameter.referenceTime x d n S hn anchor w.B).val)∈L.chart.source :=
  reference_axis_of_lift x d n S hn anchor w.B hS w.Q.D7.charts.beta y c hy
    (outgoing_band_sourceLift x d n S hn anchor w
      (y,P043OriginalIncomingBandParameter.referenceOffset x d n S hn anchor w.B))

include hn hS anchor w in
theorem all_time_axis (y : Y) (c : Circle) (hy : y.val.2=d.representative c)
    (t : Completion.PositiveTime) (ht : 1<t.val) :
    ∃ (s : Completion.Surface d.disk)
      (L : ReferenceLift S 𝓘(ℝ,BoundaryCoord) (fun y : Y => y.val.2) true s),
      (y,t.val)∈L.chart.source ∧ ∀q∈L.chart.source,1<q.2 := by
  obtain ⟨s,L,hp⟩ := reference_axis x d n S hn hS anchor w y c hy
  let r := P043OriginalIncomingBandParameter.referenceTime x d n S hn anchor w.B
  have hr := P043OriginalIncomingBandParameter.referenceTime_gt_one x d n S hn anchor w.B
  refine ⟨_,atTime L hS y r hr c hp hy t ht,?_,?_⟩
  · exact atTime_center L hS y r hr c hp hy t ht
  · exact atTime_deep L hS y r hr c hp hy t ht

#print axioms coordinate_projection
#print axioms reference_axis
#print axioms all_time_axis
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingBandParameter
