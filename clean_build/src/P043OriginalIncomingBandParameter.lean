import P043OriginalRetainedLift

/-! Literal incoming product-cylinder coordinates supply the reference
native lift. The preserved SOURCE arrow and its normal retarget are
selected on the same paired witness at raw time 2+gamma/2. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingBandParameter
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001 SourceActualTwoCapDivisor001
open Geometry.GG41Original Geometry.GG41Product Geometry.GG02.NormalizedFamily809
open Geometry.GG02 Geometry.GG02.OriginalBeta809 Geometry.GG02.Incoming809 Incoming809
open P037BandMaps P037BandPoints P037FullOriginalBand P037FullOriginalCapCenters
open P037IncomingAuxiliary P037IncomingGeometry P037PairedNative P037SameWitness
open P043OriginalRetainedLift KnotHolonomy.P043OriginalEndReferenceTransport
open KnotHolonomy.ContractRevision20261125.P003 BoundaryConnectionRestriction

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n]
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

/-- The exact original incoming cap/cylinder map followed by the actual
radial coordinate. Its inverse and every derivative are genuine. -/
def coordinate :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    PartialDiffeomorph SphereTimeModel (𝓡 4) (UnitS3×ℝ) E4 ∞ := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  exact (incomingCapCylinder x d n hn S anchor B).symm.trans
    (radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le).toPartialDiffeomorph

theorem coordinate_source :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    (coordinate x d n S hn anchor B).source=
      {p : UnitS3×ℝ | p.2∈Ioo (2+B.gamma/3) (2+2*B.gamma/3)} := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  ext p
  change (p∈(incomingCapCylinder x d n hn S anchor B).target ∧ _∈univ) ↔ _
  rw [incomingCapCylinder_target]
  simp only [mem_univ,and_true]

theorem coordinate_band_mem (q : UnitS3×BandOffset B.gamma) :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    (q.1,2+q.2.val)∈(coordinate x d n S hn anchor B).source := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  rw [coordinate_source]
  have h : B.gamma/3<q.2.val ∧ q.2.val<2*B.gamma/3 := q.2.property
  constructor <;> linarith [h.1,h.2]

theorem coordinate_value (q : UnitS3×BandOffset B.gamma) :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    coordinate x d n S hn anchor B (q.1,2+q.2.val)=
      (incomingCenter x d n hn S anchor B q).val := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  have hc : incomingCapPoint x d n hn S anchor B q ∈
      (incomingCapCylinder x d n hn S anchor B).source := by
    rw [incomingCapCylinder_source]
    exact ⟨q,rfl⟩
  have hi : (incomingCapCylinder x d n hn S anchor B).symm (q.1,2+q.2.val)=
      incomingCapPoint x d n hn S anchor B q := by
    have h := (incomingCapCylinder x d n hn S anchor B).left_inv hc
    change (incomingCapCylinder x d n hn S anchor B).symm
      (incomingCapCylinder x d n hn S anchor B (incomingCapPoint x d n hn S anchor B q))=_ at h
    rwa [incomingCapCylinder_value] at h
  change radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le
    ((incomingCapCylinder x d n hn S anchor B).symm (q.1,2+q.2.val))=_
  exact (congrArg (radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (hi.trans (incomingCapPoint_original_cap x d n hn S anchor B q).symm)).trans
      (radialDiffeomorph_cap x d B.gamma B.gamma_pos B.gamma_lt_width.le _)

theorem coordinate_projection (beta : ℝ) (c : incomingCapBall)
    (q : UnitS3×BandOffset B.gamma) :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    (normalized809Family x d n S hn beta (.inr (.inl c))).projection
      (coordinate x d n S hn anchor B (q.1,2+q.2.val))=
      rightInclusion (actualTwoCapOverlap x d S.completion)
        (incomingRetainedPoint x d n hn S anchor B q) := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  rw [coordinate_value]
  have he : incoming863InverseChart c (incomingCenter x d n hn S anchor B q).val=
      incomingCenter x d n hn S anchor B q := by
    apply Subtype.ext
    exact (incoming949_chart_exact c).2.2 _ (by
      rw [(incoming949_chart_exact c).1]
      exact (incomingCenter x d n hn S anchor B q).property)
  change Geometry.GP942.Rescue809.incomingInclusion x d S.completion
    (incomingNativeBallMap n (incoming863InverseChart c
      (incomingCenter x d n hn S anchor B q).val))=_
  rw [he]
  exact incoming_compact_copy x d n hn S anchor B q

def parameter (beta : ℝ) (c : incomingCapBall) :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    BandParameter (S:=S) (hn:=hn) (beta:=beta) (i:=.inr (.inl c))
      (𝓡 3) (incomingNativeSphereMap n) false := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  exact {
    chart := coordinate x d n S hn anchor B
    positive := by
      intro p hp
      rw [coordinate_source] at hp
      have hg : 0<B.gamma := B.gamma_pos
      change 2+B.gamma/3<p.2 ∧ p.2<2+2*B.gamma/3 at hp
      linarith
    physical := by
      intro p hp
      have hp' := hp
      rw [coordinate_source] at hp'
      change 2+B.gamma/3<p.2 ∧ p.2<2+2*B.gamma/3 at hp'
      let q : UnitS3×BandOffset B.gamma := (p.1,⟨p.2-2,by
        change B.gamma/3<p.2-2 ∧ p.2-2<2*B.gamma/3
        constructor <;> linarith [hp'.1,hp'.2]⟩)
      have he : (q.1,2+q.2.val)=p := by
        apply Prod.ext
        · rfl
        · change 2+(p.2-2)=p.2
          ring
      refine ⟨incomingRetainedPoint x d n hn S anchor B q,?_,?_⟩
      · change openEndMap (d:=d.disk) false
          (incomingNativeSphereMap n q.1,rawTime x d n hn S anchor B q.2)=_
        apply congrArg (openEndMap (d:=d.disk) false)
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          exact congrArg Prod.snd he
      · rw [←he]
        exact coordinate_projection x d n S hn anchor B beta c q }

/-- The fixed raw reference lies strictly inside the original common J. -/
def referenceOffset : BandOffset B.gamma :=
  ⟨B.gamma/2,by constructor <;> have hg : 0<B.gamma := B.gamma_pos <;> linarith⟩

def referenceTime : Completion.PositiveTime :=
  rawTime x d n hn S anchor B (referenceOffset x d n S hn anchor B)

theorem referenceTime_gt_one : 1<(referenceTime x d n S hn anchor B).val := by
  change 1<2+B.gamma/2
  have hg : 0<B.gamma := B.gamma_pos
  linarith

theorem center_axis (beta : ℝ) (q : UnitS3×BandOffset B.gamma) (c : Circle)
    (hy : incomingNativeSphereMap n q.1=unknotRepresentative c) :
    (normalized809Family x d n S hn beta
      (.inr (.inl (incomingCenter x d n hn S anchor B q)))).projection
      (incomingCenter x d n hn S anchor B q).val∈actualTwoCapDivisor x d S.completion := by
  have hreg : (incomingRetainedPoint x d n hn S anchor B q).val∈
      range (Completion.surfaceMap d.disk) := by
    refine ⟨endSurfacePoint (d:=d.disk) false (rawTime x d n hn S anchor B q.2) c,?_⟩
    rw [surfaceMap_endSurfacePoint]
    change openEndMap (d:=d.disk) false (unknotRepresentative c,_)=
      openEndMap (d:=d.disk) false (incomingNativeSphereMap n q.1,_)
    exact congrArg (openEndMap (d:=d.disk) false) (Prod.ext hy.symm rfl)
  have hcopy := (actualTwoCapDivisor_original_readback x d S.completion
    (incomingRetainedPoint x d n hn S anchor B q)).mpr hreg
  exact (incoming_center_projection x d n hn S anchor B beta q).symm ▸ hcopy

/-- Geometric adapter for a literal retained SOURCE lift. The concrete
paired application below supplies this lift from the unchanged P037 input. -/
theorem reference_axis_of_lift (beta : ℝ) (y : UnitS3) (c : Circle)
    (hy : incomingNativeSphereMap n y=unknotRepresentative c)
    (L0 : P037OriginalSourceSections.SourceLiftAt (hn:=hn) (β:=beta)
      (index:=P037OriginalSourceSections.allRetainedIndex x d n S)
      (.inr (.inl (incomingCenter x d n hn S anchor B
        (y,referenceOffset x d n S hn anchor B))))
      (incomingCenter x d n hn S anchor B (y,referenceOffset x d n S hn anchor B)).val) :
    ∃ (s : Completion.Surface d.disk)
      (L : ReferenceLift S (𝓡 3) (incomingNativeSphereMap n) false s),
      (y,(referenceTime x d n S hn anchor B).val)∈L.chart.source := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  let q : UnitS3×BandOffset B.gamma := (y,referenceOffset x d n S hn anchor B)
  let C := incomingCenter x d n hn S anchor B q
  have axis : (normalized809Family x d n S hn beta (.inr (.inl C))).projection C.val∈
      actualTwoCapDivisor x d S.completion := center_axis x d n S hn anchor B beta q c hy
  obtain ⟨s,a,A,hA⟩ := normal_arrow_at (.inr (.inl C)) C.val L0 axis
  let P := parameter x d n S hn anchor B beta C
  refine ⟨s,referenceLift A P,?_⟩
  change (q.1,2+q.2.val)∈(referenceChart A P).source
  refine ⟨coordinate_band_mem x d n S hn anchor B q,?_⟩
  change coordinate x d n S hn anchor B (q.1,2+q.2.val)∈(originalDiffeomorph A).source
  rw [coordinate_value,originalDiffeomorph_source]
  exact hA

variable (w : Paired x d n S hn anchor)

/-- At every actual incoming axis point, the same paired P037 witness
supplies the original normal chart and literal reference lift. -/
theorem reference_axis (y : UnitS3) (c : Circle)
    (hy : incomingNativeSphereMap n y = unknotRepresentative c) :
    ∃ (s : Completion.Surface d.disk)
      (L : ReferenceLift S (𝓡 3) (incomingNativeSphereMap n) false s),
      (y,(referenceTime x d n S hn anchor w.B).val)∈L.chart.source :=
  reference_axis_of_lift x d n S hn anchor w.B w.Q.D7.charts.beta y c hy
    (incoming_band_sourceLift x d n S hn anchor w
      (y,referenceOffset x d n S hn anchor w.B))

include hn anchor w in
/-- Actual all-time incoming axis lift in the unchanged original atlas. -/
theorem all_time_axis (hS : S.GeometryConditions) (y : UnitS3) (c : Circle)
    (hy : incomingNativeSphereMap n y=unknotRepresentative c)
    (t : Completion.PositiveTime) (ht : 1<t.val) :
    ∃ (s : Completion.Surface d.disk)
      (L : ReferenceLift S (𝓡 3) (incomingNativeSphereMap n) false s),
      (y,t.val)∈L.chart.source ∧ ∀q∈L.chart.source,1<q.2 := by
  obtain ⟨s,L,hp⟩ := reference_axis x d n S hn anchor w y c hy
  let r := referenceTime x d n S hn anchor w.B
  have hr := referenceTime_gt_one x d n S hn anchor w.B
  refine ⟨_,atTime L hS y r hr c hp hy t ht,?_,?_⟩
  · exact atTime_center L hS y r hr c hp hy t ht
  · exact atTime_deep L hS y r hr c hp hy t ht

#print axioms coordinate_projection
#print axioms reference_axis
#print axioms all_time_axis
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingBandParameter
