import P043SourceIncomingPhysicalReadPrefix

set_option linter.unusedSectionVars false

/-! Original helper P043OriginalOutgoingCanonicalRead; exact post-import bytes follow. -/
section SourceAssemblyPart2

/-! The original canonical SOURCE in outgoing normalized cap coordinates
reads the same physical tensor and the same GG24 frame as the full end
column, throughout the exact open transition band. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingCanonicalRead
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply
open Geometry.GG01 Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open Geometry.GG25Canonical Geometry.GG24
open P037SameWitness P037PairedNative P037OriginalSourceSections
open P037BandPoints P037FullOriginalBand P037FullOriginalCapCenters
open P037OutgoingOriginalCap P037NativeCapArrows P037Postings P037BandMaps
open P026FullOriginalRead P026MixedOutgoingRegular P043OriginalOutgoingCylinderTensor
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hn : 0<n) (anchor : Circle) (w : Paired x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "J" => OutgoingNativeProductModel
variable (c : actual962FullPiece x d n)
local notation "L" => P043OriginalOutgoingBandParameter.coordinate x d n S hn hS anchor w.B c
variable (z0 : E4) (hp0 : (P043OriginalOutgoingBandParameter.coordinate x d n S hn hS anchor w.B c).symm z0∈active x d n)
local notation "G" => P043OriginalOutgoingCylinderRegular.chart x d n L z0 hp0
local notation "P" => P043OriginalOutgoingCylinderRegular.physicalPoint x d n S L z0 hp0
local notation "U" => (G).source

p043_incoming_canonical_observe "physical_ends_007"
theorem native_domain (z : E4) (hz : z∈(L).target) :
    z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inl c)).domain := by
  have h := P043OriginalOutgoingBandParameter.coordinate_domain x d n S hn hS anchor w.B c
    ((L).symm z) ((L).map_target hz)
  have hPoint := (L).right_inv hz
  have hDomain := Eq.mp
    (congrArg (fun y : E4 => y∈(outgoing809NormalizedChart x d n S hn c).domain) hPoint) h
  exact hDomain

p043_incoming_canonical_observe "physical_ends_008"
theorem physical_lift (z : E4) (hz : z∈U) :
    OriginalLift x d n S
      ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inl c)).projection z) (P z) := by
  have ht := (L).map_target hz.1
  have hbandSource : (L).symm z∈(outgoingCapCylinder x d n hn S anchor w.B hS).target := ht.1
  have hTarget := P037BandMaps.outgoingCapCylinder_target.{u} x d n hn S anchor w.B hS
  have hband := Eq.mp
    (congrArg (fun A : Set (OutgoingBoundary x d n×ℝ) => (L).symm z∈A) hTarget) hbandSource
  change 2+w.B.gamma/3<((L).symm z).2 ∧ ((L).symm z).2<2+2*w.B.gamma/3 at hband
  let q : OutgoingBoundary x d n×BandOffset w.B.gamma :=
    (((L).symm z).1,⟨((L).symm z).2-2,by
      change w.B.gamma/3<((L).symm z).2-2 ∧ ((L).symm z).2-2<2*w.B.gamma/3
      constructor <;> linarith [hband.1,hband.2]⟩)
  have he : (q.1,2+q.2.val)=(L).symm z := by
    apply Prod.ext
    · rfl
    · change 2+(((L).symm z).2-2)=((L).symm z).2
      ring
  have hg := P043OriginalOutgoingCylinderRegular.chart_read x d n L z0 hp0 z hz
  have hpoint := he.trans hg.symm
  have hcoordSource := Eq.mp
    (congrArg (fun y : OutgoingBoundary x d n×ℝ => y∈(L).source) he.symm) ht
  have hproj0 := P043OriginalOutgoingBandParameter.coordinate_projection
    x d n S hn hS anchor w.B w.Q.D7.charts.beta c q hcoordSource
  refine ⟨outgoingRetainedPoint x d n hn S anchor w.B q,?_,?_⟩
  ·
    have hRead := congrArg (fun p : Complement S.completion => p.val)
      (P043OriginalOutgoingCylinderTensor.point_eq_source x d n S (G z))
    apply Eq.trans ?_ hRead.symm
    change openEndMap (d:=d.disk) true
      (q.1.val.2,rawTime x d n hn S anchor w.B q.2)=
      openEndMap (d:=d.disk) true
        ((G z).val.1.val.2,⟨(G z).val.2,(G z).property.2⟩)
    apply congrArg (openEndMap (d:=d.disk) true)
    apply Prod.ext
    · exact congrArg (fun y : OutgoingBoundary x d n=>y.val.2) (congrArg Prod.fst hpoint)
    · exact Subtype.ext (congrArg Prod.snd hpoint)
  ·
    have hcoord := (congrArg (fun y : OutgoingBoundary x d n×ℝ => L y) he).trans
      ((L).right_inv hz.1)
    exact hproj0.symm.trans
      (congrArg (fun y : E4 =>
        (normalized809Family x d n S hn w.Q.D7.charts.beta (.inl c)).projection y) hcoord)

p043_incoming_canonical_observe "physical_ends_009_abstract_membership"
private theorem p043OriginalLiftMembership
    (x0 : TargetSpectralPoint) (d0 : SourceWorkingDisk x0) (n0 : ℕ)
    (S0 : ASDSetup.Raw.{u} d0.disk n0 x0.omega)
    (y : ActualTwoCapAttachment x0 d0 S0.completion)
    (p0 : Complement S0.completion)
    (h : OriginalLift x0 d0 n0 S0 y p0) :
    p0.val ∈ capAttachmentOriginalPiece x0 d0 S0.completion := by
  change ∃ q : capAttachmentOriginalPiece x0 d0 S0.completion,
    q.val = p0.val ∧ rightInclusion (actualTwoCapOverlap x0 d0 S0.completion) q = y at h
  rcases h with ⟨q,hq,_⟩
  exact hq ▸ q.property

p043_incoming_canonical_observe "physical_ends_009"
theorem point_piece (z : E4) (hz : z∈U) :
    (P z).val∈capAttachmentOriginalPiece x d S.completion := by
  exact p043OriginalLiftMembership x d n S
    ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inl c)).projection z)
    (P z) (physical_lift x d n S hS hn anchor w c z0 hp0 z hz)

p043_incoming_canonical_observe "physical_ends_010"
theorem band_bounds (z : E4) (hz : z∈(L).target) :
    2+w.B.gamma/3<((L).symm z).2 ∧ ((L).symm z).2<2+2*w.B.gamma/3 := by
  have ht := (L).map_target hz
  have hbandSource : (L).symm z∈(outgoingCapCylinder x d n hn S anchor w.B hS).target := ht.1
  have hTarget := P037BandMaps.outgoingCapCylinder_target.{u} x d n hn S anchor w.B hS
  have hband := Eq.mp
    (congrArg (fun A : Set (OutgoingBoundary x d n×ℝ) => (L).symm z∈A) hTarget) hbandSource
  exact hband

p043_incoming_canonical_observe "physical_ends_011"
theorem point_beta (z : E4) (hz : z∈U) :
    (P z).val∈SourceTruncatedCollarGluing.cutOpen S.completion (1+w.Q.D7.charts.beta) := by
  have ht := band_bounds x d n S hS hn anchor w c z hz.1
  have hPoint := congrArg (fun p : Complement S.completion => p.val)
    (P043OriginalOutgoingCylinderTensor.point_eq_source x d n S (G z))
  have hClockOpen := actualAttachedTime_openEnd_all d.disk true
    ((G z).val.1.val.2,⟨(G z).val.2,(G z).property.2⟩)
  have hClock := (congrArg (actualAttachedTime d.disk) hPoint).trans hClockOpen
  have hg := P043OriginalOutgoingCylinderRegular.chart_read x d n L z0 hp0 z hz
  have htime : (G z).val.2 = ((L).symm z).2 := congrArg Prod.snd hg
  have hb : w.Q.D7.charts.beta=w.B.gamma := w.Q.betaEq.trans w.beta_eq
  have hgamma : 0 < w.B.gamma := w.B.gamma_pos
  have hHeight : (G z).val.2 < (1+w.Q.D7.charts.beta)+1 := by
    linarith only [ht.2,htime,hb,hgamma]
  change actualAttachedTime d.disk (P z).val < (1+w.Q.D7.charts.beta)+1
  exact hClock.trans_lt hHeight

p043_incoming_canonical_observe "physical_ends_012"
def band (z : E4) (hz : z∈(L).target) : OutgoingBoundary x d n×BandOffset w.B.gamma :=
  (((L).symm z).1,⟨((L).symm z).2-2,by
    have ht := band_bounds x d n S hS hn anchor w c z hz
    change w.B.gamma/3<((L).symm z).2-2 ∧ ((L).symm z).2-2<2*w.B.gamma/3
    constructor <;> linarith [ht.1,ht.2]⟩)

p043_incoming_canonical_observe "physical_ends_013"
theorem band_clock (z : E4) (hz : z∈(L).target) :
    let q := band x d n S hS hn anchor w c z hz
    (q.1,2+q.2.val)=(L).symm z := by
  refine Prod.ext (by rfl) ?_
  change 2+(((L).symm z).2-2)=((L).symm z).2
  ring

p043_incoming_canonical_observe "physical_ends_014"
theorem cap_at_band (z : E4) (hz : z∈(L).target) :
    outgoingParameter x d n hn S c z=
      capIndex x d n (outgoingCenter x d n hn S anchor w.B
        (band x d n S hS hn anchor w c z hz)) := by
  letI : ChartedSpace (EuclideanHalfSpace 4)
      (KnotHolonomy.ContractRevision20261109.SourceCapBranchedCarrier.CapFilledCarrier x d n) :=
    P037Postings.instChartedSpaceEuclideanHalfSpaceOfNatNatCapFilledCarrier_p037ActualCapPostings
      x d n
  letI := CS
  have ht := (L).map_target hz
  have he := (outgoingParameter x d n hn S c).right_inv ht.2.2
  change outgoingParameter x d n hn S c (L ((L).symm z))=
    (outgoingCapPosting x d n hn S anchor w.B hS).symm
      ((outgoingCapCylinder x d n hn S anchor w.B hS).symm ((L).symm z)) at he
  have hParameter := congrArg (fun y : E4 => outgoingParameter x d n hn S c y)
    ((L).right_inv hz)
  have hBand := congrArg (fun p : OutgoingBoundary x d n×ℝ =>
    (outgoingCapPosting x d n hn S anchor w.B hS).symm
      ((outgoingCapCylinder x d n hn S anchor w.B hS).symm p))
    (band_clock x d n S hS hn anchor w c z hz)
  have hCap := P043OriginalOutgoingBandParameter.cap_inverse_band.{u}
    x d n S hn hS anchor w.B (band x d n S hS hn anchor w c z hz)
  exact hParameter.symm.trans (he.trans (hBand.symm.trans hCap))

variable (hAb : EndpointIndexContracts.AbelianBoundary S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

p043_incoming_canonical_observe "physical_ends_015"
theorem model_frame (z : E4) (hz : z∈U) (v : AdjointModel) :
    actualPhysicalFibreRead x d n S hn anchor hS hAb hR (.inl c) z (P z) v=
      physicalFrame x d n S hS hAb anchor (G z) (initialFrame S hS hAb anchor v) := by
  let q := band x d n S hS hn anchor w c z hz.1
  have hg := P043OriginalOutgoingCylinderRegular.chart_read x d n L z0 hp0 z hz
  have hq : q.1.val.2∉range d.representative := by
    have h := (G z).property.1
    change (G z).val.1.val.2∉range d.representative at h
    rwa [hg] at h
  let b := P043OriginalOutgoingSeamClock.seam x d n ⟨q.1,hq⟩
    (bandAttachmentTime x d n hn S anchor w.B q.2)
  have hb : b.val=outgoingOriginalSeam x d n hn S anchor w.B q :=
    P043OriginalOutgoingSeamClock.seam_value x d n hn _ _
  have hcap : b.val.val.2=P026GG28CapGlobalOutgoing.physicalLift x d n S hn c z := by
    rw [hb]
    have hc := congrArg Subtype.val (cap_at_band x d n S hS hn anchor w c z hz.1)
    have hphysical := P037NativeCapArrows.outgoingParameter_physical.{u} x d n hn S c z
      (native_domain x d n S hS hn anchor w c z hz.1)
    exact hc.symm.trans hphysical
  have hpost : actualGG24FromRegularSeam x d n S.completion b=posting x d n S (G z) := by
    have hseam := P043OriginalOutgoingSeamClock.band_seam_posting x d n S hn anchor w.B q hq b hb
    refine hseam.trans ?_
    apply congrArg (P043OriginalOutgoingEndPosting.nativePosting x d n S)
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst hg).symm
    · apply Subtype.ext
      exact (congrArg Prod.snd (band_clock x d n S hS hn anchor w c z hz.1)).trans
        (congrArg Prod.snd hg).symm
  have hf := P037ClosedRegularStored.outgoing_model_read x d n S hn anchor hS hAb hR c z b hcap v
  change actualPhysicalFibreRead x d n S hn anchor hS hAb hR (.inl c) z
    (actualGG24FromRegularSeam x d n S.completion b).val.2.val v=
    actualCanonicalPhysicalFrame x d S hS hAb anchor
      (actualGG24FromRegularSeam x d n S.completion b) (initialFrame S hS hAb anchor v) at hf
  have hstatement := congrArg
    (fun y : @Geometry.GG24.ActualPulledEndCover.{u} x d n S =>
      actualPhysicalFibreRead x d n S hn anchor hS hAb hR (.inl c) z y.val.2.val v=
        actualCanonicalPhysicalFrame x d S hS hAb anchor y
          (initialFrame S hS hAb anchor v)) hpost
  exact Eq.mp hstatement hf

variable (pos : PositiveNormalConvention S)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1) (s : OriginalCore S 1 R1)

p043_incoming_canonical_observe "physical_ends_016"
theorem canonical_physical (z : E4) (hz : z∈U) (v : E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    actualPhysicalFibreRead x d n S hn anchor hS hAb hR (.inl c) z (P z)
      (canonicalOne (P043RotationOriginalSource.sourceSection x d n S hn anchor w hS hAb pos hR R1 s)
        (.inl c) z v)=
      physicalTensor S R1 s (P z) (fun _=>mfderiv (𝓡 4) (𝓡 4) P z v) :=
  P043OriginalCanonicalPhysicalRead.canonical_one_physical_of_lift
    x d n S hS hAb anchor hn w pos hR R1 s z P U (G).open_source hz
    (native_domain x d n S hS hn anchor w c z hz.1)
    (physical_lift x d n S hS hn anchor w c z0 hp0)
    (point_piece x d n S hS hn anchor w c z0 hp0 z hz)
    (point_beta x d n S hS hn anchor w c z0 hp0 z hz) v

p043_incoming_canonical_observe "physical_ends_017"
def canonical_native (z : E4) (hz : z∈U) (v : E4) :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let hModel := model_frame x d n S hS hn anchor w c z0 hp0 hAb hR z hz
    (canonicalOne (P043RotationOriginalSource.sourceSection x d n S hn anchor w hS hAb pos hR R1 s)
      (.inl c) z v)
  let hPhysical := canonical_physical x d n S hS hn anchor w c z0 hp0 hAb hR pos R1 s z hz v
  let hMapped := congrArg
    (fun a : Fiber S.bundle (P z) => (physicalFrame x d n S hS hAb anchor (G z)).symm a)
    (hModel.symm.trans hPhysical)
  let hCancel := LinearIsometryEquiv.symm_apply_apply
    (physicalFrame x d n S hS hAb anchor (G z))
    (initialFrame S hS hAb anchor
      (canonicalOne (P043RotationOriginalSource.sourceSection x d n S hn anchor w hS hAb pos hR R1 s)
        (.inl c) z v))
  let hFrame := hCancel.symm.trans hMapped
  let hd := mfderiv_comp z (((point_smooth x d n S) (G z)).mdifferentiableAt (by simp))
    ((G).mdifferentiableAt (by simp) hz)
  let hReading := congrArg
    (fun A : E4→L[ℝ]Model 4 =>
      (physicalFrame x d n S hS hAb anchor (G z)).symm
        (physicalTensor S R1 s (P z) (fun _ => A v))) hd
  let hRegular := P043OriginalOutgoingCylinderTensor.regularTensor_apply
    x d n S hS hAb anchor (r := 1) R1 s (G z) (fun _ => mfderiv (𝓡 4) J G z v)
  hFrame.trans (hReading.trans hRegular.symm)

#print axioms model_frame
#print axioms canonical_native
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingCanonicalRead

end
end SourceAssemblyPart2

