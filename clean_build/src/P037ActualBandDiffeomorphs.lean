import P037ProductBandMaps

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandMaps
open P037BandPoints P037OpenPartial
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open SourceCapBranchedCarrier SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open Geometry.GG25Canonical Geometry.GG41Original Geometry.GG41Product
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions) [NeZero n]
local notation "Y" => OutgoingBoundary x d n
local notation "Nout" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "Nin" => P037IncomingAuxiliary.ActualIncomingNativeCap x d
local notation "J" => OutgoingNativeProductModel
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)

/-- The literal same-B exact band posted into the actual outgoing cap. -/
def outgoingBandPosting :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    PartialDiffeomorph J 𝓘(ℝ,E4) (Y × BandOffset B.gamma) Nout ∞ := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  exact (bandToSigned 𝓘(ℝ,BoundaryCoord) B.gamma B.gamma_pos).trans
    (P037Postings.outgoingTailPosting x d n hn S anchor B hS)

theorem outgoingBandPosting_source :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    (outgoingBandPosting x d n hn S anchor B hS).source = univ := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  ext p
  change (p ∈ (bandToSigned 𝓘(ℝ,BoundaryCoord) B.gamma B.gamma_pos).source ∧
    bandToSigned 𝓘(ℝ,BoundaryCoord) B.gamma B.gamma_pos p ∈ (P037Postings.outgoingTailPosting x d n hn S anchor B hS).source) ↔ p ∈ univ
  rw [bandToSigned_source,P037Postings.outgoingTailPosting_source]
  simp

theorem outgoingBandPosting_value (p : Y × BandOffset B.gamma) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    outgoingBandPosting x d n hn S anchor B hS p = outgoingCapPoint x d n hn S anchor B p := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  change P037Postings.outgoingTailPosting x d n hn S anchor B hS
    (bandToSigned 𝓘(ℝ,BoundaryCoord) B.gamma B.gamma_pos p) = _
  rw [bandToSigned_value,P037Postings.outgoingTailPosting_value]
  rfl

def incomingBandPosting :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    PartialDiffeomorph SphereTimeModel 𝓘(ℝ,E4) (UnitS3 × BandOffset B.gamma) Nin ∞ := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  exact (bandToSigned (𝓡 3) B.gamma B.gamma_pos).trans
    (P037IncomingGeometry.shortTailPosting x d B.gamma B.gamma_pos B.gamma_lt_width.le)

theorem incomingBandPosting_source :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    (incomingBandPosting x d n hn S anchor B).source = univ := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  ext p
  change (p ∈ (bandToSigned (𝓡 3) B.gamma B.gamma_pos).source ∧
    bandToSigned (𝓡 3) B.gamma B.gamma_pos p ∈ (P037IncomingGeometry.shortTailPosting x d B.gamma B.gamma_pos B.gamma_lt_width.le).source) ↔ p ∈ univ
  rw [bandToSigned_source,P037IncomingGeometry.shortTailPosting_source]
  simp

theorem incomingBandPosting_value (p : UnitS3 × BandOffset B.gamma) :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    incomingBandPosting x d n hn S anchor B p = incomingCapPoint x d n hn S anchor B p := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  change P037IncomingGeometry.shortTailPosting x d B.gamma B.gamma_pos B.gamma_lt_width.le
    (bandToSigned (𝓡 3) B.gamma B.gamma_pos p) = _
  rw [bandToSigned_value,P037IncomingGeometry.shortTailPosting_value]
  apply congrArg (P037IncomingAuxiliary.tailPoint x d)
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    rfl

section TargetRange
variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

theorem fullSource_target (e : OpenPartialHomeomorph M N) (he : e.source = univ) :
    e.target = range e := by
  ext p
  constructor
  · intro hp;exact ⟨e.symm p,e.right_inv hp⟩
  · rintro ⟨q,rfl⟩
    exact e.map_source (by rw [he];trivial)
end TargetRange

theorem outgoingBandPosting_target :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    (outgoingBandPosting x d n hn S anchor B hS).target = OutgoingCapBand x d n hn S anchor B := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  have ht : (outgoingBandPosting x d n hn S anchor B hS).target = range (outgoingBandPosting x d n hn S anchor B hS) :=
    fullSource_target (outgoingBandPosting x d n hn S anchor B hS).toOpenPartialHomeomorph
      (outgoingBandPosting_source x d n hn S anchor B hS)
  exact ht.trans (congrArg Set.range (funext (outgoingBandPosting_value x d n hn S anchor B hS)))

theorem incomingBandPosting_target :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    (incomingBandPosting x d n hn S anchor B).target = IncomingCapBand x d n hn S anchor B := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  have ht : (incomingBandPosting x d n hn S anchor B).target = range (incomingBandPosting x d n hn S anchor B) :=
    fullSource_target (incomingBandPosting x d n hn S anchor B).toOpenPartialHomeomorph
      (incomingBandPosting_source x d n hn S anchor B)
  exact ht.trans (congrArg Set.range (funext (incomingBandPosting_value x d n hn S anchor B)))

/-- The actual outgoing cap-to-own-cylinder partial diffeomorphism. -/
def outgoingCapCylinder :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    PartialDiffeomorph 𝓘(ℝ,E4) J Nout (Y × ℝ) ∞ := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  exact (outgoingBandPosting x d n hn S anchor B hS).symm.trans
    (bandToCylinder 𝓘(ℝ,BoundaryCoord) B.gamma B.gamma_pos)

/-- The actual incoming cap-to-own-cylinder partial diffeomorphism. -/
def incomingCapCylinder :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    PartialDiffeomorph 𝓘(ℝ,E4) SphereTimeModel Nin (UnitS3 × ℝ) ∞ := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  exact (incomingBandPosting x d n hn S anchor B).symm.trans
    (bandToCylinder (𝓡 3) B.gamma B.gamma_pos)

theorem outgoingCapCylinder_source :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    (outgoingCapCylinder x d n hn S anchor B hS).source = OutgoingCapBand x d n hn S anchor B := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  ext p
  change (p ∈ (outgoingBandPosting x d n hn S anchor B hS).target ∧
    _ ∈ (bandToCylinder 𝓘(ℝ,BoundaryCoord) B.gamma B.gamma_pos).source) ↔ _
  rw [bandToCylinder_source,outgoingBandPosting_target]
  simp

theorem incomingCapCylinder_source :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    (incomingCapCylinder x d n hn S anchor B).source = IncomingCapBand x d n hn S anchor B := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  ext p
  change (p ∈ (incomingBandPosting x d n hn S anchor B).target ∧
    _ ∈ (bandToCylinder (𝓡 3) B.gamma B.gamma_pos).source) ↔ _
  rw [bandToCylinder_source,incomingBandPosting_target]
  simp

theorem outgoingCapCylinder_target :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    (outgoingCapCylinder x d n hn S anchor B hS).target =
      {p : Y × ℝ | p.2 ∈ Ioo (2+B.gamma/3) (2+2*B.gamma/3)} := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  ext p
  change (p ∈ (bandToCylinder 𝓘(ℝ,BoundaryCoord) B.gamma B.gamma_pos).target ∧
    _ ∈ (outgoingBandPosting x d n hn S anchor B hS).source) ↔ _
  rw [outgoingBandPosting_source,bandToCylinder_target]
  simp

theorem incomingCapCylinder_target :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    (incomingCapCylinder x d n hn S anchor B).target =
      {p : UnitS3 × ℝ | p.2 ∈ Ioo (2+B.gamma/3) (2+2*B.gamma/3)} := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  ext p
  change (p ∈ (bandToCylinder (𝓡 3) B.gamma B.gamma_pos).target ∧
    _ ∈ (incomingBandPosting x d n hn S anchor B).source) ↔ _
  rw [incomingBandPosting_source,bandToCylinder_target]
  simp

theorem outgoingCapCylinder_value (p : Y × BandOffset B.gamma) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    outgoingCapCylinder x d n hn S anchor B hS (outgoingCapPoint x d n hn S anchor B p) =
      (p.1,2+p.2.val) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  let e := outgoingBandPosting x d n hn S anchor B hS
  have hp : p ∈ e.source := by rw [outgoingBandPosting_source];trivial
  have he : e.symm (e p) = p := e.left_inv hp
  rw [←outgoingBandPosting_value x d n hn S anchor B hS p]
  change bandToCylinder 𝓘(ℝ,BoundaryCoord) B.gamma B.gamma_pos (e.symm (e p)) = _
  rw [he]
  rfl

theorem incomingCapCylinder_value (p : UnitS3 × BandOffset B.gamma) :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    incomingCapCylinder x d n hn S anchor B (incomingCapPoint x d n hn S anchor B p) =
      (p.1,2+p.2.val) := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  let e := incomingBandPosting x d n hn S anchor B
  have hp : p ∈ e.source := by rw [incomingBandPosting_source];trivial
  have he : e.symm (e p) = p := e.left_inv hp
  rw [←incomingBandPosting_value x d n hn S anchor B p]
  change bandToCylinder (𝓡 3) B.gamma B.gamma_pos (e.symm (e p)) = _
  rw [he]
  rfl

#print axioms outgoingBandPosting_value
#print axioms incomingBandPosting_value
#print axioms outgoingCapCylinder_source
#print axioms outgoingCapCylinder_target
#print axioms incomingCapCylinder_source
#print axioms incomingCapCylinder_target
#print axioms outgoingCapCylinder_value
#print axioms incomingCapCylinder_value
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandMaps
