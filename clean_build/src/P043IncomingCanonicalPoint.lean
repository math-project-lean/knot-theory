import P053KernelApplication
import P043SourceInverseAssembly01
import P043SourceLocalInversePrefixAssembly01


namespace P043IncomingCanonicalDiagnosticObserver
open Lean Elab Command
syntax (name := p043IncomingCanonicalObserve) "p043_incoming_canonical_observe " str command : command
@[command_elab p043IncomingCanonicalObserve]
def elabObserver : CommandElab := fun stx => do
  let label := stx[1].isStrLit?.getD "invalid_label"
  try
    elabCommand stx[2]
  finally
    let st : Lean.Elab.Command.State ← get
    let mut rows : Array Lean.Json := #[]
    let mut errors : Nat := 0
    let mut warnings : Nat := 0
    for msg in st.messages.toList do
      if msg.severity == .error then
        errors := errors + 1
        rows := rows.push (Lean.Json.mkObj [("severity", Lean.toJson "error"),
          ("text", Lean.toJson (← msg.toString))])
      else if msg.severity == .warning then
        warnings := warnings + 1
        rows := rows.push (Lean.Json.mkObj [("severity", Lean.toJson "warning"),
          ("text", Lean.toJson (← msg.toString))])
    pure ()
end P043IncomingCanonicalDiagnosticObserver

/-! CP350 boundary adjustment: original Part12 continues in its original outer scope. -/
section P043SourceLocalInverseAssemblyPart1
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

/-! Original helper P043OriginalIncomingCanonicalRead; exact post-import bytes follow. -/
section SourceAssemblyPart12

/-! Concrete incoming specialization of the actual canonical physical
SOURCE reading. The point map and its full neighborhood come from the
preserved original band coordinate, with the literal incoming n-fold
physical posting and its actual derivative. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 380000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingCanonicalRead
open KnotHolonomy.ContractRevision20261109.SourceActualCapSphereRegularity (SphereTimeModel)
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open SourceActualIncomingRadialProjection001
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply
open Geometry.GG02 Geometry.GG02.Incoming809 Incoming809 Geometry.GG02.NormalizedFamily809
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037SameWitness P037PairedNative P037OriginalSourceSections
open P037BandPoints P037FullOriginalBand P037FullOriginalCapCenters
open P026FullOriginalRead P043OriginalIncomingCylinderTensor
open P026Ordinary Geometry.P012IncomingFrame
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (w : Paired x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "L" => P043OriginalIncomingBandParameter.coordinate x d n S hn anchor w.B
p043_incoming_canonical_observe "incoming_coordinate_section_variables"
variable (b : incomingCapBall) (z0 : E4)
  (hp0 : (P043OriginalIncomingBandParameter.coordinate x d n S hn anchor w.B).symm z0∈active)
local notation "G" => P043OriginalIncomingCylinderRegular.chart L z0 hp0
local notation "P" => P043OriginalIncomingCylinderRegular.physicalPoint x d n S L z0 hp0
local notation "U" => (G).source

p043_incoming_canonical_observe "incoming_native_domain"
set_option profiler false in
theorem native_domain (z : E4) (hz : z∈(L).target) :
    z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl b))).domain := by
  have ht0 := (L).map_target hz
  have hSource := P043OriginalIncomingBandParameter.coordinate_source
    x d n S hn anchor w.B
  have ht := Eq.mp
    (congrArg (fun A : Set (UnitS3 × ℝ) => (L).symm z ∈ A) hSource) ht0
  change 2+w.B.gamma/3<((L).symm z).2 ∧ ((L).symm z).2<2+2*w.B.gamma/3 at ht
  let q : UnitS3×BandOffset w.B.gamma := (((L).symm z).1,⟨((L).symm z).2-2,by
    change w.B.gamma/3<((L).symm z).2-2 ∧ ((L).symm z).2-2<2*w.B.gamma/3
    constructor <;> linarith [ht.1,ht.2]⟩)
  have he : (q.1,2+q.2.val)=(L).symm z := by
    apply Prod.ext
    · rfl
    · change 2+(((L).symm z).2-2)=((L).symm z).2
      ring
  have hc0 := P043OriginalIncomingBandParameter.coordinate_value x d n S hn anchor w.B q
  have hc := (congrArg (fun y : UnitS3 × ℝ => L y) he).symm.trans hc0
  have hz' : z=(incomingCenter x d n hn S anchor w.B q).val := ((L).right_inv hz).symm.trans hc
  change z∈(incoming863InverseChart b).source
  rw [(incoming949_chart_exact b).1,hz']
  exact (incomingCenter x d n hn S anchor w.B q).property

p043_incoming_canonical_observe "incoming_physical_lift"
set_option profiler false in
include hp0 in
theorem physical_lift (z : E4) (hz : z∈U) :
    OriginalLift x d n S
      ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl b))).projection z) (P z) := by
  have ht0 := (L).map_target hz.1
  have hSource := P043OriginalIncomingBandParameter.coordinate_source
    x d n S hn anchor w.B
  have ht := Eq.mp
    (congrArg (fun A : Set (UnitS3 × ℝ) => (L).symm z ∈ A) hSource) ht0
  change 2+w.B.gamma/3<((L).symm z).2 ∧ ((L).symm z).2<2+2*w.B.gamma/3 at ht
  let q : UnitS3×BandOffset w.B.gamma := (((L).symm z).1,⟨((L).symm z).2-2,by
    change w.B.gamma/3<((L).symm z).2-2 ∧ ((L).symm z).2-2<2*w.B.gamma/3
    constructor <;> linarith [ht.1,ht.2]⟩)
  have he : (q.1,2+q.2.val)=(L).symm z := by
    apply Prod.ext
    · rfl
    · change 2+(((L).symm z).2-2)=((L).symm z).2
      ring
  have hg := P043OriginalIncomingCylinderRegular.chart_read L z0 hp0 z hz
  have hpoint := he.trans hg.symm
  have hproj0 := P043OriginalIncomingBandParameter.coordinate_projection
    x d n S hn anchor w.B w.Q.D7.charts.beta b q
  refine ⟨incomingRetainedPoint x d n hn S anchor w.B q,?_,?_⟩
  ·
    change openEndMap (d:=d.disk) false
      (incomingNativeSphereMap n q.1,rawTime x d n hn S anchor w.B q.2)=
      openEndMap (d:=d.disk) false
        (incomingNativeSphereMap n (G z).val.1,⟨(G z).val.2,(G z).property.2⟩)
    apply congrArg (openEndMap (d:=d.disk) false)
    apply Prod.ext
    · exact congrArg (incomingNativeSphereMap n) (congrArg Prod.fst hpoint)
    · apply Subtype.ext
      exact congrArg Prod.snd hpoint
  ·
    have hcoord := (congrArg (fun y : UnitS3×ℝ => L y) he).trans ((L).right_inv hz.1)
    exact hproj0.symm.trans
      (congrArg (fun y : E4 =>
        (normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl b))).projection y)
        hcoord)

p043_incoming_canonical_observe "incoming_physical_lift_recursive_axioms"
run_cmd do
  let axioms ← Lean.collectAxioms ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingCanonicalRead.physical_lift
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := axioms.filter (fun n => !allowed.contains n)
  pure ()
  unless forbidden.isEmpty do
    throwError "P043 original physical_lift has forbidden recursive axioms: {forbidden}"

p043_incoming_canonical_observe "incoming_abstract_original_lift_membership"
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

include b in
p043_incoming_canonical_observe "incoming_point_piece"
include hp0 in
theorem point_piece (z : E4) (hz : z∈U) :
    (P z).val∈capAttachmentOriginalPiece x d S.completion := by
  exact p043OriginalLiftMembership x d n S
    ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl b))).projection z)
    (P z) (physical_lift x d n S hn anchor w b z0 hp0 z hz)

p043_incoming_canonical_observe "incoming_point_beta"
include hp0 in
theorem point_beta (z : E4) (hz : z∈U) :
    (P z).val∈SourceTruncatedCollarGluing.cutOpen S.completion (1+w.Q.D7.charts.beta) := by
  have ht0 := (L).map_target hz.1
  have hSource := P043OriginalIncomingBandParameter.coordinate_source x d n S hn anchor w.B
  have ht := Eq.mp
    (congrArg (fun A : Set (UnitS3 × ℝ) => (L).symm z ∈ A) hSource) ht0
  change 2+w.B.gamma/3<((L).symm z).2 ∧ ((L).symm z).2<2+2*w.B.gamma/3 at ht
  change actualAttachedTime d.disk (openEndMap (d:=d.disk) false
    (incomingNativeSphereMap n (G z).val.1,⟨(G z).val.2,(G z).property.2⟩))<
      (1+w.Q.D7.charts.beta)+1
  have hClock : actualAttachedTime d.disk (openEndMap (d:=d.disk) false
      (incomingNativeSphereMap n (G z).val.1,⟨(G z).val.2,(G z).property.2⟩)) =
      (G z).val.2 :=
    actualAttachedTime_openEnd_all d.disk false
      (incomingNativeSphereMap n (G z).val.1,⟨(G z).val.2,(G z).property.2⟩)
  have hg := P043OriginalIncomingCylinderRegular.chart_read L z0 hp0 z hz
  have htime : (G z).val.2 = ((L).symm z).2 := congrArg Prod.snd hg
  have hb : w.Q.D7.charts.beta=w.B.gamma := w.Q.betaEq.trans w.beta_eq
  have hgamma : 0 < w.B.gamma := w.B.gamma_pos
  have hHeight : (G z).val.2 < (1+w.Q.D7.charts.beta)+1 := by
    linarith only [ht.2, htime, hb, hgamma]
  exact hClock.trans_lt hHeight

p043_incoming_canonical_observe "incoming_band"
include hp0 in
def band (z : E4) (hz : z∈U) : UnitS3×BandOffset w.B.gamma :=
  ((G z).val.1,⟨(G z).val.2-2,by
    have ht0 := (L).map_target hz.1
    have hSource := P043OriginalIncomingBandParameter.coordinate_source x d n S hn anchor w.B
    have ht := Eq.mp
      (congrArg (fun A : Set (UnitS3 × ℝ) => (L).symm z ∈ A) hSource) ht0
    change 2+w.B.gamma/3<((L).symm z).2 ∧ ((L).symm z).2<2+2*w.B.gamma/3 at ht
    have hg := P043OriginalIncomingCylinderRegular.chart_read L z0 hp0 z hz
    have htime : (G z).val.2 = ((L).symm z).2 := congrArg Prod.snd hg
    change w.B.gamma/3<(G z).val.2-2 ∧ (G z).val.2-2<2*w.B.gamma/3
    constructor <;> linarith only [ht.1,ht.2,htime]⟩)

p043_incoming_canonical_observe "incoming_band_point"
include hp0 in
theorem band_point (z : E4) (hz : z∈U) :
    ((band x d n S hn anchor w z0 hp0 z hz).1,
      2+(band x d n S hn anchor w z0 hp0 z hz).2.val)=(G z).val := by
  apply Prod.ext
  · rfl
  · change 2+((G z).val.2-2)=(G z).val.2
    ring

p043_incoming_canonical_observe "incoming_center_value"
include hp0 in
theorem center_value (z : E4) (hz : z∈U) :
    (incomingCenter x d n hn S anchor w.B (band x d n S hn anchor w z0 hp0 z hz)).val=z := by
  have hc := P043OriginalIncomingBandParameter.coordinate_value x d n S hn anchor w.B
    (band x d n S hn anchor w z0 hp0 z hz)
  have hband := band_point x d n S hn anchor w z0 hp0 z hz
  have hchart := P043OriginalIncomingCylinderRegular.chart_read L z0 hp0 z hz
  have hcoord :=
    (congrArg (fun y : UnitS3 × ℝ => (L) y) (hband.trans hchart)).trans ((L).right_inv hz.1)
  exact hc.symm.trans hcoord

p043_incoming_canonical_observe "incoming_collarParameter"
include hp0 in
def collarParameter (z : E4) (hz : z∈U) : IncomingPuncturedCollarParameters x d :=
  ((P043OriginalIncomingCylinderTensor.parameter (G z)).1,
    bandAttachmentTime x d n hn S anchor w.B (band x d n S hn anchor w z0 hp0 z hz).2)

p043_incoming_canonical_observe "incoming_collarParameter_cap"
include hp0 in
theorem collarParameter_cap (z : E4) (hz : z∈U) :
    (incomingAttachmentComplementPoint x d (collarParameter x d n S hn anchor w z0 hp0 z hz)).val=
      incoming863InverseChart b z := by
  calc
    (incomingAttachmentComplementPoint x d (collarParameter x d n S hn anchor w z0 hp0 z hz)).val=
        incomingCenter x d n hn S anchor w.B (band x d n S hn anchor w z0 hp0 z hz) :=
      incomingAttachmentComplementPoint_readback x d _
    _=incoming863InverseChart b z := by
      apply Subtype.ext
      rw [center_value]
      exact ((incoming949_chart_exact b).2.2 z (native_domain x d n S hn anchor w b z hz.1)).symm

#print axioms collarParameter_cap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingCanonicalRead

end
end SourceAssemblyPart12

end P043SourceLocalInverseAssemblyPart1