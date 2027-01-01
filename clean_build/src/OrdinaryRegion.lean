import TailEntry
import WeightedMass
import SevenErrors
import TwoEndTests
import ChartGradient
import NaturalLine
import CoreArrow
import CalibratedInverse
import MetricSymbol
import P043WeightedCapCylinderMatching
import P043WeightedCompactCapGeometry
import OriginalTargetTail
import RecoverAlternating
import NativePairNorm
import K036SourceInverse
import CylinderTravelEscape
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 10000

open Set Function Topology Manifold MeasureTheory

namespace Knot036.Added

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
  ASDCharacteristicNumbers ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
  SourceOpenCollarGluing SourceTruncatedCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
  SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983
  Geometry.GG02.OriginalFrame809 Geometry.GG06.Rescue809
open P026Ordinary P043RotationPhysicalCutoff GG39bOriginalNative
open KnotHolonomy.P043OriginalWeight

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

section Cover

variable (hn : 0 < n) (anchor : Circle) (w : P037SameWitness.Paired x d n S hn anchor)

local notation "beta" => w.Q.D7.charts.beta
local notation "Retained" => retainedOriginalOpen x d S.completion w.B.gamma
local notation "intoOriginal" => retainedOriginalAmbientPoint x d S.completion w.B.gamma
local notation "inc" => retainedOriginalInclusion x d S.completion w.B.gamma
local notation "Ordinary[" q "," a "]" => retained809OrdinaryNormalizedChart x d n S beta q a


private theorem ordinary_cut_time {t b g : ℝ} (ht : t < 2 + g) (hb : b = g) :
    t < (1 + b) + 1 := by
  linarith only [ht, hb]

set_option maxHeartbeats 3600000 in
theorem ordinary_cover :
    ∀ p : Retained, (intoOriginal) p ∈ S.completion.complementOpen →
      ∃ (q : capAttachmentOriginalPiece x d S.completion)
        (a : (retained949RegularChart x d n S q).domain) (z : E4),
        z ∈ (Ordinary[q,a]).domain ∧
        (ordinaryPoint x d S q a z).val = (intoOriginal) p ∧
        (Ordinary[q,a]).projection z = (inc) p := by
  let : NeZero n := ⟨hn.ne'⟩
  intro p hp
  let p₀ : Complement S.completion := ⟨(intoOriginal) p, hp⟩
  have hBeta : beta = w.B.gamma :=
    (P043RotationCompactOriginal.same_beta x d n S hn anchor w).trans w.B.same_beta
  have hTime : actualAttachedTime d.disk p₀.val < 2 + w.B.gamma := p.property
  have hCut : p₀.val ∈ cutOpen S.completion (1 + beta) := by
    change actualAttachedTime d.disk p₀.val < (1 + beta) + 1
    exact ordinary_cut_time hTime hBeta
  have hPiece : p₀.val ∈ capAttachmentOriginalPiece x d S.completion := p.val.property
  have hq := P043OrdinaryPhysicalCoverage.regular_coverage x d n S beta p₀ hPiece hCut
  let q := hq.choose
  have ha := hq.choose_spec
  let a := ha.choose
  have hex := ha.choose_spec
  let z := hex.choose
  have hz := hex.choose_spec
  have hproj := P043OrdinaryPhysicalCoverage.point_projection x d n S beta q a z hz.1
  let r := hproj.choose
  have hr := hproj.choose_spec
  have hAmbient := congrArg (fun t : Complement S.completion => t.val) hz.2
  have hRetained : r = p.val := Subtype.ext (hr.1.trans hAmbient)
  have hInclusion := congrArg (rightInclusion (actualTwoCapOverlap x d S.completion)) hRetained
  exact ⟨q, a, z, hz.1, hAmbient, hr.2.trans hInclusion⟩

end Cover

section Weight

variable [NeZero n] (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool → ℝ)

local notation "beta" => w.Q.D7.charts.beta
local notation "Ordinary[" q "," a "]" => retained809OrdinaryNormalizedChart x d n S beta q a
local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR
local notation "cut" => fC x d n S hn anchor w.B


private theorem ordinary_eval_eq {α : Type*} {f g : α} (h : f = g)
    (eval : α → ℝ) : eval f = eval g := congrArg eval h

set_option maxHeartbeats 3600000 in
theorem ordinary_weight (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain) (z : E4)
    (hz : z ∈ (Ordinary[q,a]).domain) (hf : (cut) ((Ordinary[q,a]).projection z) ≠ 0) :
    (CC).weight.val ((Ordinary[q,a]).projection z) =
      (originalBaseWeight S hphi).val (ordinaryPoint x d S q a z).val := by
  let Y := (Ordinary[q,a]).projection z
  let weightA := (originalBaseWeight S hphi).val
  have hproj := P043OrdinaryPhysicalCoverage.point_projection x d n S beta q a z hz
  let p := hproj.choose
  have hp := hproj.choose_spec
  have hCopy : Y = copy x d n S p := hp.2
  have hActive : (cut) (copy x d n S p) ≠ 0 :=
    fun hZero => hf ((congrArg (cut) hCopy).trans hZero)
  have hWeight := P043WeightedCompactOriginalRead.active_weight x d n S hn anchor w hS hphi mu p hActive
  have hChannel := P043N01CompactReceiver.channel_weight x d n S hS hAb pos anchor hn w hphi mu hR
  have hRead := ordinary_eval_eq hChannel (fun W => W.val Y)
  let weightC := (P043CompactWeight.pairedCompactWeight x d n S hn hS anchor w hphi mu).val
  k036_done hRead.trans ((congrArg weightC hCopy).trans
    (hWeight.trans (congrArg weightA hp.1)))

end Weight

#print axioms ordinary_cover
#print axioms ordinary_weight
end Knot036.Added
