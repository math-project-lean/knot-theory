import K036ExplicitApplication
import RetainedClosedOutside
import CapSelectedZero
import PhysicalSeven
import PhysicalBoth
import OrdinarySymbol
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 12288
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 420000
set_option linter.unusedSectionVars false
namespace Knot036.Neck
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.P043OriginalWeight
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure
open ActualReferencePairClosure ActualReferencePairFredholm
open P036OriginalTargetDensity P043OriginalProductCores
attribute [local instance] originalA07Add originalA07Module

open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037SameWitness P043NativeChannelCores P053N12OriginalCoreDefect
open Excision Excision.Piece
attribute [local instance] originalSourceAdd originalSourceModule originalTargetAdd originalTargetModule
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (D26 : GG26Data x d S hS hAb anchor)
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True))
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
  (hD : actualGraphRealizes S 0 D0)

local notation "rate" => effectiveRate (reducible:=fun _ => True) (delta:=S.delta)
local notation "μ₀" => (fun side : Bool => -rate side)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "Cap" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=fun _ => True) (mu:=μ₀)
local notation "C" => P043N01ActualChannels.compact (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w)
  (hphi:=hphi) (mu:=μ₀) (pos:=pos) (hReduction:=hR)
local notation "D" => P043N01ActualChannels.cylinders (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (hphi:=hphi) (mu:=μ₀)
local notation "capBL" => P053N12OriginalActualDifferentials.capLaws
  x d n S hS hAb anchor hn w D26 (reducible := fun _ => True) μ₀
local notation "closedBL" => P053N12OriginalActualDifferentials.closedLaws
  x d n S hS hAb pos anchor hn w hR hphi μ₀
local notation "cylBL" => P053N12OriginalActualDifferentials.cylinderLaws
  x d n S hS hAb anchor hn w D26 hphi μ₀
local notation "A" => Retained.piece x d n S hS hphi R0 R1 Ra R2 D0 hD
local notation "B" => NativeGraph.piece C closedBL
local notation "Cyl" => (fun s : Bool => NativeGraph.piece (D s) (cylBL s))
local notation "Q" => assemble (B) (Cyl)

open P043OriginalProductOrders
attribute [local instance] zeroGroup minusGroup



open Function

local notation "F₀" => P043RotationCompactOriginalTarget.linear x d n S hS hAb anchor hn w pos hR R0 Ra R2

open Knot036.Atlas
local notation "F" => P043RotationCompactOriginal.linear x d n S hn anchor w hS hAb pos hR R1
local notation "mA" => retainedMass x d n S hS anchor hn w R1


open Knot036.Cutoff Knot036.Added
open Geometry.GG02.Reentry983 Geometry.GG02.OriginalFrame809 Geometry.GG06.Rescue809
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109.SourceCapBranchedCarrier
open Set
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapShrunkCover
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open P043RotationPhysicalCutoff P043ChannelMeasureTransport P053N12OriginalChannelDifferential
local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi μ₀ hR
local notation "op" => KnotHolonomy.P036OriginalDifferentialCore.operatorCore S hS R0 R1 R2 Ra (originalBaseWeight S hphi)
local notation "U" => retainedOriginalOpen x d S.completion w.B.gamma
local notation "inc" => retainedOriginalInclusion x d S.completion w.B.gamma
local notation "pA" => retainedOriginalAmbientPoint x d S.completion w.B.gamma
local notation "EA" => P043OriginalEnergyReadback.energy S hS R1 0
local notation "f" => fC x d n S hn anchor w.B
local notation "k" => fA x d n S hn anchor w.B

private theorem retained_close_compare {x y u t v w c : ℝ}
    (h : x ≤ c * (u * v)) (hxy : x = y) (hut : u = t) (hvw : v = w) :
    y ≤ c * (t * w) := by rw [← hxy,← hut,← hvw]; exact h

theorem retained_closed_gap :
    GapBound (A) (B) (runLinear (F)) (runLinear (F₀)) (mA) := by
  refine Exists.elim (closed_controls x d n S hS hAb pos anchor hn w hR hphi).1 ?_
  intro c hcontrol
  have hc := hcontrol.1
  have hp := hcontrol.2
  refine ⟨c,hc,?_⟩
  intro s
  let u : Analytic.A07.targetCore S hS R0 Ra := k036_call (runLinear (op)) [s]
  let t : (CC).TargetCore :=
    nativeCore (CC) (closedBL) (k036_call (runLinear (F)) [s]) - (show (CC).TargetCore from k036_call (runLinear (F₀)) [u])
  let E := targetEnergy (CC) 0 t
  have hzero := k036_call (retained_closed_outside x d n S hS hAb pos anchor hn w hR hphi μ₀ R1 R0 Ra R2)
    [s,u]
  have hbound : ∀ p : U, pA p ∈ S.completion.complementOpen →
      E (inc p) ≤ c * (k (pA p) * EA s (pA p)) := by
    intro p hp'
    have hcover := k036_call (ordinary_cover x d n S hn anchor w) [p,hp']
    refine Exists.elim hcover ?_
    intro q hq
    refine Exists.elim hq ?_
    intro a ha
    refine Exists.elim ha ?_
    intro z hz'
    have hz := hz'.1
    have h₁ := hz'.2.1
    have h₂ := hz'.2.2
    let b := (P026Ordinary.ordinaryPoint x d S q a z).val
    let y := (retained809OrdinaryNormalizedChart x d n S w.Q.D7.charts.beta q a).projection z
    have hs := k036_call (ordinary_symbol x d n S hS hAb pos anchor hn w hR R1 R0 Ra R2 hphi)
      [s,q,a,μ₀,closedBL,z,hz]
    have h : E y ≤ c * (f y * EA s b) := by
      k036_bind (hp) from_slots [t,y,EA s b,hs]
    have ht := (congrArg (f) h₂).trans (original_f_read x d n S hn anchor w.B p.val).symm
    k036_bind (@retained_close_compare) from_slots
      [E y,E (inc p),f y,k (pA p),EA s b,EA s (pA p),c,h,congrArg E h₂,ht,congrArg ((EA) s) h₁]
  k036_bind (retained_closed_integral_regular x d n S hS hAb pos anchor hn w hR hphi μ₀ R1)
    from_slots [s,t,c,hc,hzero,hbound]

#print axioms retained_closed_gap
end Knot036.Neck
end
