import SevenErrors
import TwoEndTests
import OutgoingMassRead
import RightIntegral
import PhysicalSlots
import RetainedLift
import CapVanishing
import RetainedClosedIntegral
import OriginalSamples
import RightCapTarget
import ReverseCapBound
import CapSamples
import RankTurn
import CapTangentSquare

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 12288

open Set Function Filter Topology MeasureTheory
open scoped ContDiff Topology

namespace Knot036.Neck

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
  SourceActualTwoCapCompact001 SourceActualTwoCapShrunkCover SourceActualCapAttachment
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre Geometry.GG41Original
open GG28Construction
open P036OriginalTargetDensity P043NativeChannelCores P043OriginalProductCores P037SameWitness
open P043RotationPhysicalCutoff P053N12OriginalChannelDifferential Knot036.Atlas

attribute [local instance] originalA07Add originalA07Module

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool → ℝ)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR
local notation "closedBL" => P053N12OriginalActualDifferentials.closedLaws x d n S hS hAb pos anchor hn w hR hphi mu
local notation "F" => P043RotationCompactOriginal.linear x d n S hn anchor w hS hAb pos hR R1
local notation "F₀" => P043RotationCompactOriginalTarget.linear x d n S hS hAb anchor hn w pos hR R0 Ra R2
local notation "inc" => retainedOriginalInclusion x d S.completion w.B.gamma
local notation "f" => fC x d n S hn anchor w.B
local notation "A" => w.Q.D7.native
local notation "idx" => w.Q.D7.charts.finite.index
local notation "ch" => normalized809Family x d n S hn w.Q.D7.charts.beta
local notation "encodeAt" i => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7 i


private theorem retained_time_lt {r g : ℝ} (hr : r < 2 + 2 * g / 3) (hg : 0 < g) :
    r < 2 + g := by
  linarith only [hr, hg]

private theorem retained_cutoff_support :
    tsupport (f) ⊆ range (inc) := by
  intro p hp
  have hImage : ∃ q : capAttachmentOriginalPiece x d S.completion,
      KnotHolonomy.ContractRevision20261020.PositiveWeightSupply.actualAttachedTime d.disk q.val <
        2 + 2 * w.B.gamma / 3 ∧ GG39bOriginalNative.copy x d n S q = p := by
    k036_done f_support x d n S hn anchor w.B hp
  let q := hImage.choose
  have hq := retained_time_lt hImage.choose_spec.1 w.B.gamma_pos
  refine ⟨⟨q, hq⟩, ?_⟩
  k036_done hImage.choose_spec.2


private theorem retained_source_vanish (a : OriginalCore S 1 R1) (i : (A).Chart) (z : E4)
    (hz : z ∈ (A).domain i) (hp : (A).projection i z ∉ range (inc)) :
    (runLinear (F) a).val i =ᶠ[𝓝 z] fun _ => 0 := by
  have hOff : (A).projection i z ∉ tsupport (f) :=
    fun h => hp (retained_cutoff_support x d n S anchor hn w h)
  have hCut := notMem_tsupport_iff_eventuallyEq.mp hOff
  have hProj :=
    ((A).projection_continuous i |>.continuousAt ((A).domain_open i |>.mem_nhds hz)).tendsto
  have hCutLocal := hCut.comp_tendsto hProj
  filter_upwards [hCutLocal, ((A).domain_open i).mem_nhds hz] with y hy hyDom
  have hf : (f) ((ch ((idx) i)).projection y) = 0 := by
    k036_done hy
  apply ContinuousMultilinearMap.ext
  intro v
  let L := (encodeAt i)
  apply L.injective
  let source := P043RotationCompactOriginal.source x d n S hn anchor w hS hAb pos hR R1 a
  let uncut := P037OriginalSourceSections.canonicalOne source ((idx) i) y
  have hScaled : (f) ((ch ((idx) i)).projection y) • uncut = (0 : E4 →L[ℝ] AdjointModel) := by
    have hScale := congrArg (fun r : ℝ => r • uncut) hf
    k036_done hScale.trans (zero_smul ℝ uncut)
  have hOne : P043RotationCompactOriginal.one x d n S hn anchor w hS hAb pos hR R1 a
      ((idx) i) y = 0 := by
    k036_done hScaled
  have hZero := congrArg (fun m : E4 →L[ℝ] AdjointModel => m (v 0)) hOne
  have hZeroEval : (0 : E4 →L[ℝ] AdjointModel) (v 0) = (0 : AdjointModel) := rfl
  have hRead := P043RotationCompactOriginal.core_read x d n S hn anchor w hS hAb pos hR
    R1 a i y hyDom v
  k036_done hRead.trans (hZero.trans (hZeroEval.trans (map_zero L).symm))


private theorem retained_target_vanish (t : Analytic.A07.targetCore S hS R0 Ra)
    (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i)
    (hCut : (f) ((A).projection i z) = 0) :
    Knot036.Cutoff.observe (CC) i z (runLinear (F₀) t) = 0 := by
  let b := P043RotationCompactOriginalTarget.core x d n S hS hAb anchor hn w pos hR
    R0 Ra R2 t.1 t.2
  have hz' : z ∈ (ch ((idx) i)).domain := by k036_done hz
  have hCut' : (f) ((ch ((idx) i)).projection z) = 0 := by k036_done hCut
  have hValues (v : Fin 2 → E4) :
      ((encodeAt i) (b.1.val i z Fin.elim0), (encodeAt i) (b.2.val.val i z v)) =
        (0 : AdjointModel × AdjointModel) := by
    have hSelected := Knot036.SelectedOutput.on_selected x d n S hS hAb anchor hn w pos hR b i z hz v
    have hOff := Knot036.SelectedOutput.original_off x d n S hS hAb anchor hn w pos hR
      R0 Ra R2 t.1 t.2 ((idx) i) z hz' hCut' v
    k036_done hSelected.symm.trans hOff
  have hScalar : b.1.val i z Fin.elim0 = 0 := by
    have hValue := congrArg (fun q : AdjointModel × AdjointModel => q.1) (hValues (fun _ => 0))
    exact (encodeAt i).injective (hValue.trans (map_zero (encodeAt i)).symm)
  have hTwo : b.2.val.val i z = 0 := by
    apply ContinuousAlternatingMap.ext
    intro v
    have hValue := congrArg (fun q : AdjointModel × AdjointModel => q.2) (hValues v)
    exact (encodeAt i).injective (hValue.trans (map_zero (encodeAt i)).symm)
  have hPair : (b.1.val i z Fin.elim0, b.2.val.val i z) = (0, 0) := Prod.ext hScalar hTwo
  k036_done hPair


theorem retained_closed_outside (a : OriginalCore S 1 R1) (t : Analytic.A07.targetCore S hS R0 Ra) :
    ∀ p ∉ range (inc),
      P043ChannelMeasureTransport.targetEnergy (CC) 0
        (nativeCore (CC) (closedBL) (runLinear (F) a) -
          (show (CC).TargetCore from runLinear (F₀) t)) p = 0 := by
  let s : (CC).SourceCore := runLinear (F) a
  let b : (CC).TargetCore := runLinear (F₀) t
  let E := P043ChannelMeasureTransport.targetEnergy (CC) 0 (nativeCore (CC) (closedBL) s - b)
  intro p hp
  have hCover := (A).covers p
  let i := hCover.choose
  have hPoint := hCover.choose_spec
  let z := hPoint.choose
  have hz := hPoint.choose_spec.1
  have hAt := hPoint.choose_spec.2
  have hOutside : (A).projection i z ∉ range (inc) := by
    intro h
    exact hp (Eq.mp (congrArg (fun r => r ∈ range (inc)) hAt) h)
  have hs := retained_source_vanish x d n S hS hAb pos anchor hn w hR R1 a i z hz hOutside
  have hf : (f) ((A).projection i z) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hOutside (retained_cutoff_support x d n S anchor hn w h))
  have ht := retained_target_vanish x d n S hS hAb pos anchor hn w hR hphi mu R0 Ra R2 t i z hz hf
  have hZeroAt : E ((A).projection i z) = 0 := by
    k036_bind (Knot036.Cutoff.native_vanish (CC)) from_slots [closedBL, i, z, s, b, hz, hs, ht]
  k036_done (congrArg E hAt).symm.trans hZeroAt

#print axioms retained_closed_outside

end Knot036.Neck
end
