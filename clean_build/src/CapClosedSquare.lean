import ClosedCapSquare

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 9600

open Set Function Topology Manifold
open scoped Manifold ContDiff

namespace Knot036.SelectedOutput

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing (leftInclusion)
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open SourceActualIncomingUnknotCollar001 SourceCapBranchedCarrier SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.Incoming809 Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809
open Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
  (incoming949Chart incoming949_chart_exact)
open P037OriginalSourceSections P037OriginalFlat P037IncomingAuxiliary P037IncomingGeometry
open P037IncomingShort P037NativeAtlas P037OutgoingOriginalCap P037SameWitness
open P043RotationPhysicalCutoff P043RotationNativeCoordinates P043RotationNativeLocalField
open P043NativeEnergyIntegration

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
  [NeZero n] (D26 : GG26Data x d S hS hAb anchor)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : NormedAddCommGroup (InitialFibre x d S hS hAb anchor) :=
  P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ (InitialFibre x d S hS hAb anchor) :=
  P043InitialFibreInstances.inner x d S hS hAb anchor

local notation "gClosed" => gC x d n S hn anchor w.B
local notation "frame" => initialFrame S hS hAb anchor

private theorem weight_twice {A : Type*} [AddCommGroup A] [Module ℝ A]
    (c : ℝ) (d : A) {a b : A} (h₁ : a = c • b) (h₂ : b = c • d) : a = c ^ 2 • d := by
  rw [h₁, h₂, pow_two, mul_smul]

private theorem move_square {P A : Type*} [SMul ℝ A]
    (f g : P → A) (c : P → ℝ) {p q : P} (hp : p = q)
    (h : f p = c p ^ 2 • g p) : f q = c q ^ 2 • g q := by
  cases hp
  exact h

private theorem empty_square {A : Type*} [SMul ℝ A]
    (f g : (Fin 0 → E4) → A) (c : ℝ) (v : Fin 0 → E4)
    (h : f Fin.elim0 = c ^ 2 • g Fin.elim0) : f v = c ^ 2 • g v :=
  move_square f g (fun _ => c) (Subsingleton.elim Fin.elim0 v) h

private theorem zero_square {A : Type*} [AddCommGroup A] [Module ℝ A]
    (b : A) {a : A} {c : ℝ} (ha : a = 0) (hc : c = 0) : a = c ^ 2 • b := by
  rw [ha, hc, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_smul]

private theorem zero_square_apply {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {r : ℕ} {f : ContinuousMultilinearMap ℝ (fun _ : Fin r => E4) A}
    (b : A) (v : Fin r → E4) {c : ℝ} (hf : f = 0) (hc : c = 0) :
    f v = c ^ 2 • b := by
  exact zero_square b (by rw [hf, ContinuousMultilinearMap.zero_apply]) hc

private theorem unframe_weight {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (F : A ≃ₗᵢ[ℝ] B) {a b : B} {c : ℝ} (h : F.symm a = c • F.symm b) :
    a = c • b := F.symm.injective (h.trans (map_smul F.symm c b).symm)

variable (di do₀ : ℝ)
  (nI : (P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26 di (-di)).TargetCore)
  (nO : (P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 do₀ (-do₀)).TargetCore)

local notation "Qi" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26 di (-di)
local notation "Qo" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 do₀ (-do₀)
local notation "closedCore" => P043RotationCompactCapsTarget.core x d n S hS hAb anchor hn w pos hR
  D26 di (-di) do₀ (-do₀) nI nO
local notation "returnedI" => leftTarget x d n S hS hAb anchor hn w pos hR closedCore D26 di
local notation "returnedO" => rightTarget x d n S hS hAb anchor hn w pos hR closedCore D26 do₀
local notation "v₀" => scalarData x d n S hS hAb anchor hn w pos hR closedCore
local notation "v₂" => twoData x d n S hS hAb anchor hn w pos hR closedCore

section Incoming

local notation "iCS" => P037IncomingShort.chartedSpace x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "radial" => radialDiffeomorph x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "iWeight" => fun z : E4 => P043RotationIncomingCapCutoff.g x d n S hn anchor w.B ((radial).symm z)
local notation "iChart" => incoming949Chart x d n S hn leftCenter
local notation "iSample" => sampleI x d n S hS hAb anchor hn w D26 di (-di)

private theorem incoming_weight_zero (z : E4)
    (hz : z ∉ (incoming949Chart x d n S hn leftCenter).domain) :
    letI := P037IncomingShort.chartedSpace x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
    iWeight z = 0 := by
  letI := iCS
  apply P043RotationCapCutoffZeros.incoming_outside x d n S hn anchor w.B
  rintro ⟨b, hb⟩
  have hCap : (radial) (capPoint x d b) = b.val :=
    radialDiffeomorph_cap x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le b
  have hb' : b.val = z :=
    hCap.symm.trans ((congrArg radial hb).trans ((radial).apply_symm_apply z))
  have hbmem : z ∈ (incomingCapBall : Set E4) :=
    Eq.mp (congrArg (fun y : E4 => y ∈ (incomingCapBall : Set E4)) hb') b.property
  apply hz
  change z ∈ (incoming863InverseChart leftCenter).source
  exact Eq.mpr (congrArg (fun A : Set E4 => z ∈ A) (incoming949_chart_exact leftCenter).1) hbmem

private theorem incoming_samples_square (z : E4)
    (hz : z ∈ (incoming949Chart x d n S hn leftCenter).domain) (v : Fin 2 → E4) :
    letI := P037IncomingShort.chartedSpace x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
    iSample returnedI z v = (iWeight z) ^ 2 • iSample nI z v := by
  letI := iCS
  let c₀ := gClosed ((iChart).projection z)
  have h₁ := left_sample x d n S hS hAb anchor hn w pos hR D26 di closedCore leftCenter z hz v
  have h₂ := caps_sampleI x d n S hS hAb anchor hn w pos hR D26 di (-di) do₀ (-do₀)
    nI nO leftCenter z hz v
  have hPair : iSample returnedI z v = c₀ ^ 2 • iSample nI z v := by
    p053_kernel_application (weight_twice (A := AdjointModel × AdjointModel) c₀ (iSample nI z v) h₁) [h₂]
  have hg := P043RotationIncomingMixed.cap_g_read x d n S anchor hn w leftCenter z hz
  p053_kernel_application (hPair.trans (congrArg (fun c : ℝ => c ^ 2 • iSample nI z v) hg.symm)) []

theorem incoming_cap_square_zero (z : E4) (v : Fin 0 → E4) :
    letI := P037IncomingShort.chartedSpace x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
    (returnedI).1.val () z v = (iWeight z) ^ 2 • nI.1.val () z v := by
  letI := iCS
  by_cases hz : z ∈ (iChart).domain
  · have h := incoming_samples_square x d n S hS hAb anchor hn w pos hR D26 di do₀ nI nO z hz
      (fun _ => 0)
    have h₀ : (frame).symm ((returnedI).1.val () z Fin.elim0) =
        (iWeight z) ^ 2 • (frame).symm (nI.1.val () z Fin.elim0) := by
      p053_kernel_application (congrArg Prod.fst h) []
    have hBase := unframe_weight frame h₀
    p053_kernel_application (empty_square (fun y => (returnedI).1.val () z y)
      (fun y => nI.1.val () z y) (iWeight z) v) [hBase]
  · have hRead := (leftTarget_read x d n S hS hAb anchor hn w pos hR closedCore D26 di).1
    have hValue := left_zero x d n S hS hAb anchor hn w pos hR D26 v₀ leftCenter z hz
    have hZero : (returnedI).1.val () z = 0 := by
      p053_kernel_application ((congrArg (fun t : P043RotationIncomingEnergy.QuotientCore x d n S hS hAb anchor D26 0 =>
        t.val () z) hRead).trans hValue) []
    p053_kernel_application (zero_square_apply (nI.1.val () z v) v hZero
      (incoming_weight_zero x d n S anchor hn w z hz)) []

theorem incoming_cap_square_two (z : E4) (v : Fin 2 → E4) :
    letI := P037IncomingShort.chartedSpace x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
    (targetTwo (Qi) (returnedI).2).val () z v = (iWeight z) ^ 2 • (targetTwo (Qi) nI.2).val () z v := by
  letI := iCS
  by_cases hz : z ∈ (iChart).domain
  · have h := incoming_samples_square x d n S hS hAb anchor hn w pos hR D26 di do₀ nI nO z hz v
    have h₂ : (frame).symm ((targetTwo (Qi) (returnedI).2).val () z v) =
        (iWeight z) ^ 2 • (frame).symm ((targetTwo (Qi) nI.2).val () z v) := by
      p053_kernel_application (congrArg Prod.snd h) []
    p053_kernel_application (unframe_weight frame h₂) []
  · have hRead := (leftTarget_read x d n S hS hAb anchor hn w pos hR closedCore D26 di).2
    have hValue := left_zero x d n S hS hAb anchor hn w pos hR D26 v₂ leftCenter z hz
    have hZero : (targetTwo (Qi) (returnedI).2).val () z = 0 := by
      p053_kernel_application ((congrArg (fun t : P043RotationIncomingEnergy.QuotientCore x d n S hS hAb anchor D26 2 =>
        t.val () z) hRead).trans hValue) []
    p053_kernel_application (zero_square_apply ((targetTwo (Qi) nI.2).val () z v) v hZero
      (incoming_weight_zero x d n S anchor hn w z hz)) []

end Incoming

section Outgoing

local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space (CapFilledCarrier x d n) := capFilled_t2Space x d n
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : IsManifold (modelWithCornersEuclideanHalfSpace 4) ∞ (CapFilledCarrier x d n) :=
  capFilledIsManifold x d n (NeZero.pos n)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)

local notation "oCharts" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "oCover" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "oParam" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local notation "oChart" => outgoing809NormalizedChart x d n S hn
local notation "oWeight" => P043RotationOutgoingCapCutoff.g x d n S hn anchor w.B hS
local notation "oLeft" => leftInclusion (outgoingActualNativeOverlap x d n hn)
local notation "oOld" => P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26
local notation "oTan" => tangent x d S hS hAb anchor (𝓡 4) oCharts oCover
local notation "oLocal" => localField x d S hS hAb anchor (𝓡 4) oCharts oCover
local notation "oSample" => sampleO x d n S hS hAb anchor hn w D26 do₀ (-do₀)

private theorem outgoing_square_extension {r : ℕ}
    (t s : P043CoreCapCylinderOutgoing.CapCore x d n S hn hS hAb anchor w.B r)
    (hOn : letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
      ∀ (a : actual962FullPiece x d n) (z : E4),
      z ∈ (outgoing809NormalizedChart x d n S hn a).domain → ∀ v : Fin r → E4,
        oLocal t (oParam a) z v = gClosed ((oChart a).projection z) ^ 2 • oLocal s (oParam a) z v)
    (hOff : letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
      ∀ (p : ActualOutgoingAuxiliaryNativeCap x d n hn), p ∉ range oLeft →
        ∀ v : Fin r → E4, oTan t p v = 0)
    (p : ActualOutgoingAuxiliaryNativeCap x d n hn) (v : Fin r → E4) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
    oTan t p v = oWeight p ^ 2 • oTan s p v := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
  by_cases hp : p ∈ range oLeft
  · have hc := P043RotationOutgoingMixed.parameter_cover x d n S hS anchor hn w p hp
    let a := hc.choose
    let z := hc.choose_spec.choose
    have hz : z ∈ (outgoing809NormalizedChart x d n S hn a).domain :=
      hc.choose_spec.choose_spec.1
    let A := oParam a
    have ha : A z = p := hc.choose_spec.choose_spec.2
    let slots : Fin r → E4 := fun k => mfderiv (𝓡 4) (𝓡 4) A.symm (A z) (v k)
    have hs := P043RotationOutgoingCapParameter.parameter_source x d n hn S anchor w.B hS a z hz
    have hPoint : A.symm (A z) = z := A.left_inv hs
    have hT := tangent_of_localField x d S hS hAb anchor (𝓡 4) oCharts oCover t A
      (A z) (A.map_source hs) v
    have hS' := tangent_of_localField x d S hS hAb anchor (𝓡 4) oCharts oCover s A
      (A z) (A.map_source hs) v
    have hTpoint := congrArg (fun y : E4 => oLocal t A y slots) hPoint
    have hSpoint := congrArg (fun y : E4 => oLocal s A y slots) hPoint
    have hLocal := hOn a z hz slots
    have hCut := P043RotationOutgoingMixed.cap_g_read x d n S hS anchor hn w a z hz
    have hScale := congrArg₂ (fun c : ℝ => fun u : InitialFibre x d S hS hAb anchor => c ^ 2 • u)
      hCut.symm (hSpoint.symm.trans hS'.symm)
    have hAt := hT.trans (hTpoint.trans (hLocal.trans hScale))
    p053_kernel_application (move_square (fun q => oTan t q v)
      (fun q => oTan s q v) (oWeight) ha) [hAt]
  · p053_kernel_application (zero_square (oTan s p v) (hOff p hp v)
      (P043RotationCapCutoffZeros.outgoing_outside x d n S hn anchor w.B hS p hp)) []

private theorem outgoing_samples_square (a : actual962FullPiece x d n) (z : E4)
    (hz : z ∈ (outgoing809NormalizedChart x d n S hn a).domain) (v : Fin 2 → E4) :
    oSample returnedO a z v = gClosed ((oChart a).projection z) ^ 2 • oSample nO a z v := by
  let c₀ := gClosed ((oChart a).projection z)
  have h₁ := right_sample x d n S hS hAb anchor hn w pos hR D26 do₀ closedCore a z hz v
  have h₂ := caps_sampleO x d n S hS hAb anchor hn w pos hR D26 di (-di) do₀ (-do₀)
    nI nO a z hz v
  p053_kernel_application (weight_twice (A := AdjointModel × AdjointModel) c₀ (oSample nO a z v) h₁) [h₂]

theorem outgoing_cap_square_zero (p : ActualOutgoingAuxiliaryNativeCap x d n hn) (v : Fin 0 → E4) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
    oTan (oOld (returnedO).1) p v = oWeight p ^ 2 • oTan (oOld nO.1) p v := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
  let t := oOld (returnedO).1
  let s := oOld nO.1
  have hOn (a : actual962FullPiece x d n) (z : E4)
      (hz : z ∈ (outgoing809NormalizedChart x d n S hn a).domain) (u : Fin 0 → E4) :
      oLocal t (oParam a) z u = gClosed ((oChart a).projection z) ^ 2 • oLocal s (oParam a) z u := by
    have h := outgoing_samples_square x d n S hS hAb anchor hn w pos hR D26 di do₀ nI nO a z hz
      (fun _ => 0)
    have h₀ : (frame).symm (oLocal t (oParam a) z Fin.elim0) =
        gClosed ((oChart a).projection z) ^ 2 • (frame).symm (oLocal s (oParam a) z Fin.elim0) := by
      p053_kernel_application (congrArg Prod.fst h) []
    have hBase := unframe_weight frame h₀
    p053_kernel_application (empty_square (fun y => oLocal t (oParam a) z y)
      (fun y => oLocal s (oParam a) z y) (gClosed ((oChart a).projection z)) u) [hBase]
  have hOff (q : ActualOutgoingAuxiliaryNativeCap x d n hn) (hq : q ∉ range oLeft)
      (u : Fin 0 → E4) : oTan t q u = 0 := by
    have h := (rightTarget_read x d n S hS hAb anchor hn w pos hR closedCore D26 do₀).1
    have hValue := congrArg (fun T => oTan T q u) h
    have hZero := capOld_zero x d n S hS hAb anchor hn w pos hR v₀ q hq u
    p053_kernel_application (hValue.trans hZero) []
  p053_kernel_application (outgoing_square_extension x d n S hS hAb anchor hn w t s) [hOn, hOff, p, v]

theorem outgoing_cap_square_two (p : ActualOutgoingAuxiliaryNativeCap x d n hn) (v : Fin 2 → E4) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
    oTan (oOld (targetTwo (Qo) (returnedO).2)) p v =
      oWeight p ^ 2 • oTan (oOld (targetTwo (Qo) nO.2)) p v := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
  let t := oOld (targetTwo (Qo) (returnedO).2)
  let s := oOld (targetTwo (Qo) nO.2)
  have hOn (a : actual962FullPiece x d n) (z : E4)
      (hz : z ∈ (outgoing809NormalizedChart x d n S hn a).domain) (u : Fin 2 → E4) :
      oLocal t (oParam a) z u = gClosed ((oChart a).projection z) ^ 2 • oLocal s (oParam a) z u := by
    have h := outgoing_samples_square x d n S hS hAb anchor hn w pos hR D26 di do₀ nI nO a z hz u
    have h₂ : (frame).symm (oLocal t (oParam a) z u) =
        gClosed ((oChart a).projection z) ^ 2 • (frame).symm (oLocal s (oParam a) z u) := by
      p053_kernel_application (congrArg Prod.snd h) []
    p053_kernel_application (unframe_weight frame h₂) []
  have hOff (q : ActualOutgoingAuxiliaryNativeCap x d n hn) (hq : q ∉ range oLeft)
      (u : Fin 2 → E4) : oTan t q u = 0 := by
    have h := (rightTarget_read x d n S hS hAb anchor hn w pos hR closedCore D26 do₀).2
    have hValue := congrArg (fun T => oTan T q u) h
    have hZero := capOld_zero x d n S hS hAb anchor hn w pos hR v₂ q hq u
    p053_kernel_application (hValue.trans hZero) []
  p053_kernel_application (outgoing_square_extension x d n S hS hAb anchor hn w t s) [hOn, hOff, p, v]

end Outgoing

#print axioms incoming_cap_square_zero
#print axioms incoming_cap_square_two
#print axioms outgoing_cap_square_zero
#print axioms outgoing_cap_square_two

end Knot036.SelectedOutput

end
