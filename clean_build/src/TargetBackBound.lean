import LeftBackEnergy
import RetainedBackEnergy
import ReverseCapBound
import OutgoingBackEnergy
import RightBackEnergy
import PhysicalTargetBack
import IncomingBackEnergy
import PhysicalEscapes
import PhysicalUpper

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 12288
set_option linter.unusedSectionVars false

namespace Knot036.Neck

open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
  SourceActualIncomingUnknotCollar001 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261030
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalTargetSpace KnotHolonomy.P036OriginalGlobalNormalization
open KnotHolonomy.P043OriginalWeight
open ActualRegularBackgroundDifference ActualOriginalLowerClosure
open ActualReferencePairClosure ActualReferencePairFredholm
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037SameWitness P036OriginalTargetDensity P043OriginalProductCores
open P043NativeChannelCores P043OriginalProductOrders P043GlobalProductBound
open P053N12OriginalCoreDefect Excision Excision.Piece

attribute [local instance] originalA07Add originalA07Module originalSourceAdd originalSourceModule
  originalTargetAdd originalTargetModule NativeSobolevCompletion.completedCoreNormedGroup

private theorem positive_pair (H : OriginalNativeAnalyticChannel) (m : ℕ)
    (u x y : H.TargetCore) (a b : ℝ)
    (he : u = x + y) (hx : ‖H.targetInsertion m x‖ ≤ a) (hy : ‖H.targetInsertion m y‖ ≤ b) :
    ‖H.targetInsertion m u‖ ≤ a + b := by
  have heq : H.targetInsertion m u = H.targetInsertion m x + H.targetInsertion m y := by
    exact (congrArg (H.targetInsertion m) he).trans ((targetInsertionLinear H m).map_add x y)
  exact (congrArg (fun v => ‖v‖) heq).trans_le ((norm_add_le _ _).trans (add_le_add hx hy))

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (D26 : GG26Data x d S hS hAb anchor)
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True))
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)

local notation "rate" => effectiveRate (reducible := fun _ => True) (delta := S.delta)
local notation "μ₀" => (fun side : Bool => -rate side)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

local notation "Cap" => P043N01ActualChannels.caps (x := x) (d := d) (n := n) (S := S)
  (hn := hn) (hS := hS) (hAb := hAb) (anchor := anchor) (w := w) (D26 := D26)
  (reducible := fun _ => True) (mu := μ₀)
local notation "C" => P043N01ActualChannels.compact (x := x) (d := d) (n := n) (S := S)
  (hn := hn) (hS := hS) (hAb := hAb) (anchor := anchor) (w := w)
  (hphi := hphi) (mu := μ₀) (pos := pos) (hReduction := hR)
local notation "D" => P043N01ActualChannels.cylinders (x := x) (d := d) (n := n) (S := S)
  (hn := hn) (hS := hS) (hAb := hAb) (anchor := anchor) (w := w) (D26 := D26)
  (hphi := hphi) (mu := μ₀)
local notation "WBack" => targetBack x d n S hS hAb pos anchor hn w hR tau D26 hphi R0 Ra R2
local notation "Hodge" => KnotHolonomy.P036OriginalNativeHodgeData.hodge S hS
local notation "OrigIns" => completionInsertion S hS 0 R0 Ra R2 (Hodge)

local instance targetBackTargetGroup :
    NormedAddCommGroup (targetSobolev S hS 0 R0 Ra R2 (Hodge)) :=
  NativeSobolevCompletion.completedCoreNormedGroup (targetForm S hS 0 R0 Ra R2 (Hodge))

local instance targetBackTargetSpace :
    NormedSpace ℝ (targetSobolev S hS 0 R0 Ra R2 (Hodge)) :=
  NativeSobolevCompletion.completedCoreNormedSpace (targetForm S hS 0 R0 Ra R2 (Hodge))


private theorem triple_eq {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    (j : E → F) (hj : ∀ a b, j (a+b) = j a+j b)
    (u x y z : E) (he : u = x-y-z) : j u = j x - j y - j z := by
  apply eq_sub_iff_add_eq.mpr
  apply eq_sub_iff_add_eq.mpr
  rw [← hj,← hj,he,sub_add_cancel,sub_add_cancel]

private theorem retained_triple
    (u x y z : OriginalActualQuotients.targetCore S R0 Ra (Hodge)) (a b c : ℝ)
    (he : u = x - y - z)
    (hx : ‖(OrigIns) x‖ ≤ a) (hy : ‖(OrigIns) y‖ ≤ b) (hz : ‖(OrigIns) z‖ ≤ c) :
    ‖(OrigIns) u‖ ≤ a + b + c := by
  have heq : (OrigIns) u = (OrigIns) x - (OrigIns) y - (OrigIns) z := by
    k036_bind (triple_eq (E := OriginalActualQuotients.targetCore S R0 Ra (Hodge))
      (F := targetSobolev S hS 0 R0 Ra R2 (Hodge))) from_slots
      [(fun t : OriginalActualQuotients.targetCore S R0 Ra (Hodge) => (OrigIns) t),
       (OrigIns).map_add',u,x,y,z,he]
  exact (congrArg (fun v => ‖v‖) heq).trans_le
    ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hx hy)) hz))


private theorem targetBack_input_components (s : PlusTargetCore (C) (D)) :
    ‖(C).targetInsertion 0 s.1‖ ≤ ‖plusTargetInsertion 0 (C) (D) s‖ ∧
    ‖(D false).targetInsertion 0 (s.2 false)‖ ≤ ‖plusTargetInsertion 0 (C) (D) s‖ ∧
    ‖(D true).targetInsertion 0 (s.2 true)‖ ≤ ‖plusTargetInsertion 0 (C) (D) s‖ := by
  let a := (C).targetInsertion 0 s.1
  let b := fun side => (D side).targetInsertion 0 (s.2 side)
  refine ⟨?_, ?_, ?_⟩
  · k036_done tuple_fst_le a b
  · k036_done tuple_side_le a b false
  · k036_done tuple_side_le a b true


private theorem targetBackInsertion_bound :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ s : PlusTargetCore (C) (D),
      ‖targetInsertionAt S hS (Cap) 0 R0 Ra R2 ((WBack) s)‖ ≤
        c * ‖plusTargetInsertion 0 (C) (D) s‖ := by
  have exa := k036_call (SelectedOutput.retained_bound x d n S hS hAb anchor hn w pos hR hphi)
    [(μ₀), R0, Ra, R2]
  let a : ℝ := exa.choose
  have ha : 0 ≤ a := exa.choose_spec.1
  have hMain := exa.choose_spec.2
  have exi := Atlas.Incoming.retained_bound x d n hn S hS hAb anchor D26 pos w R0 Ra R2 (rate false) hR tau
  let i : ℝ := exi.choose
  have hi : 0 ≤ i := exi.choose_spec.1
  have hFromIncoming := exi.choose_spec.2
  have exo := Atlas.Outgoing.retained_bound x d n hn S hS hAb anchor D26 pos w R0 Ra R2 (rate true)
  let o : ℝ := exo.choose
  have ho : 0 ≤ o := exo.choose_spec.1
  have hFromOutgoing := exo.choose_spec.2
  have exb := k036_call (SelectedOutput.left_bound x d n S hS hAb anchor hn w pos hR D26)
    [hphi]
  let b : ℝ := exb.choose
  have hb : 0 ≤ b := exb.choose_spec.1
  have hLeft := exb.choose_spec.2
  have exc := k036_call (SelectedOutput.right_bound x d n S hS hAb anchor hn w pos hR D26)
    [hphi]
  let c : ℝ := exc.choose
  have hc : 0 ≤ c := exc.choose_spec.1
  have hRight := exc.choose_spec.2
  have exf := k036_call (Back.Incoming.cap_reverse_bound x d n hn S hS)
    [hAb, anchor, w.B, D26, (rate false), (0 : ℕ)]
  let f : ℝ := exf.choose
  have hf : 0 ≤ f := exf.choose_spec.1
  have hCapIncoming := exf.choose_spec.2
  have exg := k036_call (Back.Outgoing.cap_reverse_bound x d n hn S hS)
    [hAb, anchor, w.B, D26, (rate true), (0 : ℕ)]
  let g : ℝ := exg.choose
  have hg : 0 ≤ g := exg.choose_spec.1
  have hCapOutgoing := exg.choose_spec.2
  refine ⟨a + i + o + b + c + f + g, by
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ha hi) ho) hb) hc) hf) hg, ?_⟩
  intro s
  let N := ‖plusTargetInsertion 0 (C) (D) s‖
  have hInputs := k036_call (targetBack_input_components x d n S hS hAb pos anchor hn w hR) [D26, hphi, s]
  have h0 := hInputs.1
  have h1 := hInputs.2.1
  have h2 := hInputs.2.2
  have hA₀ := k036_scale (k036_call (hMain) [s.1]) by_nonneg ha to_bound h0
  have hI₀ := k036_scale (k036_call (hFromIncoming) [(s.2 false)]) by_nonneg hi to_bound h1
  have hO₀ := k036_scale (k036_call (hFromOutgoing) [(s.2 true)]) by_nonneg ho to_bound h2
  have hB₀ := k036_scale (k036_call (hLeft) [s.1]) by_nonneg hb to_bound h0
  have hC₀ := k036_scale (k036_call (hRight) [s.1]) by_nonneg hc to_bound h0
  have hF₀ := k036_scale (k036_call (hCapIncoming) [(s.2 false)]) by_nonneg hf to_bound h1
  have hG₀ := k036_scale (k036_call (hCapOutgoing) [(s.2 true)]) by_nonneg hg to_bound h2
  let back := k036_call (WBack) [s]
  have hOrig : ‖(OrigIns) back.1‖ ≤ a * N + i * N + o * N := by
    k036_sub (retained_triple x d n S hS R0 Ra R2) using
      (k036_call (targetBack_main x d n S hS hAb pos anchor hn w hR) [tau, D26, hphi, R0, Ra, R2, s])
      and hA₀ and hI₀ and hO₀
  have hCap₀ : ‖(Cap false).targetInsertion 0 (back.2 false)‖ ≤ b * N + f * N := by
    k036_sum (positive_pair (Cap false) 0) using
      (k036_call (targetBack_left x d n S hS hAb pos anchor hn w hR) [tau, D26, hphi, R0, Ra, R2, s])
      and hB₀ and hF₀
  have hCap₁ : ‖(Cap true).targetInsertion 0 (back.2 true)‖ ≤ c * N + g * N := by
    k036_sum (positive_pair (Cap true) 0) using
      (k036_call (targetBack_right x d n S hS hAb pos anchor hn w hR) [tau, D26, hphi, R0, Ra, R2, s])
      and hC₀ and hG₀
  let mainResult := (OrigIns) back.1
  let capResult := fun side => (Cap side).targetInsertion 0 (back.2 side)
  have hSum : ‖targetInsertionAt S hS (Cap) 0 R0 Ra R2 back‖ ≤
      ‖mainResult‖ + ‖capResult false‖ + ‖capResult true‖ := by
    k036_done tuple_norm_le mainResult capResult
  have hTotals :
      (a * N + i * N + o * N) + (b * N + f * N) + (c * N + g * N) =
        (a + i + o + b + c + f + g) * N := by ring
  k036_done (hSum.trans (add_le_add (add_le_add hOrig hCap₀) hCap₁)).trans_eq hTotals

private theorem back_bound_transfer {ι : Type*} (inNorm outNorm f g : ι → ℝ)
    (hin : ∀ z, inNorm z = f z) (hout : ∀ z, outNorm z = g z)
    (h : ∃ c : ℝ, 0 ≤ c ∧ ∀ z, g z ≤ c * f z) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z, outNorm z ≤ c * inNorm z := by
  refine ⟨h.choose, h.choose_spec.1, fun z => ?_⟩
  exact (hout z).trans_le ((h.choose_spec.2 z).trans_eq (congrArg (fun v => h.choose * v) (hin z).symm))

section Physical
variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)
  (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
  (hD : actualGraphRealizes S 0 D0)

local notation "capBL" => P053N12OriginalActualDifferentials.capLaws
  x d n S hS hAb anchor hn w D26 (reducible := fun _ => True) (μ₀)
local notation "closedBL" => P053N12OriginalActualDifferentials.closedLaws
  x d n S hS hAb pos anchor hn w hR hphi (μ₀)
local notation "cylBL" => P053N12OriginalActualDifferentials.cylinderLaws
  x d n S hS hAb anchor hn w D26 hphi (μ₀)
local notation "A" => Retained.piece x d n S hS hphi R0 R1 Ra R2 D0 hD
local notation "B" => NativeGraph.piece (C) (closedBL)
local notation "Caps" => (fun side : Bool => NativeGraph.piece (Cap side) (capBL side))
local notation "Cyl" => (fun side : Bool => NativeGraph.piece (D side) (cylBL side))
local notation "P" => assemble (A) (Caps)
local notation "Q" => assemble (B) (Cyl)


theorem targetBack_bound :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ b : PlusTargetCore (C) (D),
      ‖(P).tgt ((WBack) b)‖ ≤ c * ‖(Q).tgt b‖ := by
  let hin := plus_target (C) (D) (closedBL) (cylBL)
  let hout := fun b : PlusTargetCore (C) (D) =>
    k036_call (minus_target x d n S hS hphi R1 R0 Ra R2 D0 hD (Cap)) [(capBL), k036_call (WBack) [b]]
  have h := k036_call (targetBackInsertion_bound x d n S hS hAb pos anchor hn w hR) [tau, D26, hphi, R0, Ra, R2]
  k036_bind (@back_bound_transfer (PlusTargetCore (C) (D))) from_slots
    [(fun b : PlusTargetCore (C) (D) => ‖(Q).tgt b‖),
     (fun b : PlusTargetCore (C) (D) => ‖(P).tgt ((WBack) b)‖),
     (fun b : PlusTargetCore (C) (D) => ‖plusTargetInsertion 0 (C) (D) b‖),
     (fun b : PlusTargetCore (C) (D) => ‖targetInsertionAt S hS (Cap) 0 R0 Ra R2 ((WBack) b)‖),
     hin, hout, h]

#print axioms targetBack_bound

end Physical
end Knot036.Neck
end
