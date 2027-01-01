import P043OutgoingCapAdd
import P043SourceLocalInverseIncomingLinearPrefixAssembly

set_option linter.unusedSectionVars false


section P043SourceLocalInverseAssemblyPart1
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

/-! Original incoming linearity tail, reusing the actual stored original readback and three instance declarations. -/
section SourceAssemblyPart10

/-! Literal linear map for the actual incoming gC inverse column. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToIncoming
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
  (incoming949Chart)
open Geometry.GG02 Geometry.GG02.Incoming809 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001
open P037SameWitness P037PairedNative P026FullFamilyGroupoid P026FullBundle P037OriginalFlat
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToIncoming.instTopologicalSpaceActualTwoCapAttachmentCompletion_p043SourceLocalInverseIncomingLinearPrefixAssembly
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "Core" => P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "F" => initialFrame S hS hAb anchor
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToIncoming.instNormedAddCommGroupInitialFibre_p043SourceLocalInverseIncomingLinearPrefixAssembly
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToIncoming.instInnerProductSpaceRealInitialFibre_p043SourceLocalInverseIncomingLinearPrefixAssembly
variable (a : incomingCapBall)


private theorem p043_zero_add_bridge {E : Type*} [AddZeroClass E]
    {a b c : E} (ha : a = 0) (hb : b = 0) (hc : c = 0) : a = b + c := by
  rw [ha, hb, hc, zero_add]

private theorem p043_zero_smul_bridge {E : Type*} [Zero E] [SMulZeroClass ℝ E]
    {a b : E} (ha : a = 0) (hb : b = 0) (c : ℝ) : a = c • b := by
  rw [ha, hb, smul_zero]

p043_full_data_linearity_observe "incoming_linear_002_core_add"
theorem core_add (s t : Core) :
    core x d n S hS hAb anchor hn w pos hR D26 (s+t) a=
      core x d n S hS hAb anchor hn w pos hR D26 s a+
      core x d n S hS hAb anchor hn w pos hR D26 t a := by
  apply Subtype.ext
  funext i z
  apply ContinuousMultilinearMap.ext
  intro v
  classical
  change (core x d n S hS hAb anchor hn w pos hR D26 (s+t) a).val i z v=
    (core x d n S hS hAb anchor hn w pos hR D26 s a).val i z v+
      (core x d n S hS hAb anchor hn w pos hR D26 t a).val i z v
  have hSumRead := DFunLike.congr_fun
    (core_read x d n S hS hAb anchor hn w pos hR D26 a (s+t) i z) v
  have hSRead := DFunLike.congr_fun
    (core_read x d n S hS hAb anchor hn w pos hR D26 a s i z) v
  have hTRead := DFunLike.congr_fun
    (core_read x d n S hS hAb anchor hn w pos hR D26 a t i z) v
  refine hSumRead.trans (Eq.trans ?_ (congrArg₂ (· + ·) hSRead hTRead).symm)
  by_cases hz : z∈(incoming949Chart x d n S hn a).domain
  ·
    have hSumValue := P043RotationIncomingCompactInverse.value_on n x d S hS hAb anchor hn
      w.Q.D7.charts.beta QF (fullData x d n S hS hAb anchor hn w pos hR (s+t)) a g z hz v
    have hSValue := P043RotationIncomingCompactInverse.value_on n x d S hS hAb anchor hn
      w.Q.D7.charts.beta QF (fullData x d n S hS hAb anchor hn w pos hR s) a g z hz v
    have hTValue := P043RotationIncomingCompactInverse.value_on n x d S hS hAb anchor hn
      w.Q.D7.charts.beta QF (fullData x d n S hS hAb anchor hn w pos hR t) a g z hz v
    refine hSumValue.trans (Eq.trans ?_ (congrArg₂ (· + ·) hSValue hTValue).symm)
    have he : (fullData x d n S hS hAb anchor hn w pos hR (s+t)).value (.inr (.inl a)) z=
        (fullData x d n S hS hAb anchor hn w pos hR s).value (.inr (.inl a)) z+
        (fullData x d n S hS hAb anchor hn w pos hR t).value (.inr (.inl a)) z :=
      P043RotationCompactToOriginal.fullData_add x d n S hS hAb anchor hn w pos hR s t _ z
    have heValue := (DFunLike.congr_fun he v).trans
      (ContinuousMultilinearMap.add_apply _ _ _)
    have hFrame := congrArg (F) heValue
    have hFrameAdd := hFrame.trans (map_add (F) _ _)
    exact (congrArg (fun q => g ((incoming949Chart x d n S hn a).projection z) • q)
      hFrameAdd).trans (smul_add _ _ _)
  ·
    have hSumZero := DFunLike.congr_fun
      (P043RotationIncomingCompactInverse.value_zero n x d S hS hAb anchor hn
        w.Q.D7.charts.beta QF (fullData x d n S hS hAb anchor hn w pos hR (s+t)) a g
        (incoming949Chart x d n S hn a).domain
        (fun _ hzMem hzNot => False.elim (hzNot hzMem)) z hz) v
    have hSZero := DFunLike.congr_fun
      (P043RotationIncomingCompactInverse.value_zero n x d S hS hAb anchor hn
        w.Q.D7.charts.beta QF (fullData x d n S hS hAb anchor hn w pos hR s) a g
        (incoming949Chart x d n S hn a).domain
        (fun _ hzMem hzNot => False.elim (hzNot hzMem)) z hz) v
    have hTZero := DFunLike.congr_fun
      (P043RotationIncomingCompactInverse.value_zero n x d S hS hAb anchor hn
        w.Q.D7.charts.beta QF (fullData x d n S hS hAb anchor hn w pos hR t) a g
        (incoming949Chart x d n S hn a).domain
        (fun _ hzMem hzNot => False.elim (hzNot hzMem)) z hz) v
    have hSumZeroPoint := hSumZero.trans (ContinuousMultilinearMap.zero_apply _)
    have hSZeroPoint := hSZero.trans (ContinuousMultilinearMap.zero_apply _)
    have hTZeroPoint := hTZero.trans (ContinuousMultilinearMap.zero_apply _)
    run_tac do
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact p043_zero_add_bridge $(Lean.mkIdent `hSumZeroPoint) $(Lean.mkIdent `hSZeroPoint) $(Lean.mkIdent `hTZeroPoint)))
      pure ()

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToIncoming

end
end SourceAssemblyPart10


end P043SourceLocalInverseAssemblyPart1
