import P043SourceLocalInverseIncomingReadbacksPrefixAssembly

set_option linter.unusedSectionVars false


section P043SourceLocalInverseAssemblyPart1
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

/-! Original helper P043RotationCompactToIncomingReadbacks; exact post-import bytes follow. -/
section SourceAssemblyPart11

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
  (incoming949Chart incoming949_chart_exact)
open Geometry.GG02 Geometry.GG02.Incoming809 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001
open P037SameWitness P037PairedNative P026FullFamilyGroupoid P026FullBundle P037OriginalFlat
open P037NativeCapArrows
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToIncoming.instTopologicalSpaceActualTwoCapAttachmentCompletion_p043SourceLocalInverseIncomingReadbacksPrefixAssembly
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "Core" => P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "F" => initialFrame S hS hAb anchor
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToIncoming.instNormedAddCommGroupInitialFibre_p043SourceLocalInverseIncomingReadbacksPrefixAssembly
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToIncoming.instInnerProductSpaceRealInitialFibre_p043SourceLocalInverseIncomingReadbacksPrefixAssembly
local notation "data" s => fullData x d n S hS hAb anchor hn w pos hR s

p043_full_data_linearity_observe "incoming_readbacks_002_value_change_center"
theorem value_change_center (s : Core) (a b : incomingCapBall) (z : E4)
    (hz : z∈(incoming949Chart x d n S hn b).domain) (v : Fin 1→E4) :
    P043RotationIncomingCompactInverse.value n x d S hS hAb anchor hn w.Q.D7.charts.beta QF
      (data s) a g z v=
      g ((incoming949Chart x d n S hn b).projection z) • F ((data s).value (.inr (.inl b)) z v) := by
  have ha : z∈(incoming949Chart x d n S hn a).domain := by
    change z∈(incoming863InverseChart a).source
    change z∈(incoming863InverseChart b).source at hz
    rw [(incoming949_chart_exact a).1]
    rw [(incoming949_chart_exact b).1] at hz
    exact hz
  let A := incomingArrow x d n hn S w.Q.D7.charts.beta a b
  have hA : z∈A.base.source := ⟨ha,hz⟩
  have hCov := (data s).covariant A z hA v
  have hBase := incomingArrow_value x d n hn S w.Q.D7.charts.beta a b z
  have hDerivative := incomingArrow_derivative x d n hn S w.Q.D7.charts.beta a b z
  have hVector : (fun j : Fin 1 => fderiv ℝ A.base z (v j)) = v := by
    funext j
    exact congrArg (fun L : E4 →L[ℝ] E4 => L (v j)) hDerivative
  have hLeft := congrArg₂ (fun (p : E4) (q : Fin 1 → E4) =>
    (data s).value (.inr (.inl b)) p q) hBase hVector
  have hCoefficient : (QF).E A z =
      P026FullModelPieces.capAction (x:=x) (d:=d) (n:=n) (S:=S) anchor (A.incoming.index z) :=
    (D).D29.ordinary.caps_prescribed.1 A z
  have hIndex := incomingArrow_index_zero x d n hn S w.Q.D7.charts.beta a b z hA
  have hActionAtIndex := congrArg (fun k : ZMod n =>
    P026FullModelPieces.capAction (x:=x) (d:=d) (n:=n) (S:=S) anchor k) hIndex
  have hAction := hCoefficient.trans (hActionAtIndex.trans
    (P026FullModelPieces.capAction_zero (x:=x) (d:=d) (n:=n) (S:=S) anchor))
  have hRight := congrArg (fun E : AdjointModel ≃ₗᵢ[ℝ] AdjointModel =>
    E ((data s).value (.inr (.inl a)) z v)) hAction
  have hc : (data s).value (.inr (.inl b)) z v =
      (data s).value (.inr (.inl a)) z v := hLeft.symm.trans (hCov.trans hRight)
  have hProjectionNative := A.projection z hA
  have hProjectionBase := congrArg (fun p : E4 =>
    (normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl b))).projection p) hBase
  have hproj : (incoming949Chart x d n S hn b).projection z =
      (incoming949Chart x d n S hn a).projection z :=
    hProjectionBase.symm.trans hProjectionNative
  have hValueOn := P043RotationIncomingCompactInverse.value_on n x d S hS hAb anchor hn w.Q.D7.charts.beta
    QF (data s) a g z ha v
  have hProjectionAndValue := congrArg₂ (fun c q => c • q)
    (congrArg g hproj.symm) (congrArg (F) hc.symm)
  have hProof := hValueOn.trans hProjectionAndValue
  run_tac do
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent `hProof)))
    pure ()

p043_full_data_linearity_observe "incoming_readbacks_003_source_one_read"
theorem source_one_read (s : Core) (a b : incomingCapBall) (z : E4)
    (hz : z∈(incoming949Chart x d n S hn b).domain) (v : E4) :
    (P043RotationIncomingCapSource.sourceSection n x d S hS hAb anchor hn w pos hR D26
      (core x d n S hS hAb anchor hn w pos hR D26 s a)).one b z v=
      g ((incoming949Chart x d n S hn b).projection z) • (data s).value (.inr (.inl b)) z (fun _=>v) := by
  change P043RotationIncomingCapSource.one n x d S hS hAb anchor D26
    (core x d n S hS hAb anchor hn w pos hR D26 s a) b z v=_
  have hOne := P043RotationIncomingCapSource.one_apply n x d S hS hAb anchor D26
    (core x d n S hS hAb anchor hn w pos hR D26 s a) b z v
  have hCore := DFunLike.congr_fun
    (core_read x d n S hS hAb anchor hn w pos hR D26 a s () z) (fun _ => v)
  have hValue := value_change_center x d n S hS hAb anchor hn w pos hR s a b z hz (fun _ => v)
  have hFrame := congrArg (F).symm (hCore.trans hValue)
  have hSmul := hFrame.trans (map_smul (F).symm _ _)
  have hProof := hOne.trans (hSmul.trans
    (congrArg (fun q => g ((incoming949Chart x d n S hn b).projection z) • q)
      ((F).symm_apply_apply _)))
  run_tac do
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent `hProof)))
    pure ()

#print axioms source_one_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToIncoming

end
end SourceAssemblyPart11

end P043SourceLocalInverseAssemblyPart1
