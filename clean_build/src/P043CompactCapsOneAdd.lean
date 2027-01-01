import P043SourceLocalInversePrefixAssembly01
import P043CompactCapsOriginalSourceLinearity

set_option linter.unusedSectionVars false


section P043SourceLocalInverseAssemblyPart1
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

/-! Original helper P043RotationCompactCapsLinear; exact post-import bytes follow. -/
section SourceAssemblyPart7

/-! Linearity and actual selected-chart reading of the two-cap compact column. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre GG28Construction
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001
open P037OriginalSourceSections P037PairedNative P037SameWitness
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  KnotHolonomy.ContractRevision20261110.SourceActualTwoCapCompact001.actualTwoCapAttachment_compactSpace
    x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7

variable (a b : CapPair x d n S hS hAb anchor hn w D26)

/-- Use the exact independently checked original product scalar dictionary. -/
local instance p043ImportedCapPairSMul :
    SMul ℝ (CapPair x d n S hS hAb anchor hn w D26) :=
  sourceCapPairSMul x d n S hS hAb anchor hn w D26

run_cmd do
  let dictionaryInfo ← Lean.getConstInfo ``p043ImportedCapPairSMul
  let .defnInfo dictionaryDefinition := dictionaryInfo
    | throwError "P043 add helper scalar dictionary must remain an ordinary definition"
  unless dictionaryDefinition.name ==
      `KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps.p043ImportedCapPairSMul do
    throwError "P043 add helper changed the public name needed for exact local dictionary reuse"
  pure ()

section

/-- Fixed scalar distribution applied to one already proved pointwise equality. -/
private theorem p043CompactCapsScaleAdd
    (cutoff : ℝ) {sum first second : E4 →L[ℝ] AdjointModel}
    (h : sum=first+second) :
    cutoff • sum=cutoff • first+cutoff • second :=
  (congrArg (fun v : E4 →L[ℝ] AdjointModel => cutoff • v) h).trans
    (smul_add cutoff first second)

p043_local_caps_observe "one_add_full_command"
theorem one_add (i : Normalized809Index x d n S) (z : E4) :
    one x d n S hS hAb anchor hn w pos hR D26 (a+b).1 (a+b).2 i z=
      one x d n S hS hAb anchor hn w pos hR D26 a.1 a.2 i z+
      one x d n S hS hAb anchor hn w pos hR D26 b.1 b.2 i z := by
  unfold one P043RotationCanonicalSection.multipliedOne
  exact p043CompactCapsScaleAdd
    (P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
      ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z))
    (P043RotationCanonicalSection.canonicalOne_add_of
      (x := x) (d := d) (n := n) (S := S) (hn := hn)
      (β := w.Q.D7.charts.beta)
      («D» := originalCoefficientFamily x d n S hn anchor w hS hAb pos hR)
      (I := P043RotationCapSources.Index x d n)
      (index := P043RotationCapSources.index x d n S)
      (source x d n S hS hAb anchor hn w pos hR D26 a.1 a.2)
      (source x d n S hS hAb anchor hn w pos hR D26 b.1 b.2)
      (source x d n S hS hAb anchor hn w pos hR D26 (a+b).1 (a+b).2)
      (source_one_add_original_literal
        x d n S hS hAb anchor hn w pos hR D26 a b) i z)

end

#print axioms one_add

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps

end
end SourceAssemblyPart7
end P043SourceLocalInverseAssemblyPart1
