import P043N04OriginalTargetSourceProofAssembly

set_option linter.unusedSectionVars false
set_option maxErrors 1


/-! Preserved helper module: P043RotationCompactOriginalTargetLinear. -/
section P043N04OriginalTargetAssemblyPart7


/-! The actual original scalar plus genuine SD2 compact column is linear. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactOriginalTarget
open Geometry.GG02.NormalizedFamily809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData
open P037OriginalSourceSections P037PairedNative P037Hodge P037BandFields P037PairedSourceMetric
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "f" => P043RotationPhysicalCutoff.fC x d n S hn anchor w.B
local notation "betaEq" => w.Q.betaEq.trans (w.beta_eq.trans w.B.same_beta.symm)
variable
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)


local notation "src" a => source x d n S hS hAb anchor hn w pos hR R0 Ra R2 a.1 a.2
local notation "fld" a => full x d n S hS hAb anchor hn w pos hR R0 Ra R2 a.1 a.2
local notation "out" a => core x d n S hS hAb anchor hn w pos hR R0 Ra R2 a.1 a.2
variable (a b : Input x d n S hS R0 Ra)

p043_original_target_observe "compact_full_scalar_add"
theorem full_scalar_add (i : Normalized809Index x d n S) (z : E4) :
    (fld (a+b)).scalar i z=(fld a).scalar i z+(fld b).scalar i z := by
  change f ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z) •
      canonicalScalar (src (a+b)) i z=_
  have hCanonical := P043RotationCanonicalSection.canonicalScalar_add_of (src a) (src b) (src (a+b))
    (source_scalar_add x d n S hS hAb anchor hn w pos hR R0 Ra R2 a b) i z
  exact (congrArg (fun value : AdjointModel =>
    f ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z) • value) hCanonical).trans (smul_add _ _ _)

p043_original_target_observe "compact_full_two_add"
theorem full_two_add (i : Normalized809Index x d n S) (z : E4) :
    (fld (a+b)).two i z=(fld a).two i z+(fld b).two i z := by
  change f ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z) •
      canonicalTwo (src (a+b)) i z=_
  have hCanonical := P043RotationCanonicalSection.canonicalTwo_add_of (src a) (src b) (src (a+b))
    (source_two_add x d n S hS hAb anchor hn w pos hR R0 Ra R2 a b) i z
  exact (congrArg (fun value : (E4 [⋀^Fin 2]→L[ℝ]AdjointModel) =>
    f ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z) • value) hCanonical).trans (smul_add
    (f ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z))
    (canonicalTwo (src a) i z)
    (canonicalTwo (src b) i z))

p043_original_target_observe "compact_full_scalar_smul"
theorem full_scalar_smul (c : ℝ) (i : Normalized809Index x d n S) (z : E4) :
    (fld (c•a)).scalar i z=c•(fld a).scalar i z := by
  change f ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z) •
      canonicalScalar (src (c•a)) i z=_
  have hCanonical := P043RotationCanonicalSection.canonicalScalar_smul_of (src a) (src (c•a)) c
    (source_scalar_smul x d n S hS hAb anchor hn w pos hR R0 Ra R2 a c) i z
  exact (congrArg (fun value : AdjointModel =>
    f ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z) • value) hCanonical).trans (smul_comm _ _ _)

p043_original_target_observe "compact_full_two_smul"
theorem full_two_smul (c : ℝ) (i : Normalized809Index x d n S) (z : E4) :
    (fld (c•a)).two i z=c•(fld a).two i z := by
  change f ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z) •
      canonicalTwo (src (c•a)) i z=_
  have hCanonical := P043RotationCanonicalSection.canonicalTwo_smul_of (src a) (src (c•a)) c
    (source_two_smul x d n S hS hAb anchor hn w pos hR R0 Ra R2 a c) i z
  exact (congrArg (fun value : (E4 [⋀^Fin 2]→L[ℝ]AdjointModel) =>
    f ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z) • value) hCanonical).trans (smul_comm _ _ _)

#print axioms full_scalar_add
#print axioms full_two_add
#print axioms full_scalar_smul
#print axioms full_two_smul

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactOriginalTarget

end
end P043N04OriginalTargetAssemblyPart7
