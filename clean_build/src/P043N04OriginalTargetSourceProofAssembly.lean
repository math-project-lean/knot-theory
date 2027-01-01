import P037DeferredProofConversion
import P043CompactTargetSourceColumn

set_option linter.unusedSectionVars false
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
local instance sourceColumnTopology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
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


abbrev Input := OriginalCore S 0 R0 × SelfDualCore S hS Ra
local notation "src" a => source x d n S hS hAb anchor hn w pos hR R0 Ra R2 a.1 a.2
local notation "fld" a => full x d n S hS hAb anchor hn w pos hR R0 Ra R2 a.1 a.2
local notation "out" a => core x d n S hS hAb anchor hn w pos hR R0 Ra R2 a.1 a.2
variable (a b : Input x d n S hS R0 Ra)

theorem source_scalar_add (i : AllRetainedIndex x d n S) (z : E4) :
    (src (a+b)).scalar i z=(src a).scalar i z+(src b).scalar i z := by
  p037_exact_deferred (P043RotationOriginalTargetSource.scalar_add x d n S R0 a.1 b.1 i z)

theorem source_two_add (i : AllRetainedIndex x d n S) (z : E4) :
    (src (a+b)).two i z=(src a).two i z+(src b).two i z := by
  p037_exact_deferred (P043RotationOriginalTargetSource.two_add x d n S Ra R2 a.2.val b.2.val i z)

theorem source_scalar_smul (c : ℝ) (i : AllRetainedIndex x d n S) (z : E4) :
    (src (c•a)).scalar i z=c•(src a).scalar i z := by
  p037_exact_deferred (P043RotationOriginalTargetSource.scalar_smul x d n S R0 c a.1 i z)

theorem source_two_smul (c : ℝ) (i : AllRetainedIndex x d n S) (z : E4) :
    (src (c•a)).two i z=c•(src a).two i z := by
  p037_exact_deferred (P043RotationOriginalTargetSource.two_smul x d n S Ra R2 c a.2.val i z)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactOriginalTarget

end
end P043N04OriginalTargetAssemblyPart7
