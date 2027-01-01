import P043TargetActualScalarSmul
set_option maxErrors 1


/-! Preserved helper module: P043RotationCompactOriginalTarget. -/
section P043N04OriginalTargetAssemblyPart6


/-! The actual original scalar plus genuine SD2 target column in the
compact rotation. All metric/Hodge suppliers are from the same Paired Q. -/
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
  (s0 : OriginalCore S 0 R0) (s2 : SelfDualCore S hS Ra)

def source : AllRetainedSourceSection x d n S hn w.Q.D7.charts.beta QF :=
  P043RotationOriginalTargetSource.sourceSectionFamily x d n S hn w.Q.D7.charts.beta QF
    (P043RotationOriginalSource.coefficient_noncap x d n S hn anchor w hS hAb pos hR)
    R0 Ra R2 s0 s2.val

def full : SourceSection x d n S hn w.Q.D7.charts.beta QF
    (Normalized809Index x d n S) id :=
  P043RotationCanonicalSection.multipliedFull w.Q.D7.charts
    (source x d n S hS hAb anchor hn w pos hR R0 Ra R2 s0 s2) f

def scalar_smooth (i : Normalized809Index x d n S) :=
  P043RotationCanonicalSection.multipliedScalar_smooth w.Q.D7.charts w.Q.g w.Q.D5 f
    (P043RotationCompactOriginal.cutoff_smooth x d n S hn anchor w.B w.Q.D7.charts.beta betaEq)
    (P043RotationCompactOriginal.support_source x d n S hn anchor w.B w.Q.D7.charts.beta betaEq)
    (source x d n S hS hAb anchor hn w pos hR R0 Ra R2 s0 s2)
    (P043RotationOriginalTargetSource.scalar_smooth x d n S hn w.Q.D7.charts.beta R0 s0) i

def two_smooth (i : Normalized809Index x d n S) :=
  P043RotationCanonicalSection.multipliedTwo_smooth w.Q.D7.charts w.Q.g w.Q.D5 f
    (P043RotationCompactOriginal.cutoff_smooth x d n S hn anchor w.B w.Q.D7.charts.beta betaEq)
    (P043RotationCompactOriginal.support_source x d n S hn anchor w.B w.Q.D7.charts.beta betaEq)
    (source x d n S hS hAb anchor hn w pos hR R0 Ra R2 s0 s2)
    (P043RotationOriginalTargetSource.two_smooth x d n S hn w.Q.D7.charts.beta Ra R2 s2.val) i

def two_selfDual (i : Normalized809Index x d n S) (z : E4)
    (hz : z∈(normalized809Family x d n S hn w.Q.D7.charts.beta i).domain) :=
  P043RotationCanonicalSelfDual.multiplied x d n S hn anchor w hS
    (source x d n S hS hAb anchor hn w pos hR R0 Ra R2 s0 s2)
    (P043OriginalSourceSelfDual.allRetained_selfDual x d n S hS hn anchor w Ra R2 s2) f i z hz

def core : P043RotationSelectedTarget.TargetCore x d n S hS hAb anchor hn w pos hR :=
  P043RotationSelectedTarget.core x d n S hS hAb anchor hn w pos hR
    (full x d n S hS hAb anchor hn w pos hR R0 Ra R2 s0 s2)
    (scalar_smooth x d n S hS hAb anchor hn w pos hR R0 Ra R2 s0 s2)
    (two_smooth x d n S hS hAb anchor hn w pos hR R0 Ra R2 s0 s2)
    (two_selfDual x d n S hS hAb anchor hn w pos hR R0 Ra R2 s0 s2)

#print axioms core
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactOriginalTarget

end
end P043N04OriginalTargetAssemblyPart6

