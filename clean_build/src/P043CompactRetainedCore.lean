import P043CompactRetainedFamily

set_option linter.unusedSectionVars false
/-! Preserved helper: P043GlobalCompactSourceBound. -/
section P043GlobalRetainedEnergyAssemblyPart8


/-! A genuine global bound for the actual original A→C source column.
Its scalar budget is produced from the unchanged compact metric, all
local readbacks come from the actual canonical f-gluing, and integration
uses the exact original retained physical measure. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option maxRecDepth 8192
open Set Function MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCompactSourceBound
open Geometry.GG02.NormalizedFamily809 GG28Construction
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalPhysicalFiniteCore (physicalJetMapLinear physicalJetMapLinear_norm_sq)
open P043NativeTensorAlgebra NativeFiniteJets P036OriginalTargetDensity P037OriginalSourceSections
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n] (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance retainedCore1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance retainedCore2 : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance retainedCore3 : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local notation "J" => Normalized809Index x d n S
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "f" => P043RotationPhysicalCutoff.fC x d n S hn anchor w.B
variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)

variable (a : OriginalCore S 1 R)
local notation "one" => P043RotationCompactOriginal.one x d n S hn anchor w hS hAb pos hR R a
local notation "src" => P043RotationCompactOriginal.source x d n S hn anchor w hS hAb pos hR R a
local notation "F" => family x d n S hn anchor w hS hAb pos hR R a

theorem core_eq :
    P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR 1
      (F).value (F).smooth (fun A z hz v=>(F).covariant A z hz v)=
      P043RotationCompactOriginal.core x d n S hn anchor w hS hAb pos hR R a := by
  p053_kernel_application (P043GlobalAddedChartEnergy.baseCore_eq
    x d n S hn anchor w hS hAb pos hR 1
    (F).value (F).smooth (fun A z hz v=>(F).covariant A z hz v))
    [P043RotationCompactOriginal.core x d n S hn anchor w hS hAb pos hR R a,
      P043RotationCompactOriginal.core_read x d n S hn anchor w hS hAb pos hR R a]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCompactSourceBound

end
end P043GlobalRetainedEnergyAssemblyPart8
