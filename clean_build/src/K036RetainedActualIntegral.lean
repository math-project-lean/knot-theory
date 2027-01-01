import P043CompactRetainedCore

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
set_option maxHeartbeats 6100000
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
local instance actualIntegral1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance actualIntegral2 : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance actualIntegral3 : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local notation "J" => Normalized809Index x d n S
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "f" => P043RotationPhysicalCutoff.fC x d n S hn anchor w.B
variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)

variable {reducible : Bool→Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool→ℝ)
local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR

theorem retained_integral_estimate (m : ℕ) (a : OriginalCore S 1 R) :
    let Tf := family x d n S hn anchor w hS hAb pos hR R a
    let B := (P043GlobalAddedScalarBounds.actual_bounds x d n S hn anchor w hS m).choose
    (∫ p, P043GlobalCompactRetainedEnergy.energy x d n S hn anchor w hS hAb pos hR hphi mu
      1 Tf.value Tf.smooth (fun A z hz v => Tf.covariant A z hz v) m p ∂(CC).measure) ≤
      (multiplierBudget 4 1 m B)^2 *
        (∫ p, P043OriginalEnergyReadback.energy S hS R m a p ∂originalFullMeasure S) := by
  let hBounds := P043GlobalAddedScalarBounds.actual_bounds x d n S hn anchor w hS m
  let B := hBounds.choose
  let hB := hBounds.choose_spec.1
  let hb := hBounds.choose_spec.2
  let Tfamily := family x d n S hn anchor w hS hAb pos hR R a
  p053_kernel_application (P043GlobalCompactRetainedEnergy.integral_bound x d n S hn anchor w hS hAb pos hR hphi mu
    1 Tfamily.value Tfamily.smooth (fun A z hz v=>Tfamily.covariant A z hz v)
    (fun i z _ hz=>family_zero x d n S hn anchor w hS hAb pos hR R a i z hz)
    R a (family_retained x d n S hn anchor w hS hAb pos hR R a) m B hB
    (fun j k hk i z hz=>(hb j k hk i z hz).1)) []

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCompactSourceBound

end
end P043GlobalRetainedEnergyAssemblyPart8
