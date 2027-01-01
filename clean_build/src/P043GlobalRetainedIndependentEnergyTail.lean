import P043ChannelMeasureTransport
import K036RetainedActualIntegral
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
local instance retainedBound1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance retainedBound2 : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance retainedBound3 : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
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

private theorem channelNorm
    (chan : P036OriginalTargetDensity.OriginalNativeAnalyticChannel)
    (m : ℕ) (cap : chan.SourceCore) {M b E : ℝ}
    (hM : 0 ≤ M) (hb : 0 ≤ b) (hk : b^2 = E)
    (alt : chan.SourceCore) (he : alt = cap)
    (hint : (∫p, P043ChannelMeasureTransport.sourceEnergy chan m alt p ∂chan.measure) ≤ M^2 * E) :
    ‖chan.sourceInsertion m cap‖ ≤ M * b := by
  subst alt
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM hb)).mp
  rw [mul_pow,hk,P043ChannelMeasureTransport.source_norm_sq_integral]
  exact hint

private theorem compact_estimate (m : ℕ) (a : OriginalCore S 1 R) :
    let B := (P043GlobalAddedScalarBounds.actual_bounds x d n S hn anchor w hS m).choose
    ‖(CC).sourceInsertion m (P043RotationCompactOriginal.core x d n S hn anchor w hS hAb pos hR R a)‖ ≤
      multiplierBudget 4 1 m B * ‖physicalJetMapLinear S hS R m a‖ := by
  let hBounds := P043GlobalAddedScalarBounds.actual_bounds x d n S hn anchor w hS m
  let B := hBounds.choose
  let hB := hBounds.choose_spec.1
  let Tf := family x d n S hn anchor w hS hAb pos hR R a
  let cap := P043RotationCompactOriginal.core x d n S hn anchor w hS hAb pos hR R a
  let h₁ := P043OriginalEnergyReadback.energy_integral S hS R m a
  let h₂ := physicalJetMapLinear_norm_sq S hS R m a
  p053_kernel_application (channelNorm CC m cap (multiplierBudget_nonneg 4 1 m hB)
    (norm_nonneg (physicalJetMapLinear S hS R m a)) (h₂.trans h₁.symm))
    [P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR 1
       Tf.value Tf.smooth (fun A z hz v => Tf.covariant A z hz v),
     core_eq x d n S hn anchor w hS hAb pos hR R a,
     retained_integral_estimate x d n S hn anchor w hS hAb pos hR R hphi mu m a]

theorem finite_bound (m : ℕ) :
    ∃C : ℝ,0≤C ∧ ∀a : OriginalCore S 1 R,
      ‖(CC).sourceInsertion m (P043RotationCompactOriginal.core x d n S hn anchor w hS hAb pos hR R a)‖≤
        C*‖physicalJetMapLinear S hS R m a‖ := by
  let hBounds := P043GlobalAddedScalarBounds.actual_bounds x d n S hn anchor w hS m
  let B := hBounds.choose
  let hB := hBounds.choose_spec.1
  exact ⟨multiplierBudget 4 1 m B, multiplierBudget_nonneg 4 1 m hB,
    compact_estimate x d n S hn anchor w hS hAb pos hR R hphi mu m⟩

#print axioms finite_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCompactSourceBound

end
end P043GlobalRetainedEnergyAssemblyPart8
