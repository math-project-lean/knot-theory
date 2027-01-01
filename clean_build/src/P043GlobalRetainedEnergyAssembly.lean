import P053KernelApplication
import P043N04OriginalTargetAssembly
import P043GlobalTargetReadbacksPrefix
import P043CompactRetainedFamily
import P043GlobalTargetReadbacksTail
import P043SourceLocalInversePrefixAssembly02
import K036RetainedTargetBound
import K036LocalNoncapSquare
import P043SourceLocalInversePhysical029_032
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

/-! Preserved helper: P043GlobalOriginalInverseBound. -/
section P043GlobalRetainedEnergyAssemblyPart10


/-! The actual inverse compact-source column is globally bounded in the
full original physical norm.  The bound is independent of the input core;
its only scalar constant comes from finite cutoff jets on the same Q. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192
open Set Function MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOriginalInverseBound
open Geometry.GG02.NormalizedFamily809 GG28Construction
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualTwoCapCompact001 SourceActualTwoCapShrunkCover
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
  (retainedOriginalAmbientPoint)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalPhysicalFiniteCore (physicalJetMapLinear physicalJetMapLinear_norm_sq)
open P043NativeTensorAlgebra NativeFiniteJets P036OriginalTargetDensity P037OriginalSourceSections
open P043RotationCompactToOriginal
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n] (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "K" => tsupport (P043RotationPhysicalCutoff.thetaA x d n S hn anchor w.B)
variable (s : P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7
  (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28
  (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29)
local notation "family" => fullData x d n S hS hAb anchor hn w pos hR s

theorem original_support_retained :
    K⊆range (retainedOriginalAmbientPoint x d S.completion w.B.gamma) := by
  intro p hp
  have hpiece := P043RotationTensorInverseFactory.support_originalPiece x d n S hn anchor w.B hp
  have hheight := P043RotationTensorInverseFactory.support_height x d n S hn anchor w.B p hp
  refine ⟨⟨⟨p,hpiece⟩,?_⟩,rfl⟩
  change KnotHolonomy.ContractRevision20261020.PositiveWeightSupply.actualAttachedTime d.disk p<2+w.B.gamma
  have hgamma : 0<w.B.gamma := w.B.gamma_pos
  linarith

theorem full_baseCore_eq :
    P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR 1
      (family).value (family).smooth (fun A z hz v=>(family).covariant A z hz v)=s := by
  p053_kernel_application (P043GlobalSelectedSourceEnergy.full_baseCore_eq x d n S hn anchor w hS hAb pos hR s) []

variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)
  {reducible : Bool→Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool→ℝ)
local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR

private theorem bound_of_two_energies {a b c y z : ℝ}
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hy : a^2 = y) (hz : b^2 = z) (bound : y ≤ c^2 * z) : a ≤ c * b := by
  apply (sq_le_sq₀ ha (mul_nonneg hc hb)).mp
  rw [hy, mul_pow, hz]
  exact bound

theorem finite_bound (m : ℕ) :
    ∃C : ℝ,0≤C ∧ ∀s : P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29,
      ‖physicalJetMapLinear S hS R m (core x d n S hS hAb anchor hn w pos hR s R)‖≤
        C*‖(CC).sourceInsertion m s‖ := by
  let hBounds := P043GlobalAddedScalarBounds.actual_bounds x d n S hn anchor w hS m
  let B := hBounds.choose
  let hB := hBounds.choose_spec.1
  let hb := hBounds.choose_spec.2
  refine ⟨multiplierBudget 4 1 m B,multiplierBudget_nonneg 4 1 m hB,?_⟩
  intro s
  let F := fullData x d n S hS hAb anchor hn w pos hR s
  have hr : ∀j : P026NoncapBundle.Index x d n S,∀z,
      z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).domain→
      P043RotationNoncap.ordered x d n S R (core x d n S hS hAb anchor hn w pos hR s R) j z=
        P043RotationPhysicalCutoff.fC x d n S hn anchor w.B
          ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).projection z) • F.value (.inr (.inr j)) z := by
    intro j z hz
    apply ContinuousMultilinearMap.ext
    intro v
    p053_kernel_application (noncap_read x d n S hS hAb anchor hn w pos hR s R j z hz v) []
  have he := full_baseCore_eq x d n S hn anchor w hS hAb pos hR s
  let compactIntegral (b : (CC).SourceCore) : ℝ :=
    ∫ p, P043GlobalOrderedChannelEnergy.energy CC 1 m b p ∂(CC).measure
  let out := core x d n S hS hAb anchor hn w pos hR s R
  let hCompactNorm := P039OriginalChannelDensity.sourceInsertion_norm_sq CC m s
  let hInput := (congrArg compactIntegral he).trans hCompactNorm.symm
  let hOriginal := (physicalJetMapLinear_norm_sq S hS R m out).trans
    (P043OriginalEnergyReadback.energy_integral S hS R m out).symm
  p053_kernel_application (bound_of_two_energies (multiplierBudget_nonneg 4 1 m hB)
    (norm_nonneg _) (norm_nonneg _) hOriginal hInput.symm)
    [P043GlobalOriginalInverseEnergy.integral_bound x d n S hn anchor w hS hAb pos hR hphi mu
    1 F.value F.smooth (fun A z hz v=>F.covariant A z hz v)
    R (core x d n S hS hAb anchor hn w pos hR s R) hr K
    (P043RotationTensorInverseFactory.support_compact x d n S hn anchor w.B)
    (core_zero x d n S hS hAb anchor hn w pos hR s R)
    (original_support_retained x d n S hn anchor w) m B hB
    (fun j k hk i z hz=>(hb j k hk i z hz).1)]

#print axioms full_baseCore_eq
#print axioms finite_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOriginalInverseBound

end
end P043GlobalRetainedEnergyAssemblyPart10
