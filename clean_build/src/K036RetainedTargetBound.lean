import P053KernelApplication
import P043SumElimPointwiseTransport
import P043SumElimTransport
import P043ProductSumElimPointwiseTransport
import P043CapProductUnionOneOperationTransport
import K036RetainedInverseIntegrals
import P043GlobalCylinderForwardReadbacks
import P043TargetLiteralTwoLinearity
import P043SourceLocalInverseOutgoingColumnFinalAssembly
import P043OutgoingColumnLinearMap
import P043SourceLocalInversePhysical028
import P043SourceLocalInversePhysical051_053
import P043SourceLocalInversePhysical046_050
import P043SourceLocalInversePhysical027
import P043SourceLocalInverseOriginalColumnAssembly
import P043SourceLocalInversePhysical054_060
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

/-! Preserved helper: P043GlobalCompactTargetBound. -/
section P043GlobalRetainedEnergyAssemblyPart9


/-! The actual scalar plus genuine self-dual two-form A→C forward target
column is bounded in the original physical target norm.  Both summands
retain the original one-half exterior normalization. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000
set_option maxRecDepth 8192
open Set Function MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCompactTargetBound
open Geometry.GG02.NormalizedFamily809 GG28Construction
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P043NativeTensorAlgebra NativeFiniteJets NativeTargetJets NativeExteriorJets
open P036OriginalTargetDensity P037OriginalSourceSections P043RotationCompactOriginalTarget
attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace KnotHolonomy.P002I02.originalAmbientBorelSpace
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n] (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
variable (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  {reducible : Bool→Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool→ℝ)
local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR
local notation "T" => Analytic.A07.targetCore S hS R0 Ra
local notation "fullSrc[" a "]" => full x d n S hS hAb anchor hn w pos hR R0 Ra R2 a.1 a.2
local notation "F0[" a "]" => P043RotationFullOrderedSection.scalar fullSrc[a]
  (scalar_smooth x d n S hS hAb anchor hn w pos hR R0 Ra R2 a.1 a.2)
local notation "F2[" a "]" => P043RotationFullOrderedSection.two fullSrc[a]
  (two_smooth x d n S hS hAb anchor hn w pos hR R0 Ra R2 a.1 a.2)
local notation "E0[" a "]" => (fun m : ℕ => P043GlobalCompactRetainedEnergy.energy
  x d n S hn anchor w hS hAb pos hR hphi mu 0
  (F0[a]).value (F0[a]).smooth (fun A z hz v => (F0[a]).covariant A z hz v) m)
local notation "E2[" a "]" => (fun m : ℕ => P043GlobalCompactRetainedEnergy.energy
  x d n S hn anchor w hS hAb pos hR hphi mu 2
  (F2[a]).value (F2[a]).smooth (fun A z hz v => (F2[a]).covariant A z hz v) m)

private theorem add_half_le_scaled {I0 I2 J0 J2 C : ℝ}
    (h0 : I0 ≤ C * J0) (h2 : I2 ≤ C * J2) :
    I0 + (1 / 2 : ℝ) * I2 ≤ C * (J0 + (1 / 2 : ℝ) * J2) := by
  have hHalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
  calc
    _ ≤ C * J0 + (1 / 2 : ℝ) * (C * J2) :=
      add_le_add h0 (mul_le_mul_of_nonneg_left h2 hHalf)
    _ = _ := by ring


theorem target_norm_sq_split (a : T) (m : ℕ) :
    ‖(CC).targetInsertion m (core x d n S hS hAb anchor hn w pos hR R0 Ra R2 a.1 a.2)‖^2=
      (∫p,E0[a] m p ∂w.Q.mu)+(1/2:ℝ)*(∫p,E2[a] m p ∂w.Q.mu) := by
  let target : (CC).TargetCore := core x d n S hS hAb anchor hn w pos hR R0 Ra R2 a.1 a.2
  have hTwo := P043RotationSelectedTarget.core_two_inclusion x d n S hS hAb anchor hn w pos hR
    fullSrc[a] (scalar_smooth x d n S hS hAb anchor hn w pos hR R0 Ra R2 a.1 a.2)
    (two_smooth x d n S hS hAb anchor hn w pos hR R0 Ra R2 a.1 a.2)
    (two_selfDual x d n S hS hAb anchor hn w pos hR R0 Ra R2 a.1 a.2)
  have hNorm := P043GlobalOrderedChannelEnergy.target_norm_sq_split CC m target
  let twoIntegral (b : P043GlobalOrderedChannelEnergy.Core CC 2) : ℝ :=
    ∫ p, P043GlobalOrderedChannelEnergy.energy CC 2 m b p ∂(CC).measure
  have hTwoIntegral := congrArg twoIntegral hTwo
  exact hNorm.trans (congrArg (fun J2 : ℝ =>
    (∫ p, P043GlobalOrderedChannelEnergy.energy CC 0 m target.1 p ∂(CC).measure) +
      (1 / 2 : ℝ) * J2) hTwoIntegral)

private theorem normBoundFromSquares {a b C : ℝ} (ha : 0≤a) (hb : 0≤b) (hC : 0≤C)
    {p q : ℝ} (h : a^2=p) (k : b^2=q) (hE : p≤C^2*q) : a≤C*b := by
  apply (sq_le_sq₀ ha (mul_nonneg hC hb)).mp
  rw [mul_pow, h, k]
  exact hE

theorem finite_bound_at (m : ℕ) :
    ∃C : ℝ,0≤C ∧ ∀a : T,
      ‖(CC).targetInsertion m (core x d n S hS hAb anchor hn w pos hR R0 Ra R2 a.1 a.2)‖≤
        C*‖KnotHolonomy.P036OriginalTargetSpace.completionInsertion S hS m R0 Ra R2
          (KnotHolonomy.P036OriginalNativeHodgeData.hodge S hS) a‖ := by
  obtain ⟨B,hB,hb⟩ := P043GlobalAddedScalarBounds.actual_bounds x d n S hn anchor w hS m
  let C0 := multiplierBudget 4 0 m B
  let C2 := multiplierBudget 4 2 m B
  have hC0 : 0≤C0 := multiplierBudget_nonneg 4 0 m hB
  have hC2 : 0≤C2 := multiplierBudget_nonneg 4 2 m hB
  refine ⟨C0+C2,add_nonneg hC0 hC2,?_⟩
  intro a
  let t0 := P043RotationFullOrderedSection.scalar
    (full x d n S hS hAb anchor hn w pos hR R0 Ra R2 a.1 a.2)
    (scalar_smooth x d n S hS hAb anchor hn w pos hR R0 Ra R2 a.1 a.2)
  let t2 := P043RotationFullOrderedSection.two
    (full x d n S hS hAb anchor hn w pos hR R0 Ra R2 a.1 a.2)
    (two_smooth x d n S hS hAb anchor hn w pos hR R0 Ra R2 a.1 a.2)
  have H0 := P043GlobalCompactRetainedEnergy.integral_bound x d n S hn anchor w hS hAb pos hR hphi mu
    0 t0.value t0.smooth (fun A z hz v=>t0.covariant A z hz v)
    (fun i z _ hf=>full_scalar_zero x d n S hS hAb anchor hn w pos hR R0 Ra R2 a.1 a.2 i z hf)
    R0 a.1 (full_scalar_noncap x d n S hS hAb anchor hn w pos hR R0 Ra R2 a.1 a.2)
    m B hB (fun j k hk i z hz=>(hb j k hk i z hz).1)
  have H2 := P043GlobalCompactRetainedEnergy.integral_bound x d n S hn anchor w hS hAb pos hR hphi mu
    2 t2.value t2.smooth (fun A z hz v=>t2.covariant A z hz v)
    (fun i z _ hf=>full_two_zero x d n S hS hAb anchor hn w pos hR R0 Ra R2 a.1 a.2 i z hf)
    R2 (alternatingCoreToOrdered Ra R2 a.2.val)
    (full_two_noncap x d n S hS hAb anchor hn w pos hR R0 Ra R2 a.1 a.2)
    m B hB (fun j k hk i z hz=>(hb j k hk i z hz).1)
  have hJ0 : 0≤∫p,P043OriginalEnergyReadback.energy S hS R0 m a.1 p ∂originalFullMeasure S :=
    integral_nonneg (P043OriginalEnergyReadback.energy_nonneg S hS R0 m a.1)
  have hJ2 : 0≤∫p,P043OriginalEnergyReadback.energy S hS R2 m
      (alternatingCoreToOrdered Ra R2 a.2.val) p ∂originalFullMeasure S :=
    integral_nonneg (P043OriginalEnergyReadback.energy_nonneg S hS R2 m _)
  have hC : 0≤C0+C2 := add_nonneg hC0 hC2
  have hc0 : C0^2≤(C0+C2)^2 :=
    (sq_le_sq₀ hC0 hC).mpr (le_add_of_nonneg_right hC2)
  have hc2 : C2^2≤(C0+C2)^2 :=
    (sq_le_sq₀ hC2 hC).mpr (le_add_of_nonneg_left hC0)
  have HH0 := H0.trans (mul_le_mul_of_nonneg_right hc0 hJ0)
  have HH2 := H2.trans (mul_le_mul_of_nonneg_right hc2 hJ2)
  have hCombined := add_half_le_scaled HH0 HH2
  have hCompact := target_norm_sq_split x d n S hn anchor w hS hAb pos hR R0 Ra R2 hphi mu a m
  let e0 := P043OriginalEnergyReadback.energy S hS R0 m a.1
  let e2 := P043OriginalEnergyReadback.energy S hS R2 m (alternatingCoreToOrdered Ra R2 a.2.val)
  let nu := originalFullMeasure S
  have he0 : Integrable e0 nu :=
    (P043OriginalEnergyReadback.energy_spec S hS R0 m a.1).2.2.1
  have he2 : Integrable e2 nu :=
    (P043OriginalEnergyReadback.energy_spec S hS R2 m (alternatingCoreToOrdered Ra R2 a.2.val)).2.2.1
  have hIntegralAdd := integral_add he0 (he2.const_mul (1 / 2 : ℝ))
  have hIntegralMul : (∫ p, (1 / 2 : ℝ) * e2 p ∂nu) = (1 / 2 : ℝ) * ∫ p, e2 p ∂nu :=
    integral_const_mul (1 / 2 : ℝ) e2
  have hOriginal := (P043OriginalEnergyReadback.target_completion_norm_sq_integral
    S hS m R0 Ra R2 a).trans
      (hIntegralAdd.trans (congrArg (fun J2 : ℝ => (∫ p, e0 p ∂nu) + J2) hIntegralMul))
  p053_kernel_application (normBoundFromSquares (norm_nonneg _) (norm_nonneg _) hC
    hCompact hOriginal) [hCombined]

#print axioms target_norm_sq_split

theorem finite_bound :
    ∃C : ℝ,0≤C ∧ ∀a : T,
      ‖(CC).targetInsertion (S.order-1) (core x d n S hS hAb anchor hn w pos hR R0 Ra R2 a.1 a.2)‖≤
        C*‖Analytic.A07.coreMap S hS R0 Ra R2 a‖ := by
  obtain ⟨C,hC,h⟩ := finite_bound_at x d n S hn anchor w hS hAb pos hR R0 Ra R2 hphi mu (S.order-1)
  refine ⟨C,hC,?_⟩
  intro a
  have hNorm := P043OriginalEnergyReadback.target_completion_norm S hS R0 Ra R2 a
  exact le_of_le_of_eq (h a) (congrArg (fun t : ℝ => C * t) hNorm)

#print axioms finite_bound_at
#print axioms finite_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCompactTargetBound

end
end P043GlobalRetainedEnergyAssemblyPart9

