import RightIntegral
import SelectedKeys
import OutputRoundtrip
import RightCapTarget

/-! Bounds for the original compact target restricted to the physical outgoing cap. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 12288

open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators

namespace Knot036.SelectedOutput

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001 SourceActualIncomingPhysicalMeasure001
open SourceActualTwoCapMeasurePartition
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open Geometry.GG02.Incoming809 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre GG28Construction
open P037IncomingAuxiliary P037IncomingGeometry P037OriginalFlat P039FlatSignedSource
open P043RotationFullOrderedSection P043RotationIncomingInverseSupport
open P043NativeMultiplierEnergy P043NativeTensorAlgebra NativeFiniteJets P043GlobalOrderedChannelEnergy

private theorem combine_right_energies {a₀ a₂ b₀ b₂ K : ℝ}
    (h₀ : a₀ ≤ K*b₀) (h₂ : a₂ ≤ K*b₂) :
    a₀ + (1/2 : ℝ)*a₂ ≤ K*(b₀ + (1/2 : ℝ)*b₂) := by
  calc
    _ ≤ K*b₀ + (1/2 : ℝ)*(K*b₂) :=
      add_le_add h₀ (mul_le_mul_of_nonneg_left h₂ (by norm_num))
    _ = _ := by ring

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega)
    (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
    (anchor : Circle) (hn : 0<n) (w : P037SameWitness.Paired x d n S hn anchor)
    (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
    [NeZero n] (D26 : GG26Data x d S hS hAb anchor)
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
      (fun _ => True))

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

open Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary SourceCapFilledHausdorff
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "X" => ActualOutgoingAuxiliaryPhysicalCap x d
local instance : MeasurableSpace N := borel _
local instance : BorelSpace N := ⟨rfl⟩
local instance : MeasurableSpace X := borel _
local instance : BorelSpace X := ⟨rfl⟩
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space X := outgoingAuxiliary_hausdorff x d
local notation "rate" => KnotHolonomy.P043OriginalWeight.effectiveRate
  (reducible := fun _ => True) (delta := S.delta)
local notation "mu" => (fun side : Bool => -rate side)
local notation "Q" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26
  (rate true) (-rate true)
local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR
local notation "basePart[" r "," η "]" =>
  P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR r
    (η).value (η).smooth (fun A z hz v => (η).covariant A z hz v)


local notation "old" => P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26
local notation "built" => capOld x d n S hS hAb anchor hn w pos hR

theorem right_bound :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ s : (CC).TargetCore,
      ‖(Q).targetInsertion 0 (rightTarget x d n S hS hAb anchor hn w pos hR s D26 (rate true))‖ ≤
        c * ‖(CC).targetInsertion 0 s‖ := by
  let bounds := P043GlobalAddedScalarBounds.actual_bounds x d n S hn anchor w hS 0
  let B := bounds.choose
  have hB := bounds.choose_spec.1
  have hb := bounds.choose_spec.2
  let c₀ := multiplierBudget 4 0 0 B
  let c₂ := multiplierBudget 4 2 0 B
  let c := c₀ + c₂
  have hc₀ : 0 ≤ c₀ := multiplierBudget_nonneg 4 0 0 hB
  have hc₂ : 0 ≤ c₂ := multiplierBudget_nonneg 4 2 0 hB
  have hc : 0 ≤ c := add_nonneg hc₀ hc₂
  have hc₀sq : c₀^2 ≤ c^2 :=
    (sq_le_sq₀ hc₀ hc).mpr (le_add_of_nonneg_right hc₂)
  have hc₂sq : c₂^2 ≤ c^2 :=
    (sq_le_sq₀ hc₂ hc).mpr (le_add_of_nonneg_left hc₀)
  refine ⟨c, hc, fun s => ?_⟩
  let η₀ := scalarData x d n S hS hAb anchor hn w pos hR s
  let η₂ := twoData x d n S hS hAb anchor hn w pos hR s
  let t : (Q).TargetCore := rightTarget x d n S hS hAb anchor hn w pos hR s D26 (rate true)
  let E₀ (a : Core CC 0) : ℝ := ∫ p, energy CC 0 0 a p ∂(CC).measure
  let E₂ (a : Core CC 2) : ℝ := ∫ p, energy CC 2 0 a p ∂(CC).measure
  let L₀ (a : Core Q 0) : ℝ := ∫ p, energy Q 0 0 a p ∂(Q).measure
  let L₂ (a : Core Q 2) : ℝ := ∫ p, energy Q 2 0 a p ∂(Q).measure
  let s₂ : Core CC 2 := P043NativeEnergyIntegration.targetTwo CC s.2
  let t₂ : Core Q 2 := P043NativeEnergyIntegration.targetTwo Q t.2
  have hRead : (old) t.1 = (built) η₀ ∧ (old) t₂ = (built) η₂ := by
    k036_done rightTarget_read x d n S hS hAb anchor hn w pos hR s D26 (rate true)
  have hBase₀ : basePart[0,η₀] = s.1 := by
    k036_done base_zero x d n S hS hAb anchor hn w pos hR s
  have hBase₂ : basePart[2,η₂] = s₂ := by
    k036_done base_two x d n S hS hAb anchor hn w pos hR s
  have hRank₀ := right_integral x d n S hn anchor w hS hAb pos hR D26 hphi mu 0 t.1 η₀ hRead.1
    0 B hB (fun j k hk i z hz => (hb j k hk i z hz).2)
  have hRank₂ := right_integral x d n S hn anchor w hS hAb pos hR D26 hphi mu 2 t₂ η₂ hRead.2
    0 B hB (fun j k hk i z hz => (hb j k hk i z hz).2)
  have h₀ : L₀ t.1 ≤ c₀^2 * E₀ s.1 :=
    le_of_le_of_eq hRank₀ (congrArg (fun a : Core CC 0 => c₀^2 * E₀ a) hBase₀)
  have h₂ : L₂ t₂ ≤ c₂^2 * E₂ s₂ :=
    le_of_le_of_eq hRank₂ (congrArg (fun a : Core CC 2 => c₂^2 * E₂ a) hBase₂)
  have hE₀ : 0 ≤ E₀ s.1 := integral_nonneg (energy_nonneg CC 0 0 s.1)
  have hE₂ : 0 ≤ E₂ s₂ := integral_nonneg (energy_nonneg CC 2 0 s₂)
  have hCombined := combine_right_energies
    (h₀.trans (mul_le_mul_of_nonneg_right hc₀sq hE₀))
    (h₂.trans (mul_le_mul_of_nonneg_right hc₂sq hE₂))
  have hLeft : ‖(Q).targetInsertion 0 t‖^2 = L₀ t.1 + (1/2 : ℝ)*L₂ t₂ :=
    P043GlobalOrderedChannelEnergy.target_norm_sq_split Q 0 t
  have hRight : ‖(CC).targetInsertion 0 s‖^2 = E₀ s.1 + (1/2 : ℝ)*E₂ s₂ :=
    P043GlobalOrderedChannelEnergy.target_norm_sq_split CC 0 s
  have hSq := le_of_eq_of_le hLeft
    (le_of_le_of_eq hCombined (congrArg (fun e : ℝ => c^2 * e) hRight.symm))
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
    (le_of_le_of_eq hSq (mul_pow c ‖(CC).targetInsertion 0 s‖ 2).symm)

#print axioms right_bound

end Knot036.SelectedOutput
end
