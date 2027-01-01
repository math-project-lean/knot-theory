import K036CapSquareReads
import NeckPieces
import OutputRoundtrip
import SelectedKeys
import CylinderToNativeCap
import LeftCapTarget

/-! Bounds for the original compact target restricted to the physical incoming cap. -/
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

private theorem combine_left_energies {a₀ a₂ b₀ b₂ K : ℝ}
    (h₀ : a₀ ≤ K*b₀) (h₂ : a₂ ≤ K*b₂) :
    a₀ + (1/2 : ℝ)*a₂ ≤ K*(b₀ + (1/2 : ℝ)*b₂) := by
  calc
    _ ≤ K*b₀ + (1/2 : ℝ)*(K*b₂) :=
      add_le_add h₀ (mul_le_mul_of_nonneg_left h₂ (by norm_num))
    _ = _ := by ring

private theorem left_channel_estimate.{u₁,v₁,u₂,v₂}
    (L : P036OriginalTargetDensity.OriginalNativeAnalyticChannel.{u₁,v₁})
    (R : P036OriginalTargetDensity.OriginalNativeAnalyticChannel.{u₂,v₂})
    (t : L.TargetCore) (s : R.TargetCore)
    (a₀ : Core L 0) (a₂ : Core L 2) (b₀ : Core R 0) (b₂ : Core R 2)
    (c₀ c₂ : ℝ) (hc₀ : 0 ≤ c₀) (hc₂ : 0 ≤ c₂)
    (ht : t.1 = a₀ ∧ P043NativeEnergyIntegration.targetTwo L t.2 = a₂)
    (hs₀ : b₀ = s.1) (hs₂ : b₂ = P043NativeEnergyIntegration.targetTwo R s.2)
    (h₀ : (∫ p, energy L 0 0 a₀ p ∂L.measure) ≤
      c₀^2 * (∫ p, energy R 0 0 b₀ p ∂R.measure))
    (h₂ : (∫ p, energy L 2 0 a₂ p ∂L.measure) ≤
      c₂^2 * (∫ p, energy R 2 0 b₂ p ∂R.measure)) :
    ‖L.targetInsertion 0 t‖ ≤ (c₀ + c₂) * ‖R.targetInsertion 0 s‖ := by
  have hc := add_nonneg hc₀ hc₂
  have hE₀ : 0 ≤ ∫ p, energy R 0 0 b₀ p ∂R.measure :=
    integral_nonneg (energy_nonneg R 0 0 b₀)
  have hE₂ : 0 ≤ ∫ p, energy R 2 0 b₂ p ∂R.measure :=
    integral_nonneg (energy_nonneg R 2 0 b₂)
  have h := combine_left_energies
    (h₀.trans (mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ hc₀ hc).mpr (le_add_of_nonneg_right hc₂)) hE₀))
    (h₂.trans (mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ hc₂ hc).mpr (le_add_of_nonneg_left hc₀)) hE₂))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  rw [mul_pow, target_norm_sq_split L 0 t, target_norm_sq_split R 0 s,
    ht.1, ht.2, ← hs₀, ← hs₂]
  exact h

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
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩
local instance : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩

local notation "rate" => KnotHolonomy.P043OriginalWeight.effectiveRate
  (reducible := fun _ => True) (delta := S.delta)
local notation "mu" => (fun side : Bool => -rate side)
local notation "Q" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26
  (rate false) (-rate false)
local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
local notation "Krad" => P043RotationIncomingInverseSupport.supportSet x d n S hn anchor w.B
local notation "Aq" => P043IncomingPhysicalAtlas.atlas x d n
local notation "Kphys" => (Aq).projection () '' Krad
local notation "D7" j:arg => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j:arg => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j
local notation "leftPart[" η "]" =>
  capLeft x d n S hS hAb anchor hn w pos hR η D26 leftCenter
local notation "basePart[" r "," η "]" =>
  P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR r
    (η).value (η).smooth (fun A z hz v => (η).covariant A z hz v)


private theorem left_energy_off {r : ℕ} (η : Data (QF) r) (m : ℕ)
    (p : (Q).Base) (hp : p ∉ range (capPoint x d)) :
    energy Q r m leftPart[η] p = 0 := by
  have hK : IsCompact Kphys :=
    (P043RotationIncomingInverseSupport.supportSet_compact x d n S hn anchor w.B).image
      (P043IncomingPhysicalAtlas.cover x d n).projection_continuous
  apply P043GlobalOrderedChannelEnergy.energy_zero Q r m leftPart[η] Kphys hK
  · intro i z _ hz
    have hnotrad : z ∉ Krad := by
      intro h
      apply hz
      cases i
      exact ⟨z, h, rfl⟩
    cases i
    k036_done P043RotationIncomingCompactInverse.value_zero n x d S hS hAb anchor hn
      w.Q.D7.charts.beta (QF) η leftCenter g Krad
      (cutoff_zero x d n S hn anchor w.B leftCenter) z hnotrad
  · intro h
    exact hp (P043GlobalIncomingInverseBound.support_cap x d n S hn anchor w leftCenter h)


private theorem left_rank_integral {r : ℕ} (η : Data (QF) r) (m : ℕ) (B : ℝ)
    (hB : 0 ≤ B)
    (hb : ∀ j k, k ≤ m → ∀ i z, z ∈ (D7 j).native.domain i →
      coefficientL1 (Geometry.GG37.nativeMetricFrame (D7 j).native (D8 j).metric i z)
        (P043NativeScalarJets.field (D7 j).native (D8 j).metric g k i z) ≤ B) :
    (∫ p, energy Q r m leftPart[η] p ∂(Q).measure) ≤
      (multiplierBudget 4 r m B)^2 * (∫ p, energy CC r m basePart[r,η] p ∂(CC).measure) := by
  k036_done P043GlobalCompactIncomingInverseEnergy.integral_bound
    x d n S hn anchor w hS hAb pos hR D26 hphi mu r leftPart[η]
    η.value η.smooth (fun A z hz v => η.covariant A z hz v)
    (fun j z hz v => left_read x d n S hS hAb anchor hn w pos hR D26 η leftCenter j z hz v)
    m B hB hb (left_energy_off x d n S hS hAb anchor hn w pos hR D26 η m)


/-- The physical left target is bounded at order zero by its original compact target. -/
theorem left_bound :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ s : (CC).TargetCore,
      ‖(Q).targetInsertion 0 (leftTarget x d n S hS hAb anchor hn w pos hR s D26 (rate false))‖ ≤
        c * ‖(CC).targetInsertion 0 s‖ := by
  have bounds := P043GlobalAddedScalarBounds.actual_bounds x d n S hn anchor w hS 0
  let B : ℝ := bounds.choose
  have hB : 0 ≤ B := bounds.choose_spec.1
  have hb : ∀ j (k : ℕ), k ≤ 0 → ∀ i z, z ∈ (D7 j).native.domain i →
      coefficientL1 (Geometry.GG37.nativeMetricFrame (D7 j).native (D8 j).metric i z)
        (P043NativeScalarJets.field (D7 j).native (D8 j).metric g k i z) ≤ B := by
    intro j k hk i z hz
    k036_done (bounds.choose_spec.2 j k hk i z hz).2
  let c₀ := multiplierBudget 4 0 0 B
  let c₂ := multiplierBudget 4 2 0 B
  let c := c₀ + c₂
  have hc₀ : 0 ≤ c₀ := multiplierBudget_nonneg 4 0 0 hB
  have hc₂ : 0 ≤ c₂ := multiplierBudget_nonneg 4 2 0 hB
  have hc : 0 ≤ c := add_nonneg hc₀ hc₂
  refine ⟨c, hc, fun s => ?_⟩
  let η₀ := scalarData x d n S hS hAb anchor hn w pos hR s
  let η₂ := twoData x d n S hS hAb anchor hn w pos hR s
  let t : (Q).TargetCore := leftTarget x d n S hS hAb anchor hn w pos hR s D26 (rate false)
  let s₂ : Core CC 2 := P043NativeEnergyIntegration.targetTwo CC s.2
  let t₂ : Core Q 2 := P043NativeEnergyIntegration.targetTwo Q t.2
  have hRead : t.1 = leftPart[η₀] ∧ t₂ = leftPart[η₂] := by
    k036_done leftTarget_read x d n S hS hAb anchor hn w pos hR s D26 (rate false)
  have hBase₀ : basePart[0,η₀] = s.1 := by
    k036_done base_zero x d n S hS hAb anchor hn w pos hR s
  have hBase₂ : basePart[2,η₂] = s₂ := by
    k036_done base_two x d n S hS hAb anchor hn w pos hR s
  have hRank₀ := left_rank_integral x d n S hS hAb anchor hn w pos hR D26 hphi η₀
    0 B hB hb
  have hRank₂ := left_rank_integral x d n S hS hAb anchor hn w pos hR D26 hphi η₂
    0 B hB hb
  k036_bind (left_channel_estimate (Q) (CC) t s leftPart[η₀] leftPart[η₂]
    basePart[0,η₀] basePart[2,η₂] c₀ c₂)
    from_slots [hc₀, hc₂, hRead, hBase₀, hBase₂, hRank₀, hRank₂]

#print axioms left_bound

end Knot036.SelectedOutput
end
