import K036ExplicitApplication
import OutputRoundtrip
import SelectedKeys
import RetainTargetInverse

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 9600

open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace Knot036.SelectedOutput
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P026SelectedFamilyBundle
open P037OriginalSourceSections P043RotationFullOrderedSection
open P043NativeTensorAlgebra P043NativeMultiplierEnergy NativeFiniteJets NativeTargetJets
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualTwoCapCompact001
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
  (retainedOriginalAmbientPoint)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P036OriginalTargetDensity P043RotationPhysicalCutoff
attribute [local instance] NativeSobolevCompletion.completedCoreNormedGroup

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0 < n) (w : P037SameWitness.Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace

variable {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool → ℝ)

local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR
local notation "βeq" => w.Q.betaEq.trans (w.beta_eq.trans w.B.same_beta.symm)
local notation "cutA" => tsupport (thetaA x d n S hn anchor w.B)
local notation "D7" j => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j


private theorem retained_support :
    cutA ⊆ range (retainedOriginalAmbientPoint x d S.completion w.B.gamma) := by
  intro p hp
  have hpiece := P043RotationTensorInverseFactory.support_originalPiece x d n S hn anchor w.B hp
  have hheight := P043RotationTensorInverseFactory.support_height x d n S hn anchor w.B p hp
  refine ⟨⟨⟨p, hpiece⟩, ?_⟩, rfl⟩
  change KnotHolonomy.ContractRevision20261020.PositiveWeightSupply.actualAttachedTime d.disk p <
    2 + w.B.gamma
  have hgamma : 0 < w.B.gamma := w.B.gamma_pos
  linarith


private theorem retained_ordered_integral
    {r : ℕ} (t : P043RotationFullOrderedSection.Data (QF) r)
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) r)
    (m : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ j k, k ≤ m → ∀ i z, z ∈ (D7 j).native.domain i →
      coefficientL1 (Geometry.GG37.nativeMetricFrame (D7 j).native (D8 j).metric i z)
        (P043NativeScalarJets.field (D7 j).native (D8 j).metric
          (fC x d n S hn anchor w.B) k i z) ≤ B) :
    (∫ p, (k036_call (P043OriginalEnergyReadback.energy S hS R m)
        [k036_call (@retain.{u} x d n S hS hAb anchor hn w pos hR) [r, t, R]]) p ∂originalFullMeasure S) ≤
      (multiplierBudget 4 r m B) ^ 2 *
        ∫ p, (k036_call (P043GlobalOrderedChannelEnergy.energy (CC) r m)
          [k036_call (P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR)
          [r, t.value, t.smooth,
           fun {i j : Normalized809Index x d n S} => t.covariant (i := i) (j := j)]]) p ∂(CC).measure := by
  let a := k036_call (@retain.{u} x d n S hS hAb anchor hn w pos hR) [r, t, R]
  have hread (j : P026NoncapBundle.Index x d n S) (z : E4)
      (hz : z ∈ (normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).domain) :
      k036_call (@P043RotationNoncap.ordered x d n S) [r, R, a, j, z] =
        fC x d n S hn anchor w.B
          ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).projection z) •
          t.value (.inr (.inr j)) z := by
    apply ContinuousMultilinearMap.ext
    intro v
    have heq : w.Q.D7.charts.beta = w.B.D.charts.beta := (βeq)
    have hdomain := congrArg (fun β : ℝ =>
      z ∈ (normalized809Family x d n S hn β (.inr (.inr j))).domain) heq
    have hz' : z ∈ (normalized809Family x d n S hn w.B.D.charts.beta (.inr (.inr j))).domain :=
      hdomain.mp hz
    have h := k036_call (@noncap_read.{u} x d n S hS hAb anchor hn w pos hR) [r, t, R, j, z, hz', v]
    have hproj := congrArg (fun β : ℝ =>
      (normalized809Family x d n S hn β (.inr (.inr j))).projection z) heq
    have hval := congrArg (fun p : ActualTwoCapAttachment x d S.completion =>
      fC x d n S hn anchor w.B p • t.value (.inr (.inr j)) z v) hproj.symm
    k036_done h.trans hval
  have hzero (j : OriginalNativeChart S) (z : E4)
      (hz : z ∈ (originalNativeAtlas S).domain j) (hp : originalNativeProjection S j z ∉ cutA) :
      a.val j z = 0 := by
    k036_bind (@P043RotationTensorInverseFactory.core_zero.{u} x d n S hn anchor w.B
      (P043RotationBetaTransport.family (βeq) (QF)) r)
      from_slots [P043RotationBetaTransport.ordered (βeq) (QF) t,
        (@family_noncap.{u} x d n S hS hAb anchor hn w pos hR), R, j, z, hz, hp]
  k036_bind (P043GlobalOriginalInverseEnergy.integral_bound x d n S hn anchor w hS hAb pos hR hphi mu)
    from_slots [r, t.value, t.smooth,
      fun {i j : Normalized809Index x d n S} => t.covariant (i := i) (j := j),
      R, a, hread, cutA, P043RotationTensorInverseFactory.support_compact x d n S hn anchor w.B,
      hzero, retained_support x d n S anchor hn w, m, B, hB, hb]

variable (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)

open KnotHolonomy.P036OriginalTargetSpace KnotHolonomy.P036OriginalGlobalNormalization

local notation "H" => KnotHolonomy.P036OriginalNativeHodgeData.hodge S hS

local instance retainedTargetGroup (m : ℕ) :
    NormedAddCommGroup (targetSobolev S hS m R0 Ra R2 (H)) :=
  NativeSobolevCompletion.completedCoreNormedGroup (targetForm S hS m R0 Ra R2 (H))


private theorem retained_original_sq (a : Analytic.A07.targetCore S hS R0 Ra) (m : ℕ) :
    ‖KnotHolonomy.P036OriginalTargetSpace.completionInsertion S hS m R0 Ra R2 (H) a‖ ^ 2 =
      (∫ p, (k036_call (P043OriginalEnergyReadback.energy S hS R0 m) [a.1]) p ∂originalFullMeasure S) +
        (1 / 2 : ℝ) *
          ∫ p, (k036_call (P043OriginalEnergyReadback.energy S hS R2 m)
            [alternatingCoreToOrdered Ra R2 a.2.val]) p ∂originalFullMeasure S := by
  k036_bind (KnotHolonomy.P036OriginalTargetSpace.completionInsertion_norm_sq S hS m)
    from_slots [R0, Ra, R2, H, a]

private theorem add_half_mul {a₀ a₂ b₀ b₂ L : ℝ}
    (h₀ : a₀ ≤ L * b₀) (h₂ : a₂ ≤ L * b₂) :
    a₀ + (1 / 2 : ℝ) * a₂ ≤ L * (b₀ + (1 / 2 : ℝ) * b₂) := by
  calc
    _ ≤ L * b₀ + (1 / 2 : ℝ) * (L * b₂) :=
      add_le_add h₀ (mul_le_mul_of_nonneg_left h₂ (by norm_num))
    _ = _ := by ring


private theorem combine_energy_bounds {a b C0 C2 a₀ a₂ b₀ b₂ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hC0 : 0 ≤ C0) (hC2 : 0 ≤ C2)
    (hpos0 : 0 ≤ b₀) (hpos2 : 0 ≤ b₂)
    (h0 : a₀ ≤ C0 ^ 2 * b₀) (h2 : a₂ ≤ C2 ^ 2 * b₂)
    (hOriginal : a ^ 2 = a₀ + (1 / 2 : ℝ) * a₂)
    (hCompact : b ^ 2 = b₀ + (1 / 2 : ℝ) * b₂) :
    a ≤ (C0 + C2) * b := by
  have hC := add_nonneg hC0 hC2
  have h0' := h0.trans (mul_le_mul_of_nonneg_right
    ((sq_le_sq₀ hC0 hC).mpr (le_add_of_nonneg_right hC2)) hpos0)
  have h2' := h2.trans (mul_le_mul_of_nonneg_right
    ((sq_le_sq₀ hC2 hC).mpr (le_add_of_nonneg_left hC0)) hpos2)
  exact (sq_le_sq₀ ha (mul_nonneg hC hb)).mp
    (hOriginal.trans_le ((add_half_mul h0' h2').trans_eq
      ((congrArg (fun v : ℝ => (C0 + C2) ^ 2 * v) hCompact.symm).trans
        (mul_pow (C0 + C2) b 2).symm)))


theorem retained_bound :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ s : (CC).TargetCore,
      ‖KnotHolonomy.P036OriginalTargetSpace.completionInsertion S hS 0 R0 Ra R2 (H)
        (k036_call (fromClosed x d n S hS hAb anchor hn w pos hR) [s, R0, Ra, R2])‖ ≤
      c * ‖(CC).targetInsertion 0 s‖ := by
  have bounds := P043GlobalAddedScalarBounds.actual_bounds x d n S hn anchor w hS 0
  let B : ℝ := bounds.choose
  have hB : 0 ≤ B := bounds.choose_spec.1
  have hb : ∀ j (k : ℕ), k ≤ 0 → ∀ i z, z ∈ (D7 j).native.domain i →
      coefficientL1 (Geometry.GG37.nativeMetricFrame (D7 j).native (D8 j).metric i z)
        (P043NativeScalarJets.field (D7 j).native (D8 j).metric
          (fC x d n S hn anchor w.B) k i z) ≤ B := by
    intro j k hk i z hz
    k036_done (bounds.choose_spec.2 j k hk i z hz).1
  let C0 := multiplierBudget 4 0 0 B
  let C2 := multiplierBudget 4 2 0 B
  have hC0 : 0 ≤ C0 := multiplierBudget_nonneg 4 0 0 hB
  have hC2 : 0 ≤ C2 := multiplierBudget_nonneg 4 2 0 hB
  have hC : 0 ≤ C0 + C2 := add_nonneg hC0 hC2
  refine ⟨C0 + C2, hC, ?_⟩
  intro s
  let t0 := k036_call (scalarData x d n S hS hAb anchor hn w pos hR) [s]
  let t2 := k036_call (twoData x d n S hS hAb anchor hn w pos hR) [s]
  let a0 := k036_call (@retain.{u} x d n S hS hAb anchor hn w pos hR) [0, t0, R0]
  let a2 := k036_call (@retain.{u} x d n S hS hAb anchor hn w pos hR) [2, t2, R2]
  let a := k036_call (fromClosed x d n S hS hAb anchor hn w pos hR) [s, R0, Ra, R2]
  let compact0 (q : P043GlobalOrderedChannelEnergy.Core (CC) 0) : ℝ :=
    ∫ p, (k036_call (P043GlobalOrderedChannelEnergy.energy (CC) 0 0) [q]) p ∂(CC).measure
  let compact2 (q : P043GlobalOrderedChannelEnergy.Core (CC) 2) : ℝ :=
    ∫ p, (k036_call (P043GlobalOrderedChannelEnergy.energy (CC) 2 0) [q]) p ∂(CC).measure
  let orig0 (q : OriginalCore S 0 R0) : ℝ :=
    ∫ p, P043OriginalEnergyReadback.energy S hS R0 0 q p ∂originalFullMeasure S
  let orig2 (q : OriginalCore S 2 R2) : ℝ :=
    ∫ p, P043OriginalEnergyReadback.energy S hS R2 0 q p ∂originalFullMeasure S
  let s2 := P043NativeEnergyIntegration.targetTwo (CC) s.2
  have hKey0 :
      k036_call (P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR)
          [0, t0.value, t0.smooth,
           fun {i j : Normalized809Index x d n S} => t0.covariant (i := i) (j := j)] = s.1 := by
    k036_done base_zero x d n S hS hAb anchor hn w pos hR s
  have hKey2 :
      k036_call (P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR)
          [2, t2.value, t2.smooth,
           fun {i j : Normalized809Index x d n S} => t2.covariant (i := i) (j := j)] = s2 := by
    k036_done base_two x d n S hS hAb anchor hn w pos hR s
  have hRaw0 := k036_call (retained_ordered_integral (r := 0) x d n S hS hAb anchor hn w pos hR hphi mu)
    [t0, R0, 0, B, hB, hb]
  have hRaw2 := k036_call (retained_ordered_integral (r := 2) x d n S hS hAb anchor hn w pos hR hphi mu)
    [t2, R2, 0, B, hB, hb]
  have h0 : orig0 a0 ≤ C0 ^ 2 * compact0 s.1 := by
    k036_done le_of_le_of_eq hRaw0 (congrArg (fun q => C0 ^ 2 * compact0 q) hKey0)
  have h2 : orig2 a2 ≤ C2 ^ 2 * compact2 s2 := by
    k036_done le_of_le_of_eq hRaw2 (congrArg (fun q => C2 ^ 2 * compact2 q) hKey2)
  have hpos0 : 0 ≤ compact0 s.1 :=
    integral_nonneg (P043GlobalOrderedChannelEnergy.energy_nonneg (CC) 0 0 s.1)
  have hpos2 : 0 ≤ compact2 s2 :=
    integral_nonneg (P043GlobalOrderedChannelEnergy.energy_nonneg (CC) 2 0 s2)
  have ha0 : a.1 = a0 := by
    k036_done k036_call (scalar_fromClosed x d n S hS hAb anchor hn w pos hR) [s, R0, Ra, R2]
  have ha2 : alternatingCoreToOrdered Ra R2 a.2.val = a2 := by
    k036_done k036_call (two_fromClosed x d n S hS hAb anchor hn w pos hR) [s, R0, Ra, R2]
  have hOriginal : ‖KnotHolonomy.P036OriginalTargetSpace.completionInsertion S hS 0 R0 Ra R2 (H) a‖ ^ 2 =
      orig0 a0 + (1 / 2 : ℝ) * orig2 a2 := by
    k036_done (k036_call (retained_original_sq x d n S hS) [R0, Ra, R2, a, 0]).trans
      (congrArg₂ (fun q v : ℝ => q + (1 / 2 : ℝ) * v) (congrArg orig0 ha0) (congrArg orig2 ha2))
  have hCompact : ‖(CC).targetInsertion 0 s‖ ^ 2 =
      compact0 s.1 + (1 / 2 : ℝ) * compact2 s2 := by
    k036_done k036_call (P043GlobalOrderedChannelEnergy.target_norm_sq_split (CC) 0) [s]
  have ha := norm_nonneg
    (KnotHolonomy.P036OriginalTargetSpace.completionInsertion S hS 0 R0 Ra R2 (H) a)
  have hs := norm_nonneg ((CC).targetInsertion 0 s)
  k036_bind (@combine_energy_bounds
    ‖KnotHolonomy.P036OriginalTargetSpace.completionInsertion S hS 0 R0 Ra R2 (H) a‖
    ‖(CC).targetInsertion 0 s‖ C0 C2 (orig0 a0) (orig2 a2) (compact0 s.1) (compact2 s2))
    from_slots [ha, hs, hC0, hC2, hpos0, hpos2, h0, h2, hOriginal, hCompact]

#print axioms retained_bound

end Knot036.SelectedOutput
end
