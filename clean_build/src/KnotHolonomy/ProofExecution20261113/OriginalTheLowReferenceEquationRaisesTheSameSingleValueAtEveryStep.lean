import KnotHolonomy.ProofExecution20261113.OriginalTheTwoSpacetimeEndsAndOneCompactCoreRecoverEveryHigherValue
import Pro002V004.EndHigherSplit20261204V001.Part16

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000
set_option linter.style.haveILetI false

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113.OriginalOneCompactLiftWithEveryFiniteActualJetEntersTheOriginalCore

open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
set_option backward.isDefEq.respectTransparency.types false

open KnotHolonomy.Dots.Development
open OriginalASDSelectedSourceUsesItsActualFrames
open Pro002V004.OriginalEndHigherNativeGain
open KnotHolonomy.ProofExecution20261113.OriginalTheTwoSpacetimeEndsAndOneCompactCoreRecoverEveryHigherValue

namespace KnotHolonomy.ProofExecution20261113.OriginalTheLowReferenceEquationRaisesTheSameSingleValueAtEveryStep

universe u

/-- The low-order equation supplies the two actual end vectors. The
interior is supplied by the same smooth tensor at the new order. -/
theorem the_low_reference_equation_raises_the_same_single_value_at_every_step :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  let μ := S.measure
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  0 < ν → S.GeometryConditions →
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let U := Model 4
  let Tan := TangentSpace (𝓡 4) (M := P)
  let FiberMap := F →L[ℝ] F
  let TangentMap := U →L[ℝ] U
  (∀ a : P,
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W a).symmL ℝ q)) ∧
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W q).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt U Tan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt U Tan a).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt U Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt U Tan q).symmL ℝ q))) →
  ∀ Z : ASDAdjoint.CovariantTensor E 1,
    CovariantSobolev.SmoothTensor F Z →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 Z →
  ∀ (n : ℕ) (V : Fin n → Set P) (χ : (Fin n ⊕ Bool) → P → ℝ),
    (∀ i, IsCompact (closure ((fun p : P => p.val) '' V i))) →
    (∀ i, tsupport (χ (.inl i)) ⊆ V i) →
    (∀ p : P, (∑ i : Fin n ⊕ Bool, (χ i p) ^ 2) = 1) →
    (∀ e : Bool, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (χ (.inr e))) →
    (∀ e : Bool, ASDDomains.OrbifoldScalar E S.atlas (χ (.inr e))) →
    let val := fun p : P =>
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
        F g p ASDDomains.coefficientBasis (Z p)
    let X := fun l : ℕ => ASDDomains.Sobolev E J S.atlas g μ A.val.val D 1 l
    ActualSourceFrameReads S →
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e, IsOpen (endRegion e)) →
      (∀ e q, q ∈ endRegion e ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := d) e z ∉
            Set.range (Completion.surfaceMap d)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ (e : Bool) (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := d) e z ∉
          Set.range (Completion.surfaceMap d)),
        1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      (∀ e, tsupport (χ (.inr e)) ⊆ endRegion e) →
      (∀ e q, q ∈ endRegion e →
        χ (.inr e) q = Real.sin ((Real.pi/2)*Real.smoothTransition (r e q-2))) →
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
      ((SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1) →
      ((TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1) →
    ∀ (Pref : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
    ∀ (k : ℕ) (hk : 1 ≤ k)
      (old : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 k)
      (x : SX),
      x.val = actualOriginalJetRestriction S 1 1 k hk old.val →
    ∀ (f0 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 0 k)
      (f2 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 2 k),
      (Pref x).val = WithLp.toLp 2
        (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) f0.val,
         actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) f2.val) →
      (⇑(old.val 0) =ᵐ[μ] val) →
      ∃ z : X (k + 1), ⇑(z.val 0) =ᵐ[μ] val := by
  intro K d ν omega S G P E J g A D μ
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  intro hν hGeom _F _W _U _Tan _FiberMap _TangentMap hBorel Z hZ hOrb
    n V χ hCompact hSupp hSum hSmooth hScalar val _X
    hFrame isR hReg endRegion r hOpen hRegion hr hSupport hProfile
    SX TY hSX hTY Pref hPref k hk old x hLow f0 f2 hForcing hOld
  obtain ⟨highEnd, hHigh⟩ :=
    same_original_reference_equation_lifts_both_actual_end_cutoffs_one_order
      S hFrame hGeom hν isR hReg endRegion r hOpen hRegion hr (fun e => χ (.inr e))
      hSupport hProfile SX TY hSX hTY Pref hPref k hk old x hLow f0 f2 hForcing
  have hRead (e : Bool) :
      ⇑((highEnd e).val 0) =ᵐ[μ] fun p => (χ (.inr e) p) ^ 2 • val p := by
    filter_upwards [hHigh e, hOld] with p hp hOriginal
    change (highEnd e).val 0 p = (χ (.inr e) p) ^ 2 • old.val 0 p at hp
    change (highEnd e).val 0 p = (χ (.inr e) p) ^ 2 • val p
    rw [hp, hOriginal]
  obtain ⟨_b, _, _, hAssemble⟩ :=
    the_two_spacetime_ends_and_one_compact_core_recover_every_higher_value
      S hν hGeom hBorel Z hZ hOrb n V χ hCompact hSupp hSum hSmooth hScalar (k + 1)
  obtain ⟨z, _, hz⟩ := hAssemble highEnd hRead
  exact ⟨z, hz⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  let μ := S.measure
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  0 < ν → S.GeometryConditions →
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let U := Model 4
  let Tan := TangentSpace (𝓡 4) (M := P)
  let FiberMap := F →L[ℝ] F
  let TangentMap := U →L[ℝ] U
  (∀ a : P,
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W a).symmL ℝ q)) ∧
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W q).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt U Tan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt U Tan a).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt U Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt U Tan q).symmL ℝ q))) →
  ∀ Z : ASDAdjoint.CovariantTensor E 1,
    CovariantSobolev.SmoothTensor F Z →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 Z →
  ∀ (n : ℕ) (V : Fin n → Set P) (χ : (Fin n ⊕ Bool) → P → ℝ),
    (∀ i, IsCompact (closure ((fun p : P => p.val) '' V i))) →
    (∀ i, tsupport (χ (.inl i)) ⊆ V i) →
    (∀ p : P, (∑ i : Fin n ⊕ Bool, (χ i p) ^ 2) = 1) →
    (∀ e : Bool, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (χ (.inr e))) →
    (∀ e : Bool, ASDDomains.OrbifoldScalar E S.atlas (χ (.inr e))) →
    let val := fun p : P =>
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
        F g p ASDDomains.coefficientBasis (Z p)
    let X := fun l : ℕ => ASDDomains.Sobolev E J S.atlas g μ A.val.val D 1 l
    ActualSourceFrameReads S →
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e, IsOpen (endRegion e)) →
      (∀ e q, q ∈ endRegion e ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := d) e z ∉
            Set.range (Completion.surfaceMap d)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ (e : Bool) (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := d) e z ∉
          Set.range (Completion.surfaceMap d)),
        1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      (∀ e, tsupport (χ (.inr e)) ⊆ endRegion e) →
      (∀ e q, q ∈ endRegion e →
        χ (.inr e) q = Real.sin ((Real.pi/2)*Real.smoothTransition (r e q-2))) →
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
      ((SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1) →
      ((TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1) →
    ∀ (Pref : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
    ∀ (k : ℕ) (hk : 1 ≤ k)
      (old : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 k)
      (x : SX),
      x.val = actualOriginalJetRestriction S 1 1 k hk old.val →
    ∀ (f0 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 0 k)
      (f2 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 2 k),
      (Pref x).val = WithLp.toLp 2
        (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) f0.val,
         actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) f2.val) →
      (⇑(old.val 0) =ᵐ[μ] val) →
      ∃ z : X (k + 1), ⇑(z.val 0) =ᵐ[μ] val := the_low_reference_equation_raises_the_same_single_value_at_every_step.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheLowReferenceEquationRaisesTheSameSingleValueAtEveryStep
