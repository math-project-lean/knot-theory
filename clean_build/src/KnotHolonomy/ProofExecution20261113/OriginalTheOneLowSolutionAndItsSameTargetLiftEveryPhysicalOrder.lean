import KnotHolonomy.ProofExecution20261113.OriginalTheLowReferenceEquationRaisesTheSameSingleValueAtEveryStep
import KnotHolonomy.ProofExecution20261113.OriginalEqualityOnAnyOpenSetDeterminesEveryUnweightedSlotAndAllFourActualOperatorReads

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
open OriginalTheLowReferenceEquationRaisesTheSameSingleValueAtEveryStep
open OriginalEqualityOnAnyOpenSetDeterminesEveryUnweightedSlotAndAllFourActualOperatorReads

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOneLowSolutionAndItsSameTargetLiftEveryPhysicalOrder

universe u

/-- The zero-order space has only one slot, so equality of its actual
Lp representatives suffices even for a restriction from an arbitrary order. -/
private theorem zero_order_restriction_from_one_read :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    ∀ (p k : ℕ) (a : ASDDomains.JetSpace μ p 0) (b : ASDDomains.JetSpace μ p k),
      (⇑(b 0) =ᵐ[μ] ⇑(a 0)) →
      a = actualOriginalJetRestriction S p 0 k (Nat.zero_le k) b := by
  intro K d ν omega S P
  letI : MeasurableSpace P := borel P
  intro μ p k a b h
  have hv : actualOriginalJetRestriction S p 0 k (Nat.zero_le k) b 0 = b 0 := by
    rw [actual_original_jet_restriction_value]
    rfl
  apply WithLp.ofLp_injective 2
  funext i
  have hi : i = 0 := by
    apply Fin.ext
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
  subst i
  change a 0 = actualOriginalJetRestriction S p 0 k (Nat.zero_le k) b 0
  exact (Lp.ext h.symm).trans hv.symm

/-- Use the two cores underlying this specific target, retaining their
higher slots and matching their zero restrictions to the prescribed pair. -/
private theorem forcing_from_the_same_target_core :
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
  ∀ (k : ℕ) (t : ASDLinearization.TargetSpace μ 1)
    (y : ASDLinearization.TargetSpace μ (k + 1)),
    y ∈ ASDLinearization.TargetCoreSet E J S.atlas g μ A D (k + 1) →
    (⇑((WithLp.ofLp y).1 0) =ᵐ[μ] ⇑((WithLp.ofLp t).1 0)) →
    (⇑((WithLp.ofLp y).2 0) =ᵐ[μ] ⇑((WithLp.ofLp t).2 0)) →
    ∃ (f0 : ASDDomains.Sobolev E J S.atlas g μ A.val.val D 0 k)
      (f2 : ASDDomains.Sobolev E J S.atlas g μ A.val.val D 2 k),
      t = WithLp.toLp 2
        (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) f0.val,
         actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) f2.val) := by
  intro K d ν omega S G P E J g A D μ
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  intro k t y hy h0 h2
  obtain ⟨b0, b2, _F, heq, _⟩ := hy
  let f0 : ASDDomains.Sobolev E J S.atlas g μ A.val.val D 0 k :=
    ASDDomains.ofCore E J S.atlas g μ A.val.val D 0 k b0
  let f2 : ASDDomains.Sobolev E J S.atlas g μ A.val.val D 2 k :=
    ASDDomains.ofCore E J S.atlas g μ A.val.val D 2 k b2
  have hPair : y = WithLp.toLp 2 (f0.val, f2.val) := heq
  rw [hPair] at h0 h2
  refine ⟨f0, f2, ?_⟩
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact zero_order_restriction_from_one_read S 0 k (WithLp.ofLp t).1 f0.val h0
  · exact zero_order_restriction_from_one_read S 2 k (WithLp.ofLp t).2 f2.val h2

/-- Both low jets are genuine Sobolev jets. On the whole open complement
the common physical value therefore identifies even their derivative slots. -/
private theorem same_low_jet_of_same_value :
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
  S.GeometryConditions →
  let X := fun l : ℕ => ASDDomains.Sobolev E J S.atlas g μ A.val.val D 1 l
  ∀ (a : X 1) (l : ℕ) (hl : 1 ≤ l) (z : X l),
    (⇑(a.val 0) =ᵐ[μ] ⇑(z.val 0)) →
    a.val = actualOriginalJetRestriction S 1 1 l hl z.val := by
  intro K d ν omega S G P E J g A D μ
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  intro hGeom X a l hl z h
  let b : X 1 :=
    ⟨actualOriginalJetRestriction S 1 1 l hl z.val,
      actual_original_jet_restriction_maps_sobolev_set S 1 1 l hl z.val z.property⟩
  have hv : b.val 0 = z.val 0 := by
    change actualOriginalJetRestriction S 1 1 l hl z.val 0 = z.val 0
    rw [actual_original_jet_restriction_value]
    rfl
  have hRead : ∀ᵐ q ∂μ.restrict Set.univ, a.val 0 q = b.val 0 q := by
    rw [Measure.restrict_univ, hv]
    exact h
  have hSlots :=
    (the_open_physical_value_in_its_four_true_metric_directions_determines_every_native_jet_on_that_same_set
      S hGeom Set.univ isOpen_univ).1 1 1 a b hRead
  change a.val = b.val
  apply WithLp.ofLp_injective 2
  funext i
  change a.val i = b.val i
  apply Lp.ext
  have hi : ∀ᵐ q ∂μ.restrict Set.univ, a.val i q = b.val i q := hSlots i
  rw [Measure.restrict_univ] at hi
  exact hi

theorem the_one_low_solution_and_its_same_target_lift_every_physical_order :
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
    ∀ x : SX, (⇑(x.val 0) =ᵐ[μ] val) →
      (∀ k : ℕ, 1 ≤ k → ∃ y : ASDLinearization.TargetSpace μ (k + 1),
        y ∈ ASDLinearization.TargetCoreSet E J S.atlas g μ A D (k + 1) ∧
        (⇑((WithLp.ofLp y).1 0) =ᵐ[μ] ⇑((WithLp.ofLp (Pref x).val).1 0)) ∧
        (⇑((WithLp.ofLp y).2 0) =ᵐ[μ] ⇑((WithLp.ofLp (Pref x).val).2 0))) →
      ∀ (l : ℕ) (hl : 1 ≤ l), ∃ z : X l,
        (⇑(z.val 0) =ᵐ[μ] val) ∧
        x.val = actualOriginalJetRestriction S 1 1 l hl z.val := by
  intro K d ν omega S G P E J g A D μ
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  intro hν hGeom _F _W _U _Tan _FiberMap _TangentMap hBorel Z hZ hOrb
    n V χ hCompact hSupp hSum hSmooth hScalar val X
    hFrame isR hReg endRegion r hOpen hRegion hr hSupport hProfile
    SX TY hSX hTY Pref hPref x hx hTargets
  have hxMem : x.val ∈ ASDLinearization.SourceSet E J S.atlas g μ A D 1 := by
    rw [← hSX]
    exact x.property
  let a : X 1 := ⟨x.val, hxMem⟩
  have hLow (l : ℕ) (hl : 1 ≤ l) (z : X l) (hz : ⇑(z.val 0) =ᵐ[μ] val) :
      x.val = actualOriginalJetRestriction S 1 1 l hl z.val :=
    same_low_jet_of_same_value S hGeom a l hl z (hx.trans hz.symm)
  intro l hl
  induction l, hl using Nat.le_induction with
  | base =>
    exact ⟨a, hx, hLow 1 le_rfl a hx⟩
  | succ k hk ih =>
    obtain ⟨old, hOld, hRestriction⟩ := ih
    obtain ⟨y, hy, hy0, hy2⟩ := hTargets k hk
    obtain ⟨f0, f2, hForcing⟩ :=
      forcing_from_the_same_target_core S k (Pref x).val y hy hy0 hy2
    obtain ⟨z, hz⟩ :=
      the_low_reference_equation_raises_the_same_single_value_at_every_step
        S hν hGeom hBorel Z hZ hOrb n V χ hCompact hSupp hSum hSmooth hScalar
        hFrame isR hReg endRegion r hOpen hRegion hr hSupport hProfile
        SX TY hSX hTY Pref hPref k hk old x hRestriction f0 f2 hForcing hOld
    exact ⟨z, hz, hLow (k + 1) (Nat.le.step hk) z hz⟩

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
    ∀ x : SX, (⇑(x.val 0) =ᵐ[μ] val) →
      (∀ k : ℕ, 1 ≤ k → ∃ y : ASDLinearization.TargetSpace μ (k + 1),
        y ∈ ASDLinearization.TargetCoreSet E J S.atlas g μ A D (k + 1) ∧
        (⇑((WithLp.ofLp y).1 0) =ᵐ[μ] ⇑((WithLp.ofLp (Pref x).val).1 0)) ∧
        (⇑((WithLp.ofLp y).2 0) =ᵐ[μ] ⇑((WithLp.ofLp (Pref x).val).2 0))) →
      ∀ (l : ℕ) (hl : 1 ≤ l), ∃ z : X l,
        (⇑(z.val 0) =ᵐ[μ] val) ∧
        x.val = actualOriginalJetRestriction S 1 1 l hl z.val := the_one_low_solution_and_its_same_target_lift_every_physical_order.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheOneLowSolutionAndItsSameTargetLiftEveryPhysicalOrder
