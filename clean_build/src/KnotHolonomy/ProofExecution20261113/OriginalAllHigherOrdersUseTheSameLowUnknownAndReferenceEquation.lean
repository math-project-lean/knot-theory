import KnotHolonomy.ProofExecution20261113.OriginalOneRetainedReferenceEquationRaisesAnArbitraryNativeJet
import KnotHolonomy.ProofExecution20261113.OriginalTheOneLowSolutionAndItsSameTargetLiftEveryPhysicalOrder

noncomputable section

open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002OrdinaryAxisRetainedGeometry
open OriginalASDRegularSourcePRO002HigherFullAxisAffineOrderedRead
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDMeasuredPRO002ActualBodyHigherFamily
open Pro002V004.OriginalEndHigherNativeGain
open scoped Topology ContDiff Manifold ENNReal BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000
set_option synthInstance.maxHeartbeats 300000

open OriginalOneRetainedReferenceEquationRaisesAnArbitraryNativeJet
open private same_low_jet_of_same_value from
  KnotHolonomy.ProofExecution20261113.OriginalTheOneLowSolutionAndItsSameTargetLiftEveryPhysicalOrder

namespace KnotHolonomy.ProofExecution20261113.OriginalAllHigherOrdersUseTheSameLowUnknownAndReferenceEquation

universe u

theorem all_higher_orders_use_the_same_low_unknown_and_reference_equation :
    ∀ ε : ℝ, 0 < ε →
    ∃ deltaAxis > (0 : ℝ), deltaAxis ≤ ε ∧ deltaAxis < 1/16 ∧
    ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk nu omega) (_hFrame : ActualSourceFrameReads S)
      (_hNu : 0 < nu) (_hGeom : S.GeometryConditions),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e,IsOpen (endRegion e)) →
      (∀ e p,p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
      (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    ∃ deltaOrdinary > (0 : ℝ),deltaOrdinary < 1/16 ∧
    ∀ (delta : ℝ),0 < delta → delta ≤ deltaAxis → delta ≤ deltaOrdinary →
    ∀ (L : P → Model 4 ≃L[ℝ] Model 4) (radius : P → ℝ),
    let Uhat := fun a : P => Metric.ball (0 : Model 4) (radius a);
      (∀ a : P,
        let e := extChartAt (𝓡 4) a
        let coord := fun z : Model 4 => e a+L a z
        let qMap := fun z : Model 4 => e.symm (coord z)
        let dir := fun (z : Model 4) (i : Fin 4) =>
          mfderiv (𝓡 4) (𝓡 4) qMap z (EuclideanSpace.single i (1 : ℝ))
        let gram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
          S.metricData.metric.tensor (qMap z) (dir z i) (dir z j)
        0 < radius a ∧ IsCompact (closure (Uhat a)) ∧
        closure (Uhat a) ⊆ coord ⁻¹' AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a ∧
        closure (Uhat a) ⊆ physicalOpenBox ∧
        ∀ z ∈ closure (Uhat a),(gram z).PosDef ∧
          (∀ i j : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) i j-(gram z)⁻¹ i j| ≤ delta) ∧
          ASDGeometry.volumeCoefficient G S.metricData.metric (qMap z) *
            Matrix.det (fun i j : Fin 4 =>
              (ASDGeometry.tangentCoordinates G (qMap z) (dir z j)).ofLp i) =
                Real.sqrt (gram z).det) →
    ∀ (q : ℕ) (chi : (Fin q ⊕ Bool) → P → ℝ),
      (∀ i : Fin q ⊕ Bool,ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (chi i)) →
      (∀ j : Fin q,
        ActualAxisCutoffOnRetainedCell S delta (chi (.inl j)) ∨
        ∃ (a : P) (O Kc : Set (Model 4)),
          IsOpen O ∧ IsCompact (closure O) ∧ closure O ⊆ Uhat a ∧
          IsCompact Kc ∧ Kc ⊆ O ∧ HasCompactSupport (chi (.inl j)) ∧
          tsupport (chi (.inl j)) ⊆
            (fun z : Model 4 => (extChartAt (𝓡 4) a).symm
              ((extChartAt (𝓡 4) a) a+L a z)) '' Kc) →
      (∀ p : P, ∑ i : Fin q ⊕ Bool, chi i p ^ 2 = 1) →
      (∀ e, tsupport (chi (.inr e)) ⊆ endRegion e) →
      (∀ e p, p ∈ endRegion e →
        chi (.inr e) p = Real.sin ((Real.pi/2)*Real.smoothTransition (r e p-2))) →
    let X := fun l : ℕ => ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 l
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (_hSX : (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (_hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (Pref : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
    ∀ (x : SX) (k₀ : ℕ) (hk₀ : 1 ≤ k₀) (z₀ : X k₀),
      x.val = actualOriginalJetRestriction S 1 1 k₀ hk₀ z₀.val →
      (∀ k : ℕ, k₀ ≤ k → ∀ (hk : 1 ≤ k) (old : X k),
        x.val = actualOriginalJetRestriction S 1 1 k hk old.val →
        ∃ (f0 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 0 k)
          (f2 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 2 k),
          (Pref x).val = WithLp.toLp 2
            (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) f0.val,
             actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) f2.val)) →
      ∀ l : ℕ, k₀ ≤ l → ∀ hl : 1 ≤ l, ∃ z : X l,
        z.val 0 = z₀.val 0 ∧ x.val = actualOriginalJetRestriction S 1 1 l hl z.val := by
  classical
  intro ε hε
  obtain ⟨axis, hAxis, hBound, hSmall, hGain⟩ :=
    one_retained_reference_equation_raises_an_arbitrary_native_jet.{u} ε hε
  refine ⟨axis, hAxis, hBound, hSmall, ?_⟩
  intro K disk nu omega S hFrame hNu hGeom G P
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  intro isR hRegular endRegion r hOpen hRegion hR
  obtain ⟨ordinary, hOrdinary, hOrdinarySmall, hFamily⟩ :=
    hGain S hFrame hNu hGeom isR hRegular endRegion r hOpen hRegion hR
  refine ⟨ordinary, hOrdinary, hOrdinarySmall, ?_⟩
  intro delta hDelta hWindow hOrdinaryWindow L radius Uhat hCells q chi hChi hKinds
    hSquare hEndSupport hEndProfile X SX TY hSX hTY Pref hPref x k₀ hk₀ z₀ hStart hTargets
  have hxMem : x.val ∈ ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint 1 := by
    rw [← hSX]
    exact x.property
  let a : X 1 := ⟨x.val, hxMem⟩
  have ha : a.val 0 = z₀.val 0 := by
    change x.val 0 = z₀.val 0
    rw [hStart, actual_original_jet_restriction_value]
    rfl
  have recover (l : ℕ) (hl : 1 ≤ l) (z : X l) (hz : z.val 0 = z₀.val 0) :
      x.val = actualOriginalJetRestriction S 1 1 l hl z.val := by
    exact same_low_jet_of_same_value S hGeom a l hl z
      (Eventually.of_forall fun p => by rw [ha, hz])
  intro l hkl
  induction l, hkl using Nat.le_induction with
  | base =>
    intro _hl
    exact ⟨z₀, rfl, hStart⟩
  | succ k hkk ih =>
    intro hl
    have hk : 1 ≤ k := hk₀.trans hkk
    obtain ⟨old, hOld, hLow⟩ := ih hk
    obtain ⟨f0, f2, hForcing⟩ := hTargets k hkk hk old hLow
    obtain ⟨high, hHigh⟩ :=
      hFamily delta hDelta hWindow hOrdinaryWindow L radius hCells q chi hChi hKinds
        hSquare hEndSupport hEndProfile k hk SX TY hSX hTY Pref hPref old x hLow f0 f2 hForcing
    have hValue : high.val 0 = z₀.val 0 := hHigh.trans hOld
    exact ⟨high, hValue, recover (k+1) hl high hValue⟩

private theorem checkedExpected :
  ∀ ε : ℝ, 0 < ε →
    ∃ deltaAxis > (0 : ℝ), deltaAxis ≤ ε ∧ deltaAxis < 1/16 ∧
    ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk nu omega) (_hFrame : ActualSourceFrameReads S)
      (_hNu : 0 < nu) (_hGeom : S.GeometryConditions),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e,IsOpen (endRegion e)) →
      (∀ e p,p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
      (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    ∃ deltaOrdinary > (0 : ℝ),deltaOrdinary < 1/16 ∧
    ∀ (delta : ℝ),0 < delta → delta ≤ deltaAxis → delta ≤ deltaOrdinary →
    ∀ (L : P → Model 4 ≃L[ℝ] Model 4) (radius : P → ℝ),
    let Uhat := fun a : P => Metric.ball (0 : Model 4) (radius a);
      (∀ a : P,
        let e := extChartAt (𝓡 4) a
        let coord := fun z : Model 4 => e a+L a z
        let qMap := fun z : Model 4 => e.symm (coord z)
        let dir := fun (z : Model 4) (i : Fin 4) =>
          mfderiv (𝓡 4) (𝓡 4) qMap z (EuclideanSpace.single i (1 : ℝ))
        let gram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
          S.metricData.metric.tensor (qMap z) (dir z i) (dir z j)
        0 < radius a ∧ IsCompact (closure (Uhat a)) ∧
        closure (Uhat a) ⊆ coord ⁻¹' AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a ∧
        closure (Uhat a) ⊆ physicalOpenBox ∧
        ∀ z ∈ closure (Uhat a),(gram z).PosDef ∧
          (∀ i j : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) i j-(gram z)⁻¹ i j| ≤ delta) ∧
          ASDGeometry.volumeCoefficient G S.metricData.metric (qMap z) *
            Matrix.det (fun i j : Fin 4 =>
              (ASDGeometry.tangentCoordinates G (qMap z) (dir z j)).ofLp i) =
                Real.sqrt (gram z).det) →
    ∀ (q : ℕ) (chi : (Fin q ⊕ Bool) → P → ℝ),
      (∀ i : Fin q ⊕ Bool,ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (chi i)) →
      (∀ j : Fin q,
        ActualAxisCutoffOnRetainedCell S delta (chi (.inl j)) ∨
        ∃ (a : P) (O Kc : Set (Model 4)),
          IsOpen O ∧ IsCompact (closure O) ∧ closure O ⊆ Uhat a ∧
          IsCompact Kc ∧ Kc ⊆ O ∧ HasCompactSupport (chi (.inl j)) ∧
          tsupport (chi (.inl j)) ⊆
            (fun z : Model 4 => (extChartAt (𝓡 4) a).symm
              ((extChartAt (𝓡 4) a) a+L a z)) '' Kc) →
      (∀ p : P, ∑ i : Fin q ⊕ Bool, chi i p ^ 2 = 1) →
      (∀ e, tsupport (chi (.inr e)) ⊆ endRegion e) →
      (∀ e p, p ∈ endRegion e →
        chi (.inr e) p = Real.sin ((Real.pi/2)*Real.smoothTransition (r e p-2))) →
    let X := fun l : ℕ => ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 l
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (_hSX : (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (_hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (Pref : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
    ∀ (x : SX) (k₀ : ℕ) (hk₀ : 1 ≤ k₀) (z₀ : X k₀),
      x.val = actualOriginalJetRestriction S 1 1 k₀ hk₀ z₀.val →
      (∀ k : ℕ, k₀ ≤ k → ∀ (hk : 1 ≤ k) (old : X k),
        x.val = actualOriginalJetRestriction S 1 1 k hk old.val →
        ∃ (f0 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 0 k)
          (f2 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 2 k),
          (Pref x).val = WithLp.toLp 2
            (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) f0.val,
             actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) f2.val)) →
      ∀ l : ℕ, k₀ ≤ l → ∀ hl : 1 ≤ l, ∃ z : X l,
        z.val 0 = z₀.val 0 ∧ x.val = actualOriginalJetRestriction S 1 1 l hl z.val := all_higher_orders_use_the_same_low_unknown_and_reference_equation.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAllHigherOrdersUseTheSameLowUnknownAndReferenceEquation
