import Pro002V004.OriginalActualBodyHigherAssembly
import Pro002V004.EndHigherSplit20261204V001.Part16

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

namespace KnotHolonomy.ProofExecution20261113.OriginalOneRetainedReferenceEquationRaisesAnArbitraryNativeJet

universe u

private theorem sum_native_patches
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) {I : Type} [Fintype I] :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (k ell : ℕ)
      (old : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 ell)
      (chi : I → P → ℝ),
      (∀ p : P, ∑ i : I, chi i p ^ 2 = 1) →
      ∀ patch : I → ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 k,
      (∀ i : I, (fun p => (patch i : ASDDomains.JetSpace S.measure 1 k) 0 p) =ᵐ[S.measure]
        fun p => chi i p ^ 2 • (old : ASDDomains.JetSpace S.measure 1 ell) 0 p) →
      ∃ high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 k,
        (high : ASDDomains.JetSpace S.measure 1 k) 0 =
          (old : ASDDomains.JetSpace S.measure 1 ell) 0 := by
  classical
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  intro P
  let : MeasurableSpace P := borel P
  intro k ell old chi hSquare patch hRead
  let Z := originalNativeSobolevSubmodule S 1 k
  have hMem (i : I) : (patch i : ASDDomains.JetSpace S.measure 1 k) ∈ Z := by
    exact (patch i).property
  let total : ASDDomains.JetSpace S.measure 1 k :=
    ∑ i : I, (patch i : ASDDomains.JetSpace S.measure 1 k)
  have hTotal : total ∈ Z := Z.sum_mem (fun i _ => hMem i)
  let high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 k := ⟨total,hTotal⟩
  refine ⟨high,?_⟩
  let zeroRead := PiLp.proj (p := 2) (𝕜 := ℝ)
    (β := fun j : Fin (k+1) => Lp (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 1 j.val) 2 S.measure) (0 : Fin (k+1))
  change zeroRead total = _
  dsimp only [total]
  rw [map_sum]
  apply Lp.ext
  have hAll : ∀ᵐ p ∂S.measure, ∀ i : I,
      (patch i : ASDDomains.JetSpace S.measure 1 k) 0 p =
        chi i p ^ 2 • (old : ASDDomains.JetSpace S.measure 1 ell) 0 p :=
    ae_all_iff.mpr hRead
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun i : I => zeroRead (patch i : ASDDomains.JetSpace S.measure 1 k)), hAll]
    with p hSum hLocal
  calc
    _ = ∑ i : I, (patch i : ASDDomains.JetSpace S.measure 1 k) 0 p := by
      simpa only [Finset.sum_apply,zeroRead,PiLp.proj_apply] using hSum
    _ = ∑ i : I, chi i p ^ 2 • (old : ASDDomains.JetSpace S.measure 1 ell) 0 p :=
      Finset.sum_congr rfl (fun i _ => hLocal i)
    _ = (∑ i : I, chi i p ^ 2) • (old : ASDDomains.JetSpace S.measure 1 ell) 0 p := by
      rw [Finset.sum_smul]
    _ = _ := by rw [hSquare p,one_smul]

theorem one_retained_reference_equation_raises_an_arbitrary_native_jet :
    ∀ ε : ℝ, 0 < ε →
    ∃ deltaAxis > (0 : ℝ), deltaAxis ≤ ε ∧ deltaAxis < 1/16 ∧
    ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
      (hNu : 0 < nu) (hGeom : S.GeometryConditions),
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
    ∀ (k : ℕ) (hk : 1 ≤ k),
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (Pref : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
    ∀ (old : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 k) (x : SX),
      x.val = actualOriginalJetRestriction S 1 1 k hk old.val →
    ∀ (f0 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 0 k)
      (f2 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 2 k),
      (Pref x).val = WithLp.toLp 2
        (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) f0.val,
         actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) f2.val) →
    ∃ high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 (k+1),
      high.val 0 = old.val 0 := by
  classical
  intro ε hε
  obtain ⟨axis, hAxis, hAxisSmall, hBody⟩ :=
    same_retained_body_family_lifts_its_given_original_reference_solution_one_order.{u}
  refine ⟨min ε axis, lt_min hε hAxis, min_le_left _ _,
    lt_of_le_of_lt (min_le_right _ _) hAxisSmall, ?_⟩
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
    hBody S hFrame hNu hGeom isR hRegular endRegion r hOpen hRegion hR
  refine ⟨ordinary, hOrdinary, hOrdinarySmall, ?_⟩
  intro delta hDelta hWindow hOrdinaryWindow L radius Uhat hCells q chi hChi hKinds
    hSquare hEndSupport hEndProfile k hk SX TY hSX hTY Pref hPref old x hLow f0 f2 hForcing
  have hAxisWindow : delta ≤ axis := hWindow.trans (min_le_right _ _)
  obtain ⟨bodyHigh, hBodyHigh⟩ :=
    hFamily delta hDelta hAxisWindow hOrdinaryWindow L radius hCells q chi hChi hKinds
      k hk SX TY Pref hPref old x hLow f0 f2 hForcing
  obtain ⟨endHigh, hEndHigh⟩ :=
    same_original_reference_equation_lifts_both_actual_end_cutoffs_one_order
      S hFrame hGeom hNu isR hRegular endRegion r hOpen hRegion hR
      (fun e => chi (.inr e)) hEndSupport hEndProfile
      SX TY hSX hTY Pref hPref k hk old x hLow f0 f2 hForcing
  let patch : (Fin q ⊕ Bool) → ASDDomains.Sobolev S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 (k+1) :=
    Sum.elim bodyHigh endHigh
  have hPatch (i : Fin q ⊕ Bool) :
      (fun p => (patch i : ASDDomains.JetSpace S.measure 1 (k+1)) 0 p) =ᵐ[S.measure]
        fun p => chi i p ^ 2 • (old : ASDDomains.JetSpace S.measure 1 k) 0 p := by
    cases i with
    | inl j => exact hBodyHigh j
    | inr e => exact hEndHigh e
  exact sum_native_patches S (k+1) k old chi hSquare patch hPatch

private theorem checkedExpected :
  ∀ ε : ℝ, 0 < ε →
    ∃ deltaAxis > (0 : ℝ), deltaAxis ≤ ε ∧ deltaAxis < 1/16 ∧
    ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
      (hNu : 0 < nu) (hGeom : S.GeometryConditions),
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
    ∀ (k : ℕ) (hk : 1 ≤ k),
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (Pref : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
    ∀ (old : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 k) (x : SX),
      x.val = actualOriginalJetRestriction S 1 1 k hk old.val →
    ∀ (f0 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 0 k)
      (f2 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 2 k),
      (Pref x).val = WithLp.toLp 2
        (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) f0.val,
         actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) f2.val) →
    ∃ high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 (k+1),
      high.val 0 = old.val 0 := one_retained_reference_equation_raises_an_arbitrary_native_jet.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneRetainedReferenceEquationRaisesAnArbitraryNativeJet
