import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryMeasuredNativeCoreEstimate
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryCutoffNativeJetSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryCompletedCutoffNorm

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryMeasuredNativeCoreEstimate
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryCutoffNativeJetSupport
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryCompletedCutoffNorm
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 150000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualNativeCutoffEstimate
universe u

/-- The actual scalar cutoff on the unchanged native SourceSet satisfies the
ordinary affine first-norm estimate on the entire completion. Its only core
outputs are those already supplied by the native cutoff theorem. The literal
zero/four derivative reads, physical measure and affine normalization remain
the same throughout the estimate. -/
theorem same_actual_native_cutoff_is_controlled_by_its_measured_ordinary_first_reads
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (anchor : P) (L : Model 4 ≃L[ℝ] Model 4)
      (O Kc : Set (Model 4)), IsOpen O → IsCompact Kc →
      Kc ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
    let c := extChartAt (𝓡 4) anchor
    let coord := fun z : Model 4 => c anchor + L z
    let qMap := fun z : Model 4 => c.symm (coord z)
    (∀ z ∈ O, coord z ∈ Kc) →
    let flat := (volume : Measure (Model 4)).restrict O
    ∀ (ρ : Model 4 → ℝ≥0∞) (Ω : Set P), MeasurableSet Ω →
      AEMeasurable qMap (flat.withDensity ρ) →
      Measure.map qMap (flat.withDensity ρ) = S.measure.restrict Ω →
    ∀ upper : ℝ≥0∞, upper ≠ ⊤ →
      (∀ᵐ z ∂flat, ρ z ≤ upper) →
    let XT := ASDLinearization.SourceSpace S.measure 1
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint 1
    ∀ (SX : Submodule ℝ XT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
      (J : SX →L[ℝ] Lp BodyValue 2 flat)
      (D : Fin 4 → SX →L[ℝ] Lp BodyValue 2 flat),
      (∀ b : Core,
        let x := actualOriginalCoreInSourceSubmodule S 1 SX hSX b
        let f := fun z => affineBodyHomRead L
          (anchoredHomRead ASDAdjoint.AdjointModel anchor b.val.val (coord z))
        (fun z => J x z) =ᵐ[flat] f ∧
        ∀ i : Fin 4, (fun z => D i x z) =ᵐ[flat]
          fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i)) →
    ∀ (χ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → tsupport χ ⊆ Ω →
    ∀ (M : SX →L[ℝ] SX),
      (∀ b : Core, ∃ bχ : Core,
        bχ.val.val = (fun q => χ q • b.val.val q) ∧
        M (actualOriginalCoreInSourceSubmodule S 1 SX hSX b) =
          actualOriginalCoreInSourceSubmodule S 1 SX hSX bχ) →
    ∃ C : ℝ, 0 < C ∧ ∀ x : SX,
      ‖M x‖ ≤ C * (‖J (M x)‖ + ∑ i : Fin 4, ‖D i (M x)‖) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  intro anchor L O Kc hO hK hKt c coord qMap hOK flat ρ Ω hΩ hq hMeasured
    upper hTop hUpper XT Core SX hSX J D hRead χ hχ hSupport M hM
  obtain ⟨C,hC,hCoreBound⟩ :=
    same_measured_affine_first_reads_bound_the_original_admitted_native_core
      S anchor L O Kc hO hK hKt hOK ρ Ω hΩ hq hMeasured upper hTop hUpper
  refine ⟨C,hC,?_⟩
  apply same_original_cutoff_first_norm_bound_passes_to_its_native_closure
    S SX hSX (Lp BodyValue 2 flat) M J D C
  intro b
  dsimp only
  obtain ⟨bχ,hLiteral,hCutoff⟩ := hM b
  have hSlots := same_actual_native_cutoff_core_has_its_two_literal_slot_supports
    S hGeom χ hχ b bχ hLiteral Ω hSupport
  have hReads := hRead bχ
  rw [hCutoff]
  exact hCoreBound bχ hSlots
    (J (actualOriginalCoreInSourceSubmodule S 1 SX hSX bχ))
    (fun i => D i (actualOriginalCoreInSourceSubmodule S 1 SX hSX bχ))
    hReads.1 hReads.2

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualNativeCutoffEstimate
