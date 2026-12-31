import KnotHolonomy.ProofExecution20261113.S4NativeWeightedSmoothChartRepresentative
import KnotHolonomy.ProofExecution20261113.S4ActualCenteredChartRoundVolumeTransport
import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryCoordinateSmooth
import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryColumns
import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open Set Function Filter Bundle Manifold Module Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal
namespace KnotHolonomy.ProofExecution20261113.S4NativeChartSpectralRepresentativeExactReadback
universe u

private def storeBoundary (stage : String) : IO String := do
  let message := s!"B598:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_b0faadf3d096_B598_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B598" then
    IO.FS.withFile "B598_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  return message

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"{← storeBoundary stage}"

run_cmd recordBoundary "BEGIN"

private theorem coordinate_ae_with_round_density {C : Type} {μ : Measure E4}
    {f g : E4 → C} (h : f =ᵐ[μ] g) :
    f =ᵐ[μ.withDensity (fun x : E4 => ENNReal.ofReal (conformalFactor x ^ 4))] g := by
  have hDensity : Measurable (fun x : E4 => ENNReal.ofReal (conformalFactor x ^ 4)) :=
    S4RoundVolume.density_measurable
  exact (ae_withDensity_iff hDensity).2 (h.mono fun _ hx _ => hx)

private theorem round_ae_in_stereographic_coordinates (c : Bool)
    (P : S4StereographicMetric.S4 → Prop)
    (h : ∀ᵐ y ∂S4RoundVolume.roundVolume, P y) :
    ∀ᵐ x ∂(volume : Measure E4), P (sphereMap c x) := by
  let : MeasurableSpace S4StereographicMetric.S4 := S4RoundVolume.borelMeasurableSpace
  have hChart :=
    S4ActualCenteredChartRoundVolumeTransport.original_native_round_volume_transports_to_same_centered_stereographic_chart
      c (0 : E4)
  simpa only [add_zero] using (hChart.2.2.2.1 P).1 h

private theorem norm_eq_coordinate_norm {V : Type u} [NormedAddCommGroup V]
    (z : V) (v : Fin 2 × Fin 2 → ℂ) (hParseval : (∑ j, ‖v j‖ ^ 2) = ‖z‖ ^ 2) :
    ‖z‖ = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 2 × Fin 2))‖ := by
  let w : EuclideanSpace ℂ (Fin 2 × Fin 2) := WithLp.toLp 2 v
  have hw : ‖w‖ ^ 2 = ‖z‖ ^ 2 :=
    (EuclideanSpace.norm_sq_eq w).trans hParseval
  have habs := (sq_eq_sq_iff_abs_eq_abs ‖w‖ ‖z‖).1 hw
  simpa only [abs_of_nonneg (norm_nonneg w), abs_of_nonneg (norm_nonneg z)] using habs.symm

run_cmd recordBoundary "SHARED_DENSITY_AND_NORM"

run_cmd recordBoundary "PLUS_READBACK_BEGIN"

theorem twistedPlus_same_spectral_chart_representative_glues_and_reads_back :
  let S4 := S4StereographicMetric.S4;
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
      letI := (plusRealPrebundle E).totalSpaceTopology;
      letI := (minusRealPrebundle E).totalSpaceTopology;
      letI := (plusRealPrebundle E).toFiberBundle;
      letI := (minusRealPrebundle E).toFiberBundle;
      letI := (plusRealPrebundle E).toVectorBundle;
      letI := (minusRealPrebundle E).toVectorBundle;
      letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
      letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
      ∀ (a b : S4) (c : Bool),
        let U := S4LocalTwistedCharts.plusBase E a b;
        let B := Fin 2 × Fin 2;
        let C := EuclideanSpace ℂ B;
        let p := sphereMap c;
        let ν := S4RoundVolume.roundVolume;
        let μ : Measure E4 := volume;
        let cp := fun (j : B) (y : S4) =>
          ((S4LocalTwistedCharts.plusChart a).symmL ℂ y (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
            (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 y);
        let coordP := fun (y : S4) (z : TwistedPlus E y) =>
          (WithLp.toLp 2 (fun j : B => inner ℂ (cp j y) z) : C);
        ∀ (s : RoundL2Raw (TwistedPlus E)) (x₀ : E4) (r : ℝ) (φ : E4 → C),
          0 < r → Metric.ball x₀ r ⊆ p ⁻¹' U →
          ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ p ⁻¹' U →
          φ =ᵐ[μ.restrict (Metric.ball x₀ r)]
            (fun x : E4 => coordP (p x) (s.1 (p x))) →
          let O := p '' Metric.ball x₀ r;
          (∃ τ : (y : S4) → TwistedPlus E y,
            IsOpen O ∧ p x₀ ∈ O ∧
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
              (fun y : S4 => Bundle.TotalSpace.mk' TensorModel (E := TwistedPlus E) y (τ y)) ∧
            (∀ᵐ y ∂(ν.restrict O), τ y = s.1 y)) ∧
          (∀ σ : (y : S4) → TwistedPlus E y,
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
              (fun y : S4 => Bundle.TotalSpace.mk' TensorModel (E := TwistedPlus E) y (σ y)) →
            (∀ᵐ y ∂ν, σ y = s.1 y) →
            ∀ x : E4, x ∈ Metric.ball x₀ r →
              coordP (p x) (σ (p x)) = φ x ∧ ‖σ (p x)‖ = ‖φ x‖) := by
  intro S4 E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro a b c
  dsimp only
  intro s x₀ r φ hr hBall hφSmooth hCompact hSupport hφ
  run_tac Lean.logInfo m!"{← storeBoundary "PLUS_INPUTS_INTRODUCED"}"
  let U := S4LocalTwistedCharts.plusBase E a b
  let B := Fin 2 × Fin 2
  let C := EuclideanSpace ℂ B
  let p := sphereMap c
  let columns (j : B) (y : S4) : TwistedPlus E y :=
    ((S4LocalTwistedCharts.plusChart a).symmL ℂ y (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
      S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 y
  let coordinates (y : S4) (z : TwistedPlus E y) : C :=
    WithLp.toLp 2 (fun j : B => inner ℂ (columns j y) z)
  run_tac Lean.logInfo m!"{← storeBoundary "PLUS_COORDINATES_TYPED"}"
  have hWeighted :
      φ =ᵐ[((volume : Measure E4).restrict (Metric.ball x₀ r)).withDensity
        (fun x : E4 => ENNReal.ofReal (conformalFactor x ^ 4))]
        (fun x : E4 => coordinates (p x) (s.1 (p x))) :=
    coordinate_ae_with_round_density hφ
  run_tac Lean.logInfo m!"{← storeBoundary "PLUS_DENSITY_AE"}"
  refine ⟨S4NativeWeightedSmoothChartRepresentative.twistedPlus_smooth_chart_representative_pushes_to_round_section
    E a b c s x₀ r φ hr hBall hφSmooth hCompact hSupport hWeighted, ?_⟩
  run_tac Lean.logInfo m!"{← storeBoundary "PLUS_LOCAL_SECTION"}"
  intro σ hσ hσRep
  let evalσ (y : S4) : Bundle.TotalSpace TensorModel (TwistedPlus E) :=
    Bundle.TotalSpace.mk' TensorModel (E := TwistedPlus E) y (σ y)
  let chartσ (x : E4) : Bundle.TotalSpace TensorModel (TwistedPlus E) := evalσ (p x)
  let read (q : Bundle.TotalSpace TensorModel (TwistedPlus E)) : C :=
    coordinates q.proj q.snd
  run_tac Lean.logInfo m!"{← storeBoundary "PLUS_GLOBAL_COORDINATES_TYPED"}"
  have hEvalσ := hσ.continuous
  run_tac Lean.logInfo m!"{← storeBoundary "PLUS_EVALUATION_CONTINUOUS"}"
  have hChart : Continuous p := (sphereMap_smooth c 0).continuous
  have hChartσ : Continuous chartσ := hEvalσ.comp hChart
  run_tac Lean.logInfo m!"{← storeBoundary "PLUS_CHART_EVALUATION_CONTINUOUS"}"
  have hCoordSmooth :=
    (S4TwistedUnitaryCoordinateSmooth.twistedPlus_unitary_coordinate_smooth E a b).1
  run_tac Lean.logInfo m!"{← storeBoundary "PLUS_B231_GIVEN_COORDINATE_SMOOTH"}"
  have hRead : ContinuousOn read (Bundle.TotalSpace.proj ⁻¹' U) :=
    hCoordSmooth.continuousOn
  run_tac Lean.logInfo m!"{← storeBoundary "PLUS_B231_GIVEN_COORDINATE_CONTINUOUS"}"

  have hMaps : MapsTo chartσ (Metric.ball x₀ r) (Bundle.TotalSpace.proj ⁻¹' U) :=
    fun _ hx => hBall hx
  run_tac Lean.logInfo m!"{← storeBoundary "PLUS_MAPS_TO_ORIGINAL_VALID_CHART"}"
  have hChartOn : ContinuousOn chartσ (Metric.ball x₀ r) := hChartσ.continuousOn
  have hReadσ : ContinuousOn (read ∘ chartσ) (Metric.ball x₀ r) :=
    hRead.comp (f := chartσ) (s := Metric.ball x₀ r) hChartOn hMaps
  run_tac Lean.logInfo m!"{← storeBoundary "PLUS_CHART_CONTINUITY"}"
  have hRepChart : ∀ᵐ x ∂(volume : Measure E4), σ (p x) = s.1 (p x) :=
    round_ae_in_stereographic_coordinates c (fun y : S4 => σ y = s.1 y) hσRep
  have hRepBall : ∀ᵐ x ∂((volume : Measure E4).restrict (Metric.ball x₀ r)),
      σ (p x) = s.1 (p x) := ae_restrict_of_ae hRepChart
  have hCoordRep : (read ∘ chartσ) =ᵐ[(volume : Measure E4).restrict (Metric.ball x₀ r)]
      (fun x : E4 => coordinates (p x) (s.1 (p x))) := by
    filter_upwards [hRepBall] with x hx
    change coordinates (p x) (σ (p x)) = coordinates (p x) (s.1 (p x))
    exact congrArg (coordinates (p x)) hx
  have hCoordAE : (read ∘ chartσ) =ᵐ[(volume : Measure E4).restrict (Metric.ball x₀ r)] φ :=
    hCoordRep.trans hφ.symm
  run_tac Lean.logInfo m!"{← storeBoundary "PLUS_UNWEIGHTED_AE"}"
  have hPoint := Measure.eqOn_open_of_ae_eq hCoordAE Metric.isOpen_ball
    hReadσ hφSmooth.continuous.continuousOn
  run_tac Lean.logInfo m!"{← storeBoundary "PLUS_POINTWISE"}"
  intro x hx
  have hEq : coordinates (p x) (σ (p x)) = φ x := hPoint hx
  have hParseval : (∑ j : B, ‖inner ℂ (columns j (p x)) (σ (p x))‖ ^ 2) = ‖σ (p x)‖ ^ 2 :=
    (((S4TwistedUnitaryColumns.twistedPlus_unitary_columns E a b).2 (p x) (hBall hx)).2 (σ (p x))).2
  have hNorm : ‖σ (p x)‖ = ‖coordinates (p x) (σ (p x))‖ :=
    norm_eq_coordinate_norm (σ (p x)) (fun j => inner ℂ (columns j (p x)) (σ (p x))) hParseval
  run_tac Lean.logInfo m!"{← storeBoundary "PLUS_NORM"}"
  exact ⟨hEq, hNorm.trans (congrArg norm hEq)⟩

run_cmd recordBoundary "PLUS_READBACK_DONE"

run_cmd recordBoundary "MINUS_READBACK_BEGIN"

theorem twistedMinus_same_spectral_chart_representative_glues_and_reads_back :
  let S4 := S4StereographicMetric.S4;
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
      letI := (plusRealPrebundle E).totalSpaceTopology;
      letI := (minusRealPrebundle E).totalSpaceTopology;
      letI := (plusRealPrebundle E).toFiberBundle;
      letI := (minusRealPrebundle E).toFiberBundle;
      letI := (plusRealPrebundle E).toVectorBundle;
      letI := (minusRealPrebundle E).toVectorBundle;
      letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
      letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
      ∀ (a b : S4) (c : Bool),
        let U := S4LocalTwistedCharts.minusBase E a b;
        let B := Fin 2 × Fin 2;
        let C := EuclideanSpace ℂ B;
        let p := sphereMap c;
        let ν := S4RoundVolume.roundVolume;
        let μ : Measure E4 := volume;
        let cm := fun (j : B) (y : S4) =>
          ((S4LocalTwistedCharts.minusChart a).symmL ℂ y (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
            (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 y);
        let coordM := fun (y : S4) (z : TwistedMinus E y) =>
          (WithLp.toLp 2 (fun j : B => inner ℂ (cm j y) z) : C);
        ∀ (s : RoundL2Raw (TwistedMinus E)) (x₀ : E4) (r : ℝ) (φ : E4 → C),
          0 < r → Metric.ball x₀ r ⊆ p ⁻¹' U →
          ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ p ⁻¹' U →
          φ =ᵐ[μ.restrict (Metric.ball x₀ r)]
            (fun x : E4 => coordM (p x) (s.1 (p x))) →
          let O := p '' Metric.ball x₀ r;
          (∃ τ : (y : S4) → TwistedMinus E y,
            IsOpen O ∧ p x₀ ∈ O ∧
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
              (fun y : S4 => Bundle.TotalSpace.mk' TensorModel (E := TwistedMinus E) y (τ y)) ∧
            (∀ᵐ y ∂(ν.restrict O), τ y = s.1 y)) ∧
          (∀ σ : (y : S4) → TwistedMinus E y,
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
              (fun y : S4 => Bundle.TotalSpace.mk' TensorModel (E := TwistedMinus E) y (σ y)) →
            (∀ᵐ y ∂ν, σ y = s.1 y) →
            ∀ x : E4, x ∈ Metric.ball x₀ r →
              coordM (p x) (σ (p x)) = φ x ∧ ‖σ (p x)‖ = ‖φ x‖) := by
  intro S4 E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro a b c
  dsimp only
  intro s x₀ r φ hr hBall hφSmooth hCompact hSupport hφ
  run_tac Lean.logInfo m!"{← storeBoundary "MINUS_INPUTS_INTRODUCED"}"
  let U := S4LocalTwistedCharts.minusBase E a b
  let B := Fin 2 × Fin 2
  let C := EuclideanSpace ℂ B
  let p := sphereMap c
  let columns (j : B) (y : S4) : TwistedMinus E y :=
    ((S4LocalTwistedCharts.minusChart a).symmL ℂ y (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
      S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 y
  let coordinates (y : S4) (z : TwistedMinus E y) : C :=
    WithLp.toLp 2 (fun j : B => inner ℂ (columns j y) z)
  run_tac Lean.logInfo m!"{← storeBoundary "MINUS_COORDINATES_TYPED"}"
  have hWeighted :
      φ =ᵐ[((volume : Measure E4).restrict (Metric.ball x₀ r)).withDensity
        (fun x : E4 => ENNReal.ofReal (conformalFactor x ^ 4))]
        (fun x : E4 => coordinates (p x) (s.1 (p x))) :=
    coordinate_ae_with_round_density hφ
  run_tac Lean.logInfo m!"{← storeBoundary "MINUS_DENSITY_AE"}"
  refine ⟨S4NativeWeightedSmoothChartRepresentative.twistedMinus_smooth_chart_representative_pushes_to_round_section
    E a b c s x₀ r φ hr hBall hφSmooth hCompact hSupport hWeighted, ?_⟩
  run_tac Lean.logInfo m!"{← storeBoundary "MINUS_LOCAL_SECTION"}"
  intro σ hσ hσRep
  let evalσ (y : S4) : Bundle.TotalSpace TensorModel (TwistedMinus E) :=
    Bundle.TotalSpace.mk' TensorModel (E := TwistedMinus E) y (σ y)
  let chartσ (x : E4) : Bundle.TotalSpace TensorModel (TwistedMinus E) := evalσ (p x)
  let read (q : Bundle.TotalSpace TensorModel (TwistedMinus E)) : C :=
    coordinates q.proj q.snd
  run_tac Lean.logInfo m!"{← storeBoundary "MINUS_GLOBAL_COORDINATES_TYPED"}"
  have hEvalσ := hσ.continuous
  run_tac Lean.logInfo m!"{← storeBoundary "MINUS_EVALUATION_CONTINUOUS"}"
  have hChart : Continuous p := (sphereMap_smooth c 0).continuous
  have hChartσ : Continuous chartσ := hEvalσ.comp hChart
  run_tac Lean.logInfo m!"{← storeBoundary "MINUS_CHART_EVALUATION_CONTINUOUS"}"
  have hCoordSmooth :=
    (S4TwistedUnitaryCoordinateSmooth.twistedMinus_unitary_coordinate_smooth E a b).1
  run_tac Lean.logInfo m!"{← storeBoundary "MINUS_B231_GIVEN_COORDINATE_SMOOTH"}"
  have hRead : ContinuousOn read (Bundle.TotalSpace.proj ⁻¹' U) :=
    hCoordSmooth.continuousOn
  run_tac Lean.logInfo m!"{← storeBoundary "MINUS_B231_GIVEN_COORDINATE_CONTINUOUS"}"

  have hMaps : MapsTo chartσ (Metric.ball x₀ r) (Bundle.TotalSpace.proj ⁻¹' U) :=
    fun _ hx => hBall hx
  run_tac Lean.logInfo m!"{← storeBoundary "MINUS_MAPS_TO_ORIGINAL_VALID_CHART"}"
  have hChartOn : ContinuousOn chartσ (Metric.ball x₀ r) := hChartσ.continuousOn
  have hReadσ : ContinuousOn (read ∘ chartσ) (Metric.ball x₀ r) :=
    hRead.comp (f := chartσ) (s := Metric.ball x₀ r) hChartOn hMaps
  run_tac Lean.logInfo m!"{← storeBoundary "MINUS_CHART_CONTINUITY"}"
  have hRepChart : ∀ᵐ x ∂(volume : Measure E4), σ (p x) = s.1 (p x) :=
    round_ae_in_stereographic_coordinates c (fun y : S4 => σ y = s.1 y) hσRep
  have hRepBall : ∀ᵐ x ∂((volume : Measure E4).restrict (Metric.ball x₀ r)),
      σ (p x) = s.1 (p x) := ae_restrict_of_ae hRepChart
  have hCoordRep : (read ∘ chartσ) =ᵐ[(volume : Measure E4).restrict (Metric.ball x₀ r)]
      (fun x : E4 => coordinates (p x) (s.1 (p x))) := by
    filter_upwards [hRepBall] with x hx
    change coordinates (p x) (σ (p x)) = coordinates (p x) (s.1 (p x))
    exact congrArg (coordinates (p x)) hx
  have hCoordAE : (read ∘ chartσ) =ᵐ[(volume : Measure E4).restrict (Metric.ball x₀ r)] φ :=
    hCoordRep.trans hφ.symm
  run_tac Lean.logInfo m!"{← storeBoundary "MINUS_UNWEIGHTED_AE"}"
  have hPoint := Measure.eqOn_open_of_ae_eq hCoordAE Metric.isOpen_ball
    hReadσ hφSmooth.continuous.continuousOn
  run_tac Lean.logInfo m!"{← storeBoundary "MINUS_POINTWISE"}"
  intro x hx
  have hEq : coordinates (p x) (σ (p x)) = φ x := hPoint hx
  have hParseval : (∑ j : B, ‖inner ℂ (columns j (p x)) (σ (p x))‖ ^ 2) = ‖σ (p x)‖ ^ 2 :=
    (((S4TwistedUnitaryColumns.twistedMinus_unitary_columns E a b).2 (p x) (hBall hx)).2 (σ (p x))).2
  have hNorm : ‖σ (p x)‖ = ‖coordinates (p x) (σ (p x))‖ :=
    norm_eq_coordinate_norm (σ (p x)) (fun j => inner ℂ (columns j (p x)) (σ (p x))) hParseval
  run_tac Lean.logInfo m!"{← storeBoundary "MINUS_NORM"}"
  exact ⟨hEq, hNorm.trans (congrArg norm hEq)⟩

run_cmd recordBoundary "MINUS_READBACK_DONE"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeChartSpectralRepresentativeExactReadback
