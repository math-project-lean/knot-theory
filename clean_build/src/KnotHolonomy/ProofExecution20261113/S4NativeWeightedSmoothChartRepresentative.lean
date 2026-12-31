import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure
import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryColumns
import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
import KnotHolonomy.ProofExecution20261113.S4TwistedChartCompactTests
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section

open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.ambiguousOpen false

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4NativeWeightedSmoothChartRepresentative

open Set
open Function
open Filter
open Bundle
open Manifold
open Module
open _root_.Topology
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
open KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle
open KnotHolonomy.ProofExecution20261113.S4TwistedClifford
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
open scoped BigOperators
open scoped _root_.Topology
open scoped Manifold
open scoped ContDiff
open scoped TensorProduct
open scoped InnerProductSpace
open scoped Matrix
open scoped Matrix.Norms.Elementwise
open scoped ComplexConjugate
open scoped MeasureTheory

universe u

private abbrev S4 := S4StereographicMetric.S4
private abbrev E4 := S4StereographicMetric.E4

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B432:{stage}:NOT_PASS {← IO.monoMsNow}"

private def recordProofBoundary (stage : String) : IO Unit := do
  let message := s!"B432:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if (cwd.parent.bind fun p => p.fileName) == some "B432" then
    IO.FS.withFile "B432_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "ORIGINAL_CHART_GEOMETRY_START"

private def originalChart (c : Bool) : OpenPartialHomeomorph S4 E4 :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH else RoundS4CyclicGeometry.chartZeroOPH

private theorem chart_target (c : Bool) : (originalChart c).target = Set.univ := by
  cases c
  · exact RoundS4CyclicGeometry.chartZero_target
  · exact RoundS4CyclicGeometry.chartInfinity_target

private theorem chart_inverse (c : Bool) (x : E4) : (originalChart c).symm x = sphereMap c x := by
  cases c
  · exact (RoundS4CyclicGeometry.chartZeroOPH_inverse_literal x).trans
      (congrFun S4StereographicTransitionPositive.actual_chart_transition.1 x)
  · exact (RoundS4CyclicGeometry.chartInfinityOPH_inverse_literal x).trans
      (congrFun S4StereographicTransitionPositive.actual_chart_transition.2.1 x)

private theorem sphereMap_injective (c : Bool) : Function.Injective (sphereMap c) := by
  intro x y h
  have hInverse (z : E4) : originalChart c (sphereMap c z) = z := by
    rw [← chart_inverse c z]
    exact (originalChart c).right_inv (by rw [chart_target]; exact Set.mem_univ _)
  rw [← hInverse x, ← hInverse y, h]

private theorem sphereMap_open (c : Bool) : IsOpenMap (sphereMap c) := by
  intro V hV
  have hSymm : (originalChart c).symm = sphereMap c := funext (chart_inverse c)
  rw [← hSymm]
  apply (originalChart c).isOpen_image_symm_of_subset_target hV
  rw [chart_target]
  exact Set.subset_univ _

private theorem sphereMap_openEmbedding (c : Bool) :
    Topology.IsOpenEmbedding (sphereMap c) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (sphereMap_smooth c 0).continuous (sphereMap_injective c) (sphereMap_open c)

private abbrev chartDensity (x : E4) := ENNReal.ofReal (conformalFactor x ^ 4)

private theorem ae_restrict_round_chart_iff (c : Bool) {D : Set E4}
    (hD : MeasurableSet D) (P : S4 → Prop) :
    (∀ᵐ y ∂(S4RoundVolume.roundVolume.restrict (sphereMap c '' D)), P y) ↔
      ∀ᵐ x ∂(((volume : Measure E4).restrict D).withDensity chartDensity), P (sphereMap c x) := by
  have hp : MeasurableEmbedding (sphereMap c) := (sphereMap_openEmbedding c).measurableEmbedding
  have hMeasure :
      S4RoundVolume.roundVolume.restrict (sphereMap c '' D) =
        Measure.map (sphereMap c) (((volume : Measure E4).restrict D).withDensity chartDensity) := by
    rw [(S4OutwardRoundVolumeMeasure.roundVolume_stereographic_integral c).1,
      hp.restrict_map, Set.preimage_image_eq D hp.injective, restrict_withDensity hD]
  rw [hMeasure]
  exact hp.ae_map_iff

run_cmd recordBoundary "ORIGINAL_CHART_RESTRICTED_MEASURE_READY"

private theorem reconstructed_section_ae_on_image
    {V : S4 → Type u} [∀ y, NormedAddCommGroup (V y)] [∀ y, InnerProductSpace ℂ (V y)]
    (c : Bool) (U : Set S4) (x₀ : E4) (r : ℝ)
    (column : (Fin 2 × Fin 2) → (y : S4) → V y) (s τ : (y : S4) → V y)
    (φ : E4 → EuclideanSpace ℂ (Fin 2 × Fin 2))
    (hBall : Metric.ball x₀ r ⊆ sphereMap c ⁻¹' U)
    (hφ : φ =ᵐ[(((volume : Measure E4).restrict (Metric.ball x₀ r)).withDensity chartDensity)]
      fun x => (WithLp.toLp 2 (fun j => inner ℂ (column j (sphereMap c x)) (s (sphereMap c x))) :
        EuclideanSpace ℂ (Fin 2 × Fin 2)))
    (hEval : ∀ x : E4, τ (sphereMap c x) =
      ∑ j : Fin 2 × Fin 2, φ x j • column j (sphereMap c x))
    (hReconstruct : ∀ y : S4, y ∈ U →
      (∑ j : Fin 2 × Fin 2, inner ℂ (column j y) (s y) • column j y) = s y) :
    ∀ᵐ y ∂(S4RoundVolume.roundVolume.restrict (sphereMap c '' Metric.ball x₀ r)), τ y = s y := by
  apply (ae_restrict_round_chart_iff c Metric.isOpen_ball.measurableSet (fun y => τ y = s y)).2
  have hBallAE :
      ∀ᵐ x ∂(((volume : Measure E4).restrict (Metric.ball x₀ r)).withDensity chartDensity),
        x ∈ Metric.ball x₀ r :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem Metric.isOpen_ball.measurableSet)
  filter_upwards [hBallAE, hφ] with x hx hφx
  calc
    τ (sphereMap c x) = ∑ j : Fin 2 × Fin 2, φ x j • column j (sphereMap c x) := hEval x
    _ = ∑ j : Fin 2 × Fin 2, inner ℂ (column j (sphereMap c x)) (s (sphereMap c x)) •
        column j (sphereMap c x) := by
      apply Finset.sum_congr rfl
      intro j _
      have hCoordinate := congrArg (fun z : EuclideanSpace ℂ (Fin 2 × Fin 2) => z j) hφx
      change φ x j = inner ℂ (column j (sphereMap c x)) (s (sphereMap c x)) at hCoordinate
      rw [hCoordinate]
    _ = s (sphereMap c x) := hReconstruct _ (hBall hx)

run_cmd recordBoundary "WEIGHTED_FINITE_COLUMNS_READY"

theorem twistedPlus_smooth_chart_representative_pushes_to_round_section :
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
        φ =ᵐ[(μ.restrict (Metric.ball x₀ r)).withDensity
          (fun x : E4 => ENNReal.ofReal (conformalFactor x ^ 4))]
          (fun x : E4 => coordP (p x) (s.1 (p x))) →
        let O := p '' Metric.ball x₀ r;
        ∃ τ : (y : S4) → TwistedPlus E y,
          IsOpen O ∧ p x₀ ∈ O ∧
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun y : S4 => Bundle.TotalSpace.mk' TensorModel (E := TwistedPlus E) y (τ y)) ∧
          (∀ᵐ y ∂(ν.restrict O), τ y = s.1 y) := by
  run_tac do
    liftM (recordProofBoundary "PLUS_PROOF_ENTERED")
  intro E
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
  intro s x₀ r φ hr hBall hSmooth hCompact hSupport hφ
  run_tac do
    liftM (recordProofBoundary "PLUS_LITERAL_ORIGINAL_INPUTS")
  obtain ⟨τ, hτ, hEval, _⟩ :=
    S4TwistedChartCompactTests.twistedPlus_global_compact_chart_test E a b c φ
      hSmooth hCompact hSupport
  run_tac do
    liftM (recordProofBoundary "PLUS_ACTUAL_SMOOTH_CHART_SECTION")
  let columns (j : Fin 2 × Fin 2) (y : S4) : TwistedPlus E y :=
    ((S4LocalTwistedCharts.plusChart a).symmL ℂ y (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
      S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 y
  have hColumns := (S4TwistedUnitaryColumns.twistedPlus_unitary_columns E a b).2
  run_tac do
    liftM (recordProofBoundary "PLUS_ACTUAL_UNITARY_RECONSTRUCTION")
  refine ⟨τ, (sphereMap_openEmbedding c).isOpenMap _ Metric.isOpen_ball,
    ⟨x₀, Metric.mem_ball_self hr, rfl⟩, hτ, ?_⟩
  exact reconstructed_section_ae_on_image (V := TwistedPlus E)
    c (S4LocalTwistedCharts.plusBase E a b) x₀ r columns s.1 τ φ hBall hφ hEval
    (fun y hy => ((hColumns y hy).2 (s.1 y)).1)

run_cmd recordBoundary "PLUS_EXACT_REPRESENTATIVE_READY"

theorem twistedMinus_smooth_chart_representative_pushes_to_round_section :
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
        φ =ᵐ[(μ.restrict (Metric.ball x₀ r)).withDensity
          (fun x : E4 => ENNReal.ofReal (conformalFactor x ^ 4))]
          (fun x : E4 => coordM (p x) (s.1 (p x))) →
        let O := p '' Metric.ball x₀ r;
        ∃ τ : (y : S4) → TwistedMinus E y,
          IsOpen O ∧ p x₀ ∈ O ∧
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun y : S4 => Bundle.TotalSpace.mk' TensorModel (E := TwistedMinus E) y (τ y)) ∧
          (∀ᵐ y ∂(ν.restrict O), τ y = s.1 y) := by
  run_tac do
    liftM (recordProofBoundary "MINUS_PROOF_ENTERED")
  intro E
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
  intro s x₀ r φ hr hBall hSmooth hCompact hSupport hφ
  run_tac do
    liftM (recordProofBoundary "MINUS_LITERAL_ORIGINAL_INPUTS")
  obtain ⟨τ, hτ, hEval, _⟩ :=
    S4TwistedChartCompactTests.twistedMinus_global_compact_chart_test E a b c φ
      hSmooth hCompact hSupport
  run_tac do
    liftM (recordProofBoundary "MINUS_ACTUAL_SMOOTH_CHART_SECTION")
  let columns (j : Fin 2 × Fin 2) (y : S4) : TwistedMinus E y :=
    ((S4LocalTwistedCharts.minusChart a).symmL ℂ y (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
      S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 y
  have hColumns := (S4TwistedUnitaryColumns.twistedMinus_unitary_columns E a b).2
  run_tac do
    liftM (recordProofBoundary "MINUS_ACTUAL_UNITARY_RECONSTRUCTION")
  refine ⟨τ, (sphereMap_openEmbedding c).isOpenMap _ Metric.isOpen_ball,
    ⟨x₀, Metric.mem_ball_self hr, rfl⟩, hτ, ?_⟩
  exact reconstructed_section_ae_on_image (V := TwistedMinus E)
    c (S4LocalTwistedCharts.minusBase E a b) x₀ r columns s.1 τ φ hBall hφ hEval
    (fun y hy => ((hColumns y hy).2 (s.1 y)).1)

run_cmd recordBoundary "MINUS_EXACT_REPRESENTATIVE_READY"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeWeightedSmoothChartRepresentative
