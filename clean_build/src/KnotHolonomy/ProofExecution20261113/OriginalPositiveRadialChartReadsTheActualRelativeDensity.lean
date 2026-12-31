import KnotHolonomy.ProofExecution20261113.OriginalRadialTestDensityRetainsItsSignedFrameDeterminant
import KnotHolonomy.ProofExecution20261113.OriginalPositiveChartPullbackReadsTheSignedVolumeCoefficient

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module
open scoped Topology ContDiff MeasureTheory ENNReal Matrix.Norms.Elementwise Manifold BigOperators Bundle InnerProductSpace
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
open OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 9500000
open OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary
open OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
open OriginalGlobalNativeRelativeThreeFormReadsItsAbelianCenter
open OriginalRadialTestWedgeReadsTheActualHorizontalCurvature
open OriginalRadialTestDensityRetainsItsSignedFrameDeterminant OriginalPositiveChartPullbackReadsTheSignedVolumeCoefficient

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveRadialChartReadsTheActualRelativeDensity

universe u

theorem the_positive_radial_chart_reads_the_actual_relative_density :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (ψ : ASDGeometry.Complement S.completion → ℝ) (τ : Model 4 → ASDGeometry.Complement S.completion)
    (y₀ : Model 4) (b : ASDGeometry.Complement S.completion)
    (a : Fin 4 → ℝ) (f : Fin 4 → Fin 4 → ℝ) (x y r s F : ℝ),
    let p := τ y₀
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun i : Fin 4 => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ y₀
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y₀).symm (E i))
    let e := extChartAt (𝓡 4) b
    let D := fderiv ℝ (e ∘ τ) y₀
    let z := e p
    let x₀ := originalRelativeNativeChartCenter p
    let J := originalRelativeActualCenterTangentEquiv S.bundle p
    let A₀ := originalNativeMatrixColumn S.bundle A p
    let B₀ := originalNativeMatrixColumn S.bundle B p
    let P := fun u : TangentSpace (𝓡 4) p =>
      ∑ l : Fin 4, (J.symm u) l • (A₀ l x₀ - B₀ l x₀)
    let FA := fun (C : RankForm) (u v : TangentSpace (𝓡 4) p) =>
      ∑ l : Fin 4, ∑ m : Fin 4, ((J.symm u) l * (J.symm v) m) • rank_curv C l m x₀
    let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates S.completion p (w j)).ofLp i
    let V := ASDGeometry.volumeCoefficient S.completion S.metricData.metric p
    0 < r → x ^ 2 + y ^ 2 = r ^ 2 →
    f 0 1 = F → (∀ i j, i < j → 2 ≤ j → f i j = 0) →
    a 2 = omega * y / r ^ 2 → a 3 = -(omega * x / r ^ 2) →
    mvfderiv (𝓡 4) ψ p (w 0) = 0 → mvfderiv (𝓡 4) ψ p (w 1) = 0 →
    mvfderiv (𝓡 4) ψ p (w 2) = s * x / r → mvfderiv (𝓡 4) ψ p (w 3) = s * y / r →
    ∀ H : RankMatrix, (Matrix.trace (H * H)).re = -2 →
    (∀ i, P (w i) = a i • H) →
    (∀ i j, i < j → FA A₀ (w i) (w j) = f i j • H) →
    (∀ i j, i < j → FA B₀ (w i) (w j) = 0) →
    MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) τ y₀ → p ∈ e.source → 0 < V * M.det →
    V ≠ 0 ∧
    nativeDifferentialWedgedWithRelative S A B ψ p w =
      omega / (4 * Real.pi ^ 2) * (s / r) * F ∧
    nativeRelativeDerivativeDensity S A B ψ p * (V * M.det) =
      omega / (4 * Real.pi ^ 2) * (s / r) * F ∧
    nativeRelativeDerivativeDensity S A B ψ p =
      (omega / (4 * Real.pi ^ 2) * (s / r) * F) / (V * M.det) ∧
    D.det ≠ 0 ∧
    |D.det| * AdjointCoordinateDensity.density S.completion S.metricData.metric b z = V * M.det ∧
    nativeRelativeDerivativeDensity S A B ψ p *
      (|D.det| * AdjointCoordinateDensity.density S.completion S.metricData.metric b z) =
        omega / (4 * Real.pi ^ 2) * (s / r) * F := by
  intro K d ν omega S A B ψ τ y₀ b a f x y r s F p E w e D z x₀ J A₀ B₀ P FA M V
    hr hrad h01 hz ha2 ha3 h0 h1 h2 h3 H htrace hP hA hB ht hp hpos
  have hM : M.det ≠ 0 := right_ne_zero_of_mul hpos.ne'
  obtain ⟨hv, hw, hd, hdiv⟩ :=
    the_radial_test_density_retains_its_signed_frame_determinant S A B ψ p w a f x y r s F
      hr hrad h01 hz ha2 ha3 h0 h1 h2 h3 H htrace hP hA hB hM
  obtain ⟨_, _, _, he, hn, _⟩ :=
    the_positive_chart_pullback_reads_the_signed_volume_coefficient S τ y₀ b ht hp hpos
  refine ⟨hv, hw, hd, hdiv, hn, he, ?_⟩
  rw [he]
  exact hd

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (ψ : ASDGeometry.Complement S.completion → ℝ) (τ : Model 4 → ASDGeometry.Complement S.completion)
    (y₀ : Model 4) (b : ASDGeometry.Complement S.completion)
    (a : Fin 4 → ℝ) (f : Fin 4 → Fin 4 → ℝ) (x y r s F : ℝ),
    let p := τ y₀
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun i : Fin 4 => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ y₀
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y₀).symm (E i))
    let e := extChartAt (𝓡 4) b
    let D := fderiv ℝ (e ∘ τ) y₀
    let z := e p
    let x₀ := originalRelativeNativeChartCenter p
    let J := originalRelativeActualCenterTangentEquiv S.bundle p
    let A₀ := originalNativeMatrixColumn S.bundle A p
    let B₀ := originalNativeMatrixColumn S.bundle B p
    let P := fun u : TangentSpace (𝓡 4) p =>
      ∑ l : Fin 4, (J.symm u) l • (A₀ l x₀ - B₀ l x₀)
    let FA := fun (C : RankForm) (u v : TangentSpace (𝓡 4) p) =>
      ∑ l : Fin 4, ∑ m : Fin 4, ((J.symm u) l * (J.symm v) m) • rank_curv C l m x₀
    let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates S.completion p (w j)).ofLp i
    let V := ASDGeometry.volumeCoefficient S.completion S.metricData.metric p
    0 < r → x ^ 2 + y ^ 2 = r ^ 2 →
    f 0 1 = F → (∀ i j, i < j → 2 ≤ j → f i j = 0) →
    a 2 = omega * y / r ^ 2 → a 3 = -(omega * x / r ^ 2) →
    mvfderiv (𝓡 4) ψ p (w 0) = 0 → mvfderiv (𝓡 4) ψ p (w 1) = 0 →
    mvfderiv (𝓡 4) ψ p (w 2) = s * x / r → mvfderiv (𝓡 4) ψ p (w 3) = s * y / r →
    ∀ H : RankMatrix, (Matrix.trace (H * H)).re = -2 →
    (∀ i, P (w i) = a i • H) →
    (∀ i j, i < j → FA A₀ (w i) (w j) = f i j • H) →
    (∀ i j, i < j → FA B₀ (w i) (w j) = 0) →
    MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) τ y₀ → p ∈ e.source → 0 < V * M.det →
    V ≠ 0 ∧
    nativeDifferentialWedgedWithRelative S A B ψ p w =
      omega / (4 * Real.pi ^ 2) * (s / r) * F ∧
    nativeRelativeDerivativeDensity S A B ψ p * (V * M.det) =
      omega / (4 * Real.pi ^ 2) * (s / r) * F ∧
    nativeRelativeDerivativeDensity S A B ψ p =
      (omega / (4 * Real.pi ^ 2) * (s / r) * F) / (V * M.det) ∧
    D.det ≠ 0 ∧
    |D.det| * AdjointCoordinateDensity.density S.completion S.metricData.metric b z = V * M.det ∧
    nativeRelativeDerivativeDensity S A B ψ p *
      (|D.det| * AdjointCoordinateDensity.density S.completion S.metricData.metric b z) =
        omega / (4 * Real.pi ^ 2) * (s / r) * F := the_positive_radial_chart_reads_the_actual_relative_density.{u}

end KnotHolonomy.ProofExecution20261113.OriginalPositiveRadialChartReadsTheActualRelativeDensity
