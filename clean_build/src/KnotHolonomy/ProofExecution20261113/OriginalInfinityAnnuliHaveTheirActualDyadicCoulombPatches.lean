import KnotHolonomy.ProofExecution20261113.OriginalInfinityAnnularPatchesHaveTheirActualCoulombGauges

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Filter MeasureTheory Matrix Function
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofExecution20261113.OriginalInfinityAnnuliHaveTheirActualDyadicCoulombPatches

universe u

private def ExpectedActualType0 : Prop := (
  ∀ R : ℝ, let r := fun n : ℕ => R / (2 : ℝ)^n
    0 < R → (∀ n, 0 < r n ∧ r n ≤ R ∧ r (n+1) = r n / 2) ∧
      StrictAnti r ∧ Tendsto r atTop (𝓝 0)
)

private def ExpectedActualType1 : Prop := (
  ∀ R : ℝ, let r := fun n : ℕ => R / (2 : ℝ)^n 
    let D := fun n : ℕ => {x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | r n / 2 ≤ ‖x‖ ∧ ‖x‖ < r n}
    0 < R → (∀ n, MeasurableSet (D n)) ∧ Pairwise (fun n m => Disjoint (D n) (D m)) ∧
      (⋃ n, D n) = Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) R \ {0}
)

private def ExpectedActualType2 : Prop := (
  ∀ R : ℝ, let r := fun n : ℕ => R / (2 : ℝ)^n 
    let D := fun n : ℕ => {x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | r n / 2 ≤ ‖x‖ ∧ ‖x‖ < r n} 
    let A := fun n : ℕ => {x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | r n / 4 < ‖x‖ ∧ ‖x‖ < 2 * r n}
    0 < R → (∀ n, IsOpen (A n) ∧ D n ⊆ A n) ∧
      ∀ n m, n + 3 ≤ m → Disjoint (A n) (A m)
)

private def ExpectedActualType3 : Prop := (
  ∀ (R : ℝ) (e : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ≥0∞), let r := fun n : ℕ => R / (2 : ℝ)^n 
    let D := fun n : ℕ => {x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | r n / 2 ≤ ‖x‖ ∧ ‖x‖ < r n}
    0 < R → Measurable e →
      (∑' n : ℕ, ∫⁻ x in D n, e x ∂(volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)) =
        ∫⁻ x in (Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) R \ {0}), e x ∂(volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
)

private def ExpectedActualType4 : Prop := (
  ∀ (R : ℝ) (e : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ≥0∞), let r := fun n : ℕ => R / (2 : ℝ)^n 
    let A := fun n : ℕ => {x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | r n / 4 < ‖x‖ ∧ ‖x‖ < 2 * r n}
    0 < R → Measurable e →
      (∑' n : ℕ, ∫⁻ x in A n, e x ∂(volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)) ≤
        3 * ∫⁻ x in (Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (2 * R)), e x ∂(volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
)

private def ExpectedActualType5 : Prop := (
  ∀ (R s : ℝ) (c : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (n m : ℕ) (b : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), let r := fun n : ℕ => R / (2 : ℝ)^n
    let f := fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => r n • (c + s • x)
    let g := fun y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => r m • (b + s • y)
    let T := fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => s⁻¹ • (((r n / r m) • (c + s • x)) - b)
    0 < R → 0 < s → (∃ e : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 ≃ₜ KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, e.toFun = f) ∧
      (∃ e : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 ≃ₜ KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, e.toFun = g) ∧ (∀ x, g (T x) = f x) ∧
      (∀ x, s⁻¹ • (((r m / r n) • (b + s • T x)) - c) = x)
)

private def ExpectedActualType6 : Prop := (
  ∀ (R s : ℝ) (c : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (n : ℕ) (Q : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
      (G : Fin 4 → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V), let r := fun n : ℕ => R / (2 : ℝ)^n
    let f := fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => r n • (c + s • x)
    let e := fun x => KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (fun i j => G i j x)
    let e' := fun x => KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (fun i j => (r n * s)^2 • G i j (f x))
    0 < R → 0 < s → MeasurableSet Q → IntegrableOn e (f '' Q) (volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) →
      IntegrableOn e' Q (volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) ∧
        (∫ x in Q, e' x ∂(volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)) = ∫ x in f '' Q, e x ∂(volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
)

private def ExpectedActualType7 : Prop := (
  ∀ (R s : ℝ) (c : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (n : ℕ), let r := fun n : ℕ => R / (2 : ℝ)^n 
    let A := fun n : ℕ => {x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | r n / 4 < ‖x‖ ∧ ‖x‖ < 2 * r n}
    0 < R → 0 < s →
    (fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => c + s • x) '' Metric.closedBall 0 1 ⊆
      {x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | 1/4 < ‖x‖ ∧ ‖x‖ < 2} →
    (fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => r n • (c + s • x)) '' Metric.closedBall 0 1 ⊆ A n
)

private def ExpectedActualType8 : Prop := (
  ∀ (R : ℝ) (e : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ≥0∞), let r := fun n : ℕ => R / (2 : ℝ)^n
    0 < R → Measurable e →
    (∫⁻ x in (Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) R \ {0}), e x ∂(volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)) < ⊤ →
    Tendsto (fun n => ∫⁻ x in (Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (r n) \ {0}), e x ∂(volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4))
      atTop (𝓝 0)
)

private def ExpectedActualType9 : Prop := (
  ∀ (R s : ℝ) (c : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (n : ℕ) (Q : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), let r := fun n : ℕ => R / (2 : ℝ)^n
    let f := fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => r n • (c + s • x)
    0 < R → 0 < s → MeasurableSet Q →
    (volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (f '' Q) =
      ENNReal.ofReal ((r n * s)^4) * (volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) Q
)

private def ExpectedActualType10 : Prop := (
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∃ (X : Submodule ℝ (KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2)) (tr : KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues.BoundaryTrace 2 X) (δg ε C : ℝ),
    KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.actualTraceGraph X tr ∧ IsClosed (X : Set (KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2)) ∧ CompleteSpace X ∧
    0 < δg ∧ 0 < ε ∧ 0 < C ∧
    ∀ (ρ : ℝ) (Av : Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V) (Fv : Fin 4 → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V),
      let a : ℝ := 1/4
      let a' : ℝ := 1/2
      let b' : ℝ := 1
      let b : ℝ := 2
      let ext := {x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | ρ < ‖x‖}
      let band := {x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | a' ≤ ‖x‖ ∧ ‖x‖ ≤ b'}
      let outer := {x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | a < ‖x‖ ∧ ‖x‖ < b}
      let A := fun i x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (Av i x)
      let F := KnotHolonomy.ProofExecution20261113.OriginalWeakPolarFramesCarryTheirActualNativeCurvature.nativeMatrixCurvature A (fun l k => KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets.derivativeRow (A k) l)
      let B := fun i x => ∑ j : Fin 4, KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive.jacobian x j i • Av j (KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive.transition x)
      let Gv := fun i j x =>
        ∑ k : Fin 4, ∑ l : Fin 4, (KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive.jacobian x k i * KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive.jacobian x l j) • Fv k l (KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive.transition x)
      let Br := fun (r : ℝ) i x => r • B i (r • x)
      let Gr := fun (r : ℝ) i j x => r ^ 2 • Gv i j (r • x)
      let g : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.MetricField := fun _ => 1
      let d : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ := fun _ => 1
      0 < ρ →
      (∀ i, ContDiffOn ℝ ∞ (Av i) ext) →
      (∀ x ∈ ext, (∀ i j, KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (Fv i j x) = F i j x ∧ Fv i j x = -Fv j i x) ∧
        ∀ p : Fin 6, Fv (KnotHolonomy.FullContracts20261013.ASDGeometry.pairFirst p) (KnotHolonomy.FullContracts20261013.ASDGeometry.pairSecond p) x +
          Fv (KnotHolonomy.FullContracts20261013.ASDGeometry.pairFirst (KnotHolonomy.FullContracts20261013.ASDGeometry.complementaryPair p)) (KnotHolonomy.FullContracts20261013.ASDGeometry.pairSecond (KnotHolonomy.FullContracts20261013.ASDGeometry.complementaryPair p)) x = 0) →
      IntegrableOn (fun x => KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (fun i j => Fv i j x)) ext (volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) →
      ∃ (s δ : ℝ) (centers : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), 0 < s ∧ s ≤ 1 ∧ 0 < δ ∧ δ * b ≤ ρ⁻¹ ∧
        (centers : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) ⊆ band ∧ band ⊆ ⋃ c ∈ centers, Metric.ball c (s / 8) ∧
        (∀ c ∈ centers, (fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => c + s • x) '' KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.ClosedBall ⊆ outer) ∧
        ∃ R : ℝ, 0 < R ∧ R < δ ∧
        (⋃ n : ℕ, {x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | (R / (2 : ℝ)^n) / 2 ≤ ‖x‖ ∧ ‖x‖ < R / (2 : ℝ)^n}) =
          Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) R \ {0} ∧
        (∀ n : ℕ, {x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | (R / (2 : ℝ)^n) / 2 ≤ ‖x‖ ∧ ‖x‖ < R / (2 : ℝ)^n} ⊆
          ⋃ c ∈ centers, (fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => (R / (2 : ℝ)^n) • (c + s • x)) ''
            Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1/8)) ∧
        ∀ (n : ℕ), let r := R / (2 : ℝ)^n
          ∀ c ∈ centers,
          let ψ := fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => c + s • x
          let J := fun l k x =>
            fderiv ℝ (Br r k) x (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.basis l)
          let H := fun i j x => s ^ 2 • Gr r i j (ψ x)
          let energy := fun x => KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (fun i j => H i j x)
          ∃ (Ain a : Fin 4 → X) (Fchart : KnotHolonomy.ProofExecution20261113.OriginalDilationCurvatureHasItsActualCriticalSlots.Curvature 2)
            (v : KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.GaugeSecondJet) (U : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) (a₄ : Fin 4 → Lp KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V 4 KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ),
            (∀ i, (fun x => (Ain i).val.1 x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x => s • Br r i (ψ x)) ∧
            (∀ j i, (fun x => (Ain i).val.2 j x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x => s ^ 2 • J j i (ψ x)) ∧
            (∀ i j, (fun x => Fchart i j x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] H i j) ∧
            Integrable energy KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ ∧
            KnotHolonomy.ProofExecution20261113.OriginalWeakCurvatureKeepsItsActualWeightedEnergy.actualWeakBallCurvatureEnergy g d Fchart = ENNReal.ofReal (∫ x, energy x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ) ∧
            (∫ x, energy x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ) < ε ^ 2 ∧
            KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.weakMatrixSecond v ∧ Measurable U ∧
            ((fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => v.1 x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x => (U x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) ∧
            (∀ᵐ x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ, ∀ i, v.2.1 i x =
              (U x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) * KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead ((Ain i).val.1 x) -
                KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead ((a i).val.1 x) * (U x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) ∧
            KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues.traceNormal tr (KnotHolonomy.ProofExecution20261113.OriginalBallMetricChoicesShareTheirActualFirstRows.normalFromGram g) a =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.σ] (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.Sphere → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V) ∧
            KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues.metricDelta d g (fun i => (a i).val) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V) ∧
            (∀ i, (fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => a₄ i x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x => (a i).val.1 x) ∧
            ‖a₄‖ < δg ∧ ‖(fun i => (a i).val)‖ + ‖a₄‖ ≤ C * Real.sqrt (∫ x, energy x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ) ∧
            (∀ᵐ x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ, ∀ i j,
              KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.curvatureRow (fun k => (a k).val.1 x) (fun l k => (a k).val.2 l x) i j =
                KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.actualAd (U x) (H i j x))
)

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V ClosedBall)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open OriginalInfinityAnnularPatchesHaveTheirActualCoulombGauges
  (the_actual_annular_affine_patch_keeps_its_exact_restricted_energy
    the_actual_small_infinity_annuli_supply_their_same_patch_coulomb_gauges)

private def dyadicRadius (R : ℝ) (n : ℕ) : ℝ := R / (2 : ℝ)^n

private def shell (R : ℝ) (n : ℕ) : Set E4 :=
  {x | dyadicRadius R n / 2 ≤ ‖x‖ ∧ ‖x‖ < dyadicRadius R n}

private def buffer (R : ℝ) (n : ℕ) : Set E4 :=
  {x | dyadicRadius R n / 4 < ‖x‖ ∧ ‖x‖ < 2 * dyadicRadius R n}

private theorem radius_pos {R : ℝ} (hR : 0 < R) (n : ℕ) : 0 < dyadicRadius R n :=
  div_pos hR (by positivity)

private theorem radius_zero (R : ℝ) : dyadicRadius R 0 = R := by simp [dyadicRadius]

private theorem radius_le {R : ℝ} (hR : 0 < R) (n : ℕ) : dyadicRadius R n ≤ R :=
  div_le_self hR.le (one_le_pow₀ (by norm_num))

private theorem radius_succ (R : ℝ) (n : ℕ) :
    dyadicRadius R (n + 1) = dyadicRadius R n / 2 := by
  simp only [dyadicRadius, pow_succ, div_div]

private theorem radius_strictAnti {R : ℝ} (hR : 0 < R) : StrictAnti (dyadicRadius R) :=
  strictAnti_nat_of_succ_lt fun n => by rw [radius_succ]; linarith [radius_pos hR n]

private theorem radius_tendsto (R : ℝ) : Tendsto (dyadicRadius R) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  change Tendsto (fun n : ℕ => R / (2 : ℝ)^n) atTop (𝓝 0)
  simpa only [div_eq_mul_inv, inv_pow, mul_zero] using h.const_mul R

theorem the_actual_dyadic_radii_have_their_exact_decay_and_successor : ExpectedActualType0 := by
  intro R r hR
  exact ⟨fun n => ⟨radius_pos hR n, radius_le hR n, radius_succ R n⟩,
    radius_strictAnti hR, radius_tendsto R⟩

private theorem shell_measurable (R : ℝ) (n : ℕ) : MeasurableSet (shell R n) :=
  (measurableSet_le measurable_const continuous_norm.measurable).inter
    (measurableSet_lt continuous_norm.measurable measurable_const)

private theorem shell_disjoint {R : ℝ} (hR : 0 < R) :
    Pairwise fun n m => Disjoint (shell R n) (shell R m) := by
  have hlt : ∀ n m : ℕ, n < m → Disjoint (shell R n) (shell R m) := by
    intro n m hnm
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have hl := (radius_strictAnti hR).antitone (Nat.succ_le_of_lt hnm)
    rw [radius_succ] at hl
    exact (not_lt_of_ge (hl.trans hx.1)) hy.2
  intro n m h
  rcases lt_or_gt_of_ne h with hnm | hmn
  · exact hlt n m hnm
  · exact (hlt m n hmn).symm

private theorem shell_union {R : ℝ} (hR : 0 < R) :
    (⋃ n, shell R n) = Metric.ball (0 : E4) R \ {0} := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    have hnR := hn.2.trans_le (radius_le hR n)
    have hn0 : 0 < ‖x‖ := (half_pos (radius_pos hR n)).trans_le hn.1
    exact ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hnR,
      Set.notMem_singleton_iff.mpr (norm_pos_iff.mp hn0)⟩
  · rintro ⟨hx, hx0⟩
    have hxR : ‖x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr (Set.notMem_singleton_iff.mp hx0)
    have hsmall : ∃ n : ℕ, dyadicRadius R (n + 1) ≤ ‖x‖ := by
      obtain ⟨n, hn⟩ := ((tendsto_order.1 (radius_tendsto R)).2 ‖x‖ hxp).exists
      exact ⟨n, ((radius_strictAnti hR) (Nat.lt_succ_self n)).le.trans hn.le⟩
    let n := Nat.find hsmall
    apply Set.mem_iUnion.mpr
    refine ⟨n, ?_, ?_⟩
    · rw [← radius_succ]
      exact Nat.find_spec hsmall
    · cases hn : n with
      | zero => simpa only [hn, radius_zero] using hxR
      | succ k =>
        have hk : k < Nat.find hsmall := by rw [← show n = Nat.find hsmall from rfl, hn]; omega
        have hmin := Nat.find_min hsmall hk
        exact lt_of_not_ge (by simpa only [hn] using hmin)

theorem the_actual_half_open_shells_partition_their_punctured_ball : ExpectedActualType1 := by
  intro R r D hR
  exact ⟨shell_measurable R, shell_disjoint hR, shell_union hR⟩

private theorem buffer_open (R : ℝ) (n : ℕ) : IsOpen (buffer R n) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private theorem shell_subset_buffer {R : ℝ} (hR : 0 < R) (n : ℕ) : shell R n ⊆ buffer R n := by
  intro x hx
  have hp := radius_pos hR n
  exact ⟨lt_of_lt_of_le (by linarith) hx.1, hx.2.trans (by linarith)⟩

private theorem buffer_disjoint {R : ℝ} (hR : 0 < R) {n m : ℕ} (h : n + 3 ≤ m) :
    Disjoint (buffer R n) (buffer R m) := by
  have hle := (radius_strictAnti hR).antitone h
  have he : dyadicRadius R (n + 3) = dyadicRadius R n / 8 := by
    change dyadicRadius R (n + 1 + 1 + 1) = _
    rw [radius_succ, radius_succ, radius_succ]
    ring
  rw [he] at hle
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  exact (not_lt_of_ge (by linarith only [hle, hx.1])) hy.2

theorem the_actual_buffered_shell_overlaps_only_its_nearby_scales : ExpectedActualType2 := by
  intro R r D A hR
  exact ⟨fun n => ⟨buffer_open R n, shell_subset_buffer hR n⟩,
    fun _ _ => buffer_disjoint hR⟩

theorem the_actual_shell_partition_counts_each_energy_once : ExpectedActualType3 := by
  intro R e r D hR _he
  change (∑' n, ∫⁻ x in shell R n, e x ∂volume) = _
  rw [← lintegral_iUnion (shell_measurable R) (shell_disjoint hR), shell_union hR]

private theorem buffer_subset_outer {R : ℝ} (hR : 0 < R) (n : ℕ) :
    buffer R n ⊆ Metric.ball (0 : E4) (2 * R) := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  exact hx.2.trans_le (mul_le_mul_of_nonneg_left (radius_le hR n) (by norm_num))

theorem the_actual_buffered_shells_keep_their_summable_energy : ExpectedActualType4 := by
  intro R e r A hR _he
  let w (n : ℕ) := ∫⁻ x in buffer R n, e x ∂volume
  let tot := ∫⁻ x in Metric.ball (0 : E4) (2 * R), e x ∂volume
  change (∑' n, w n) ≤ 3 * tot
  have hclass (k : Fin 3) : (∑' n : ℕ, w (n * 3 + k.val)) ≤ tot := by
    have hsep : Pairwise (fun n m : ℕ =>
        Disjoint (buffer R (n * 3 + k.val)) (buffer R (m * 3 + k.val))) := by
      intro n m h
      rcases lt_or_gt_of_ne h with hn | hm
      · exact buffer_disjoint hR (by omega)
      · exact (buffer_disjoint hR (by omega)).symm
    rw [show (∑' n : ℕ, w (n * 3 + k.val)) =
        ∫⁻ x in ⋃ n : ℕ, buffer R (n * 3 + k.val), e x ∂volume from
      (lintegral_iUnion (fun n => (buffer_open R (n * 3 + k.val)).measurableSet) hsep e).symm]
    exact lintegral_mono_set (iUnion_subset fun n => buffer_subset_outer hR (n * 3 + k.val))
  let idx : Fin 3 × ℕ ≃ ℕ := (Equiv.prodComm (Fin 3) ℕ).trans (Nat.divModEquiv 3).symm
  calc
    (∑' n, w n) = ∑' p : Fin 3 × ℕ, w (idx p) := (idx.tsum_eq w).symm
    _ = ∑ k : Fin 3, ∑' n : ℕ, w (n * 3 + k.val) := by
      rw [ENNReal.tsum_prod', tsum_fintype]
      rfl
    _ ≤ ∑ _ : Fin 3, tot := Finset.sum_le_sum fun k _ => hclass k
    _ = 3 * tot := by simp [nsmul_eq_mul]

open private affineHomeomorphism coordinate_two_square_scale from
  KnotHolonomy.ProofExecution20261113.OriginalInfinityAnnularPatchesHaveTheirActualCoulombGauges
open private map_affine_volume from
  KnotHolonomy.ProofExecution20261113.OriginalWeakAffineRescalingPreservesItsActualCurvatureMass

private theorem cancellation_dilation {r : ℝ} (hr : r ≠ 0) (x : E4) :
    r • r⁻¹ • x = x := by rw [smul_smul, mul_inv_cancel₀ hr, one_smul]

theorem the_actual_dyadic_patch_has_its_exact_affine_coordinates : ExpectedActualType5 := by
  intro R s c n m b r f g T hR hs
  have hn : 0 < r n := radius_pos hR n
  have hm : 0 < r m := radius_pos hR m
  have hT (x : E4) : b + s • T x = (r n / r m) • (c + s • x) := by
    change b + s • s⁻¹ • ((r n / r m) • (c + s • x) - b) = _
    rw [cancellation_dilation hs.ne']
    abel
  refine ⟨⟨affineHomeomorphism (r n • c) (r n * s) (mul_pos hn hs).ne', ?_⟩,
    ⟨affineHomeomorphism (r m • b) (r m * s) (mul_pos hm hs).ne', ?_⟩, ?_, ?_⟩
  · funext x
    change r n • c + (r n * s) • x = r n • (c + s • x)
    rw [smul_add, smul_smul]
  · funext y
    change r m • b + (r m * s) • y = r m • (b + s • y)
    rw [smul_add, smul_smul]
  · intro x
    change r m • (b + s • T x) = r n • (c + s • x)
    rw [hT x, smul_smul, show r m * (r n / r m) = r n by field_simp]
  · intro x
    rw [hT x, smul_smul, show r m / r n * (r n / r m) = 1 by field_simp,
      one_smul, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

private theorem chart_as_affine (r s : ℝ) (c : E4) :
    (fun x : E4 => r • (c + s • x)) = fun x => r • c + (r * s) • x := by
  funext x
  rw [smul_add, smul_smul]

theorem the_actual_dyadic_patch_has_its_same_restricted_energy : ExpectedActualType6 := by
  intro R s c n Q G r f e e' hR hs hQ hE
  have hp : 0 < r n * s := mul_pos (radius_pos hR n) hs
  have hψ : f = fun x : E4 => r n • c + (r n * s) • x := chart_as_affine (r n) s c
  have he' : e' = fun x : E4 => (r n * s)^4 * e (r n • c + (r n * s) • x) := by
    funext x
    change coordinateTwoSquare (fun i j => (r n * s)^2 • G i j (f x)) = _
    rw [coordinate_two_square_scale, hψ]
  rw [hψ] at hE ⊢
  rw [he']
  exact the_actual_annular_affine_patch_keeps_its_exact_restricted_energy e Q
    (r n • c) (r n * s) hp hQ hE

theorem the_actual_dyadic_buffer_keeps_its_closed_patch_inside_one_annulus : ExpectedActualType7 := by
  intro R s c n r A hR _hs hImage
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨ha, hb⟩ := hImage (mem_image_of_mem (fun x : E4 => c + s • x) hx)
  have hr : 0 < r n := radius_pos hR n
  change r n / 4 < ‖r n • (c + s • x)‖ ∧ ‖r n • (c + s • x)‖ < 2 * r n
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  exact ⟨by nlinarith only [mul_lt_mul_of_pos_left ha hr],
    by nlinarith only [mul_lt_mul_of_pos_left hb hr]⟩

theorem the_actual_dyadic_punctured_tails_have_vanishing_energy : ExpectedActualType8 := by
  intro R e r hR _he hfinite
  let ν := (volume : Measure E4).withDensity e
  let W (n : ℕ) := Metric.ball (0 : E4) (r n) \ {0}
  have hW (n : ℕ) : MeasurableSet (W n) :=
    Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton _)
  have hmono : Antitone W := by
    intro n m h
    exact Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball ((radius_strictAnti hR).antitone h))
  have hzero : (⋂ n, W n) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    have hxn := Set.mem_iInter.mp hx
    have hx0 : x ≠ 0 := Set.notMem_singleton_iff.mp (hxn 0).2
    have hn := ((tendsto_order.1 (radius_tendsto R)).2 ‖x‖ (norm_pos_iff.mpr hx0)).exists
    obtain ⟨n, hlt⟩ := hn
    have hgt : ‖x‖ < r n := by
      simpa only [Metric.mem_ball, dist_zero_right] using (hxn n).1
    exact (not_lt_of_ge hlt.le) hgt
  have hν : ∃ n, ν (W n) ≠ ⊤ := by
    refine ⟨0, ?_⟩
    rw [show ν (W 0) = ∫⁻ x in W 0, e x ∂volume from withDensity_apply e (hW 0)]
    simpa only [W, show r 0 = R from radius_zero R] using hfinite.ne
  have h := tendsto_measure_iInter_atTop (μ := ν) (fun n => (hW n).nullMeasurableSet) hmono hν
  change Tendsto (fun n => ν (W n)) atTop (𝓝 (ν (⋂ n, W n))) at h
  rw [hzero, measure_empty] at h
  have heq (n : ℕ) : ν (W n) = ∫⁻ x in W n, e x ∂volume := withDensity_apply e (hW n)
  simpa only [heq] using h

theorem the_actual_dyadic_patch_keeps_its_same_four_dimensional_volume : ExpectedActualType9 := by
  intro R s c n Q r f hR hs hQ
  let t := r n * s
  have ht : 0 < t := mul_pos (radius_pos hR n) hs
  have hf : f = fun x : E4 => r n • c + t • x := chart_as_affine (r n) s c
  have hEmb : MeasurableEmbedding f := by
    rw [hf]
    exact (affineHomeomorphism (r n • c) t ht.ne').measurableEmbedding
  have hmap : Measure.map f volume = ENNReal.ofReal ((t ^ 4)⁻¹) • (volume : Measure E4) := by
    rw [hf, map_affine_volume _ _ ht]
  have he := congrArg (fun ν : Measure E4 => ν (f '' Q)) hmap
  change Measure.map f volume (f '' Q) = _ at he
  rw [hEmb.map_apply, Set.preimage_image_eq Q hEmb.injective, Measure.smul_apply, smul_eq_mul] at he
  change (volume : Measure E4) (f '' Q) = ENNReal.ofReal (t ^ 4) * volume Q
  rw [he, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (pow_pos ht 4).ne', ENNReal.ofReal_one, one_mul]

private theorem shell_covered_by_scaled_patches {R s : ℝ} (hR : 0 < R) (hs : 0 < s)
    {centers : Finset E4}
    (hBand : {x : E4 | (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 1} ⊆
      ⋃ c ∈ centers, Metric.ball c (s / 8)) (n : ℕ) :
    shell R n ⊆ ⋃ c ∈ centers,
      (fun x : E4 => dyadicRadius R n • (c + s • x)) '' Metric.ball 0 (1 / 8) := by
  intro x hx
  let r := dyadicRadius R n
  let z : E4 := r⁻¹ • x
  have hr : 0 < r := radius_pos hR n
  have hzNorm : ‖z‖ = ‖x‖ / r := by
    rw [show z = r⁻¹ • x from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      div_eq_mul_inv, mul_comm]
  have hzb : (1 / 2 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 1 := by
    have hx' : r / 2 ≤ ‖x‖ ∧ ‖x‖ < r := hx
    rw [hzNorm, le_div_iff₀ hr, div_le_iff₀ hr, one_mul]
    exact ⟨by linarith only [hx'.1], hx'.2.le⟩
  obtain ⟨c, hc⟩ := Set.mem_iUnion.mp (hBand hzb)
  obtain ⟨hcMem, hz⟩ := Set.mem_iUnion.mp hc
  let y : E4 := s⁻¹ • (z - c)
  have hy : y ∈ Metric.ball 0 (1 / 8) := by
    rw [Metric.mem_ball, dist_zero_right]
    change ‖s⁻¹ • (z - c)‖ < (1 / 8 : ℝ)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), ← div_eq_inv_mul,
      div_lt_iff₀ hs]
    have hdist : ‖z - c‖ < s / 8 := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
    linarith
  apply Set.mem_iUnion.mpr
  refine ⟨c, Set.mem_iUnion.mpr ⟨hcMem, y, hy, ?_⟩⟩
  change r • (c + s • s⁻¹ • (z - c)) = x
  rw [cancellation_dilation hs.ne']
  have hcz : c + (z - c) = z := by abel
  rw [hcz]
  exact cancellation_dilation hr.ne' x

theorem the_actual_infinity_connection_has_one_dyadic_family_of_its_same_coulomb_patches :
    ExpectedActualType10 := by
  obtain ⟨X, tr, δg, ε, C, hGraph, hClosed, hComplete, hδg, hε, hC, hParent⟩ :=
    the_actual_small_infinity_annuli_supply_their_same_patch_coulomb_gauges
  refine ⟨X, tr, δg, ε, C, hGraph, hClosed, hComplete, hδg, hε, hC, ?_⟩
  intro ρ Av Fv a a' b' b ext band outer A F B Gv Br Gr g d hρ hAv hFv hEnergy
  obtain ⟨s, δ, centers, hs, hs₁, hδ, hδρ, hCenters, hBand, hOuter, hPatch⟩ :=
    hParent ρ (1 / 4) (1 / 2) 1 2 Av Fv hρ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hAv hFv hEnergy
  let R := δ / 2
  have hR : 0 < R := half_pos hδ
  have hRδ : R < δ := by change δ / 2 < δ; linarith
  refine ⟨s, δ, centers, hs, hs₁, hδ, hδρ, hCenters, hBand, hOuter,
    R, hR, hRδ, shell_union hR, shell_covered_by_scaled_patches hR hs hBand, ?_⟩
  intro n r c hc
  exact hPatch r (radius_pos hR n) ((radius_le hR n).trans_lt hRδ) c hc

end KnotHolonomy.ProofExecution20261113.OriginalInfinityAnnuliHaveTheirActualDyadicCoulombPatches

