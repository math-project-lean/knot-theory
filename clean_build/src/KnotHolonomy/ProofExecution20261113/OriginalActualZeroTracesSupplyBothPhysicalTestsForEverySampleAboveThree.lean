import KnotHolonomy.ProofExecution20261113.OriginalTheActualUnperturbedSolutionIsAntiSelfDualOnBothUncutTails
import KnotHolonomy.ProofExecution20261113.OriginalArbitraryPhysicalSamplesKeepTheSameTargetRowsAtOneCenter

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ σ MetricField)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open Set Filter Function MeasureTheory Manifold Bundle
open Module hiding Flat
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy hiding V
open B2853PhysicalInteriorBudget
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open scoped Matrix Matrix.Norms.Elementwise MatrixOrder
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint (SameFullPhysicalInput)
open OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection (atCover)
open scoped Classical BoundedContinuousFunction
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (C)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets Flat)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (Slots)
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates (FullRead Colors)
set_option maxHeartbeats 1510000000
set_option linter.style.haveILetI false
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet weakJet)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (nativePairRead)
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts (StrongReadAt)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open OriginalASDSelectedSourceUsesItsActualFrames (ActualSourceFrameReads)
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

open OriginalArbitraryPhysicalSamplesKeepTheSameTargetRowsAtOneCenter
open OriginalZeroFixedEndsKillTheActualWeakProjectionAboveThree
open private region_active from
  KnotHolonomy.ProofExecution20261113.OriginalTheActualUnperturbedSolutionIsAntiSelfDualOnBothUncutTails

namespace KnotHolonomy.ProofExecution20261113.OriginalActualZeroTracesSupplyBothPhysicalTestsForEverySampleAboveThree

universe u

private theorem energy_on_every_set {Y : Type u} [MeasurableSpace Y] {μ₁ : Measure Y}
    {H : Type 0} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : Lp H 2 μ₁) {ν : ℕ} (hν : 0 < ν) {E₀ : ℝ}
    (bound : (ν : ℝ) * (‖f‖ ^ 2 / 2) ≤ E₀) (Q : Set Y) :
    (∫ y in Q, ‖f y‖ ^ 2 / 2 ∂μ₁) ≤ E₀ ∧
    (ν : ℝ) * (∫ y in Q, ‖f y‖ ^ 2 / 2 ∂μ₁) ≤ E₀ := by
  have hi : Integrable (fun y => ‖f y‖ ^ 2 / 2) μ₁ :=
    ((Lp.memLp f).integrable_norm_pow (p := 2) (by decide)).div_const 2
  have hfull : (∫ y, ‖f y‖ ^ 2 ∂μ₁) = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq f, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun y => (real_inner_self_eq_norm_sq (f y)).symm)
  have hpart : (∫ y in Q, ‖f y‖ ^ 2 / 2 ∂μ₁) ≤ ‖f‖ ^ 2 / 2 := by
    calc
      _ ≤ ∫ y, ‖f y‖ ^ 2 / 2 ∂μ₁ :=
        setIntegral_le_integral hi (Eventually.of_forall fun y => div_nonneg (sq_nonneg _) (by norm_num))
      _ = _ := by rw [integral_div, hfull]
  have hone : (1 : ℝ) ≤ ν := by exact_mod_cast (show 1 ≤ ν from hν)
  have hraw : ‖f‖ ^ 2 / 2 ≤ (ν : ℝ) * (‖f‖ ^ 2 / 2) :=
    le_mul_of_one_le_left (by positivity) hone
  exact ⟨hpart.trans (hraw.trans bound),
    (mul_le_mul_of_nonneg_left hpart (by positivity)).trans bound⟩

/-- The supplied zero trace already controls the very same physical
curvature on each subset of a fixed end above height three. -/
private theorem actual_fixed_window_zero
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ (X : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S X value further D Ω →
      ∀ (P : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P.family e)),
        P.CutoffConditions → (∀ e, P.fixed e = 0) →
        ∀ (γ : ℝ) (ε C M L B : Bool → ℝ) (b : Coefficients)
          (x : S.Configuration) (a : ℕ → ActualCore S)
          (y : ℕ → EquationSpace S) (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
          let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
          let plus := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
          actualFullZeroTrace S P.family V path γ ε C M L B Ω b x a y F W →
          ∀ H, sameNativeWeakCurvature S x H →
            ∀ (e : Bool) (O : Set (NativeP S)), O ⊆ nativeEndRegion S.completion e →
              (∀ q ∈ O, 3 ≤ actualCompletedHeight disk q.val) →
              ∀ᵐ q ∂S.measure, q ∈ O → readOriginalFullCurvature S (plus H) q = 0 := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro hν hG hNormal hFlat hFrames X value further D Ω htable
    P V hcut hf γ ε C M L B b x a y F W path plus htrace H hH e O hO hheight
  obtain ⟨_, hweak⟩ := zero_fixed_ends_kill_the_actual_weak_projection_above_three
    S hν hG hNormal hFlat hFrames X value further D Ω htable P V hcut hf
    γ ε C M L B b x a y F W htrace
  filter_upwards [hweak H hH] with q hq
  intro h
  exact hq (region_active S e q (hO h)) (hheight q h)

theorem actual_zero_traces_supply_both_physical_tests_for_every_sample_above_three :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let V := ASDAdjoint.AdjointModel
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    let P := ASDGeometry.Complement G
    let μ₀ := S.measure
    ∀ (hG : S.GeometryConditions), S.BoundaryIsFlat → 1 < ν →
    ∀ Ω : Set (Completion.Ambient disk), IsOpen Ω →
      let Ω₀ := {q : P | q.val ∈ Ω}
      (∀ q ∈ Ω₀, ∃ (side : Bool) (p : UnitS3 × Completion.PositiveTime),
        1 < p.2.val ∧ ASDGeometry.openEndMap (d := disk) side p = q.val) →
      ∀ (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm E)
        (f : ℕ → Lp ActualReadVector 2 μ₀) (E₀ : ℝ),
        0 ≤ E₀ → E₀ < 4 * Real.pi^2 →
        (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
        (∀ n, (fun q => f n q) =ᵐ[μ₀] readOriginalFullCurvature S (F n)) →
        (∀ n, (ν : ℝ) * (‖f n‖ ^ 2 / 2) ≤ E₀) →
        (∀ q ∈ Ω₀, 3 ≤ actualCompletedHeight disk q.val) →
        ActualFlatNormalConvention S → ActualSourceFrameReads S →
      let TF := ASDClosedGraph.TwoForm E
      ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
        (BN : ℕ → ℝ≥0) (body : ActualCore S → Coefficients → PhysicalBodyRead S),
        sharpBodyTable S Z value further BN body →
      ∀ (P₁ : CobordismPerturbations.Data Knot) (Vout : ∀ e, SmoothGradientOutput ν (P₁.family e)),
        P₁.CutoffConditions → (∀ e, P₁.fixed e = 0) →
      ∀ (γ : ℝ) (ε₁ C₁ M₁ L₁ B₁ : Bool → ℝ) (b₁ : Coefficients),
        let path := fun e t => P₁.cutoff e t • P₁.fixed e + P₁.bump e t • P₁.transition e
        let Zero := fun x : S.Configuration =>
          ∃ (a : ℕ → ActualCore S) (r : ℕ → EquationSpace S) (F W : ℕ → TF),
            actualFullZeroTrace S P₁.family Vout path γ ε₁ C₁ M₁ L₁ B₁ body b₁ x a r F W
      (∀ i, Zero (x i)) →
      ∀ m : ℕ → ℕ,
      let b₀ := stdOrthonormalBasis ℝ V
      let hdim : Module.finrank ℝ V = 3 := by
        change Module.finrank ℝ ASDAdjoint.AdjointModel = 3
        rw [AdjointModelIdentification.modelIdentification.val.toLinearEquiv.finrank_eq]
        rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℂ)).finrank_eq]
        simp [Module.finrank_prod, Complex.finrank_real_complex]
      let b := b₀.reindex (finCongr hdim)
      let I₀ := P ⊕ Completion.Surface disk
      let charts := fun s => S.atlas.charts s
      let χ := fun a : P => extChartAt (𝓡 4) a
      let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
      let ctr := fun i : I₀ => Sum.elim (fun a : P => χ a a)
        (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) i
      let valid := fun i : I₀ => Sum.elim
        (fun a : P => (χ a).target ∩ ((χ a).symm ⁻¹' (T a).baseSet))
        (fun s => ASDGeometry.uniformizingSource G ν (charts s).chart) i
      let ord := fun i : I₀ => Sum.elim (fun _ => 1) (fun _ => ν) i
      let ell := fun i : I₀ => Sum.elim (fun _ => 0) (fun s => (charts s).ell) i
      let base := fun i : I₀ => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
      let inside := fun (i : I₀) (r : ℝ) => Sum.elim
        (fun a : P => MapsTo (χ a).symm (Metric.closedBall (χ a a) r) Ω₀)
        (fun s : Completion.Surface disk =>
          let ψ := (charts s).chart.chart
          let c := ψ.symm (Completion.surfaceMap disk s)
          ∃ ρ : ℝ, 0 < ρ ∧ ρ < Real.pi ∧ r = ρ / 2 ∧
            Metric.closedBall c ρ ⊆ ASDGeometry.uniformizingSource G ν (charts s).chart ∧
            {p : P | p.val ∈ ψ.target ∧ dist (ψ.symm p.val) c < ρ} ⊆ Ω₀) i
      let above := fun (i : I₀) (z : Model 4) (q : P) =>
        Sum.elim (fun a : P => (χ a).symm z = q)
          (fun s => ∃ hz : z ∈ atCover S s,
            ASDAdjoint.coverPoint ν (charts s).chart ⟨z,hz⟩ = q) i
      let e₄ := S4StereographicMetric.basis
      let K₀ := Metric.closedBall (0 : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1 / 8 : ℝ)
      let O := Metric.ball (0 : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1 / 8 : ℝ)
      let Q₀ := Metric.closedBall (0 : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1 / 4 : ℝ)
      let _U₀ := Metric.ball (0 : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1 / 2 : ℝ)
      let _encode := fun Y : Fin 4 → V => (WithLp.toLp 2
        (fun p : Fin 3 × Fin 4 => colorRead b p.1 (Y p.2)) : C)
      ∀ p : Completion.Ambient disk, p ∈ Ω →
      ∀ s : ℕ → ℕ, StrictMono s →
      ∃ i : I₀, base i = p ∧
        (∀ a, i = .inr a → ASDGeometry.normalProjection (ctr i) = 0) ∧
        ∃ (R sgn : ℝ) (g : MetricField) (A : ℕ → Fin 4 → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → V)
          (D₀ : ℕ → Fin 4 → Fin 4 → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → V) (L : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 ≃L[ℝ] OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (t : ℝ)
          (α : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 ≃ₜ OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (ρ : ℝ) (vs : ℕ → GaugeSecondJet) (Us : ℕ → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → SU2)
          (r : ℝ) (σ : ℕ → ℕ) (W : ℕ → Fin 4 → (↥K₀ →ᵇ V)) (w : Fin 4 → (↥K₀ →ᵇ V)),
          let K := Metric.closedBall (ctr i) R
          let U := Metric.ball (ctr i) R
          let P₄ : Matrix (Fin 4) (Fin 4) ℝ := fun a j => (L (e₄ j)).ofLp a
          let H := fun z => P₄ᵀ * (g (α z) * P₄)
          let ψ := s ∘ σ
          let T := Metric.ball (0 : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (r / 4)
          let A₀ := fun (n : ℕ) (j : Fin 4) (z : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) =>
            t • ∑ k : Fin 4, (L (e₄ j)).ofLp k • A n k (α z)
          (∀ (i₀ : I₀) (R₀ : ℝ) (Aloc : ℕ → Fin 4 → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → V),
            SameOriginalChartRows S x i₀ R₀ Aloc →
            SameOriginalChartRows S (x ∘ m) i₀ R₀ (Aloc ∘ m) ∧
            SameOriginalChartRows S ((x ∘ m) ∘ ψ) i₀ R₀ ((Aloc ∘ m) ∘ ψ) ∧
            (∀ n, ((Aloc ∘ m) ∘ ψ) n = Aloc (m (s (σ n)))) ∧
            ∀ (L₀ : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 ≃L[ℝ] OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (t₀ : ℝ) (β : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 ≃ₜ OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
              (B₀ : ℕ → Fin 4 → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → V),
              (∀ q, ∀ᵐ z ∂(Flat Q₀), ∀ j,
                B₀ q j z = t₀ • ∑ k : Fin 4, (L₀ (e₄ j)).ofLp k • Aloc q k (β z)) →
              ∀ n, ∀ᵐ z ∂(Flat Q₀), ∀ j,
                B₀ (m (s (σ n))) j z =
                  t₀ • ∑ k : Fin 4, (L₀ (e₄ j)).ofLp k • ((Aloc ∘ m) ∘ ψ) n k (β z)) ∧
          SameFullPhysicalInput S (x ∘ m) (F ∘ m) hG i R sgn g A D₀ ∧
          SameOriginalChartRows S (x ∘ m) i R A ∧
          0 < R ∧ K ⊆ valid i ∧ inside i R ∧
          0 < t ∧ t < 1 ∧ α 0 = ctr i ∧
          (∀ z, α z = L (L.symm (ctr i) + t • z)) ∧
          α '' ClosedBall ⊆ valid i ∧ α '' ClosedBall ⊆ U ∧
          (∀ z ∈ ClosedBall, ∀ q, above i (α z) q → q ∈ Ω₀) ∧
          0 < ρ ∧ Metric.closedBall (ctr i) ρ ⊆ α '' O ∧
          (∀ k z, α (integerDeck (ord i) k z) = ctr i + integerDeck (ord i) k (α z - ctr i)) ∧
          (∀ n, weakMatrixSecond (vs n) ∧ Measurable (Us n) ∧
            ((fun z => (vs n).1 z) =ᵐ[μ] fun z => (Us n z : Matrix2)) ∧
            ∀ k : ℤ, (fun z => Us n (integerDeck (ord i) k z)) =ᵐ[μ]
              fun z => integerLift (ord i) (ell i) k * Us n z * (integerLift (ord i) (ell i) k)⁻¹) ∧
          H 0 = 1 ∧ 0 < r ∧ r < 1 / 8 ∧
          Metric.closedBall (0 : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) r ⊆ {z : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} ∧
          ContDiffOn ℝ ∞ H (Metric.ball 0 r) ∧
          (∀ z ∈ Metric.closedBall (0 : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) r, (H z).PosDef) ∧
          StrictMono σ ∧ StrictMono ψ ∧
          (∀ j, Tendsto (fun n => W n j) atTop (𝓝 (w j))) ∧
          ∃ (F₀ : ℕ → Fin 4 → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → V) (u₀ : ℕ → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → SU2),
            (∀ n, (∀ j, ContinuousOn (F₀ n j) Q₀) ∧
              (∀ᵐ z ∂(Flat Q₀), ∀ j, F₀ n j z = A₀ n j z)) ∧
            (∀ n,
              (u₀ n =ᵐ[Flat O] Us (ψ n)) ∧
              ContDiffOn ℝ 1 (fun z => (u₀ n z : Matrix2)) O ∧
              (∀ z, ∀ hz : z ∈ O, ∀ j,
                fderiv ℝ (fun y => (u₀ n y : Matrix2)) z (e₄ j) =
                  (u₀ n z : Matrix2) * matrixRead (F₀ (ψ n) j z) -
                    matrixRead (W n j ⟨z,Metric.ball_subset_closedBall hz⟩) *
                      (u₀ n z : Matrix2)) ∧
              ∀ᵐ z ∂(Flat O), ∀ j, fderiv ℝ (fun y => (u₀ n y : Matrix2)) z (e₄ j) =
                (vs (ψ n)).2.1 j z) ∧
            ∃ ε : ℝ, |ε| = 1 ∧
              let vol := fun z => Real.sqrt (H z).det
              let Z := fun j n (z : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => if hz : z ∈ K₀ then W n j ⟨z,hz⟩ else 0
              T ⊆ Ball ∧
              Metric.closedBall (0 : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (r / 4) ⊆ {z : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} ∧
              H 0 = 1 ∧ vol 0 = 1 ∧ ContDiffOn ℝ ∞ H T ∧ ContDiffOn ℝ ∞ vol T ∧
              (∀ z ∈ T, (H z).PosDef ∧ 0 < vol z) ∧
              ∃ (ρ₄ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
                (∀ q : Quaternion ℝ,
                  ρ₄ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
                  ρ₄ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
                  ρ₄ q 1 0 = -star (ρ₄ q 0 1) ∧ ρ₄ q 1 1 = star (ρ₄ q 0 0)) ∧
                (∀ A : Matrix2, φ A =
                  (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) ∧
                (∀ q, φ (ρ₄ q) = q) ∧
                (∀ q r, ρ₄ (q * r) = ρ₄ q * ρ₄ r) ∧
                (∀ q, ρ₄ (star q) = star (ρ₄ q)) ∧
                (∀ q r, (Matrix.trace (star (ρ₄ q) * ρ₄ r)).re = 2 * ⟪q, r⟫_ℝ) ∧
                let Y := fun n z => φ (u₀ n z : Matrix2)
                let Aq := fun n j z => φ (matrixRead (F₀ (ψ n) j z))
                let C := fun j n z => φ (matrixRead (Z j n z))
                (∀ j, StrongReadAt 3 0 (C j)) ∧
                (∀ x ∈ T, ∀ j, StrongReadAt 3 x (C j)) ∧
                (∀ n j, ContinuousOn (Aq n j) T ∧ ContinuousOn (C j n) T ∧
                  ∀ z ∈ T, (Aq n j z).re = 0 ∧ (C j n z).re = 0) ∧
                (∀ n, ContDiffOn ℝ 1 (Y n) T ∧ ∀ z ∈ T,
                  ‖Y n z‖ = 1 ∧ ρ₄ (Y n z) = (u₀ n z : Matrix2) ∧
                  ∀ j, fderiv ℝ (Y n) z (EuclideanSpace.single j (1 : ℝ)) +
                    C j n z * Y n z = Y n z * Aq n j z ∧
                    ρ₄ (C j n z) = matrixRead (Z j n z)) ∧
                (∀ n, ∃ a : Fin 4 → Fin 4 → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → Quaternion ℝ,
                  let R := fun z i j => a i j z - a j i z + Aq n i z * Aq n j z - Aq n j z * Aq n i z
                  (∀ O : Set OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, IsOpen O → O ⊆ T →
                    ∀ i j, MemLp (a i j) 2 (volume.restrict O) ∧
                      weakSixLocalDirection O (Aq n j) (a i j) i) ∧
                  (∀ᵐ z ∂(volume.restrict T), ∀ p : Fin 6,
                    R z (pairFirst p) (pairSecond p) +
                      ε • (∑ q : Fin 6, physicalHodgeCoefficient (H z) p q •
                        R z (pairFirst q) (pairSecond q)) = 0)) ∧
                let c := ctr i
                let Wbase : Set P := Sum.elim
                  (fun a : P => (χ a).source ∩ ((χ a) ⁻¹' U))
                  (fun s => {p : P | p.val ∈ (charts s).chart.chart.target ∧
                    dist ((charts s).chart.chart.symm p.val) c < R}) i
                let D := Sum.elim (fun a : P => (χ a).target)
                  (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) i
                let d := Sum.elim (fun a : P => AdjointCoordinateDensity.density G S.metricData.metric a)
                  (fun s => actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
                    (S.metricData.normalConnections s)) i

                let Zaxis := {z : Model 4 | ASDGeometry.normalProjection z = 0}
                let H₁ := ASDAdjoint.CovariantTensor S.bundle 1
                let Phys := fun (x : S.Configuration) (h : H₁) =>
                  ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
                    S.measure S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x h
                let read := fun (j : P ⊕ Completion.Surface disk) (h : H₁) (z : Model 4) =>
                  Sum.elim (fun a : P =>
                    (continuousMultilinearCurryFin1 ℝ (Model 4) V).symm (anchoredHomRead V a h z))
                    (fun s => originalActualOffAxisCoverTensor S.bundle S.adjoint (charts s) 1 h z) j
                ∃ Pscale : Model 4 ≃L[ℝ] Model 4,
                  (∀ z, Pscale z = t • L z) ∧
                  α = actualAffineCoordinateEquiv c Pscale ∧
                  (∀ z, HasFDerivAt α Pscale.toContinuousLinearMap z) ∧
                  (∀ a j : Fin 4, (Pscale (e₄ j)).ofLp a = t * (L (e₄ j)).ofLp a) ∧
                  (∀ k z, Pscale (integerDeck (ord i) k z) = integerDeck (ord i) k (Pscale z)) ∧
                  (∀ z ∈ T, α z ∈ valid i) ∧
                  (∀ s, i = .inr s → ∀ z, α z ∈ Zaxis ↔ z ∈ Zaxis) ∧
                  (∀ z ∈ T, α z ∈ D ↔ ((∃ a, i = .inl a) ∨ z ∉ Zaxis)) ∧
                  α '' (T \ Zaxis) ⊆ D ∧
                  (∀ z ∈ T \ Zaxis, ∃ q : P, above i (α z) q) ∧
                  ∃ refRows : Fin 4 → Model 4 → V, (∀ j, ContDiffOn ℝ ∞ (refRows j) U) ∧
                  let Q := fun k j => (Pscale (e₄ j)).ofLp k
                  let Rc := fun j z => ∑ k : Fin 4, Q k j • refRows k (α z)
                  let B := fun j z => φ (matrixRead (Rc j z))
                  let der₄ := fun (j : Fin 4) (f : Model 4 → Quaternion ℝ) z => fderiv ℝ f z (e₄ j)
                  (∀ j, ContDiffOn ℝ ∞ (Rc j) T ∧ ContDiffOn ℝ ∞ (B j) T ∧
                    ∀ z, (B j z).re = 0 ∧ ρ₄ (B j z) = matrixRead (Rc j z)) ∧
                  (∀ z ∈ T, ∀ j k,
                    der₄ j (B k) z - der₄ k (B j) z + B j z * B k z - B k z * B j z = 0) ∧
                  (∀ n, ∃ h : H₁, Phys (x (m n)) h ∧
                    (∀ y ∈ U, ∀ j, A n j y = refRows j y + read i h y (fun _ => e₄ j)) ∧
                    ∀ᵐ z ∂(volume.restrict T), ∀ j,
                      F₀ n j z = Rc j z + read i h (α z) (fun _ => Pscale (e₄ j))) ∧
                AEMeasurable d (volume.restrict U) ∧
                (∀ᵐ y ∂(volume : Measure (Model 4)).restrict U, 0 ≤ d y) ∧
                ContinuousOn d (Metric.closedBall c (R / 2)) ∧
                (∀ y ∈ Metric.closedBall c (R / 2), 0 < d y) ∧
                MeasurableSet Wbase ∧ (∀ᵐ y ∂(volume : Measure (Model 4)).restrict U, y ∈ D) ∧
                ∃ q₀ q : Model 4 → P,
                  (Sum.elim (fun a : P => q₀ = (χ a).symm)
                    (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
                      q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z) i) ∧
                  Set.EqOn q q₀ D ∧ Measurable q ∧
                  Measure.map q ((volume.restrict U).withDensity (fun z => ENNReal.ofReal (d z))) =
                    S.measure.restrict Wbase ∧
                  (∀ z ∈ T \ Zaxis, above i (α z) (q (α z)) ∧
                    ∀ q', above i (α z) q' → q (α z) = q') ∧
                  ∃ (Γ : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
                      (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (hfin : Fintype Γ),
                    letI : Fintype Γ := hfin
                    let O := fun γ : Γ => γ.val.1.toHomeomorph
                    (∀ δ γ : Γ, ∀ y : Model 4, O δ (O γ y) = O (δ * γ) y) ∧
                    (∀ δ, MeasurePreserving (O δ) volume volume) ∧
                    (∀ δ, O δ '' U = U) ∧
                    (∀ δ, MapsTo (O δ) D D) ∧
                    (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z) ∧
                    let D₁ := fun z : Model 4 => ∑ δ : Γ, d ((O δ).symm (α z))
                    let ρ := fun z => D₁ z / D₁ 0
                    (∀ δ, ContDiffOn ℝ ∞ (fun z => d ((O δ).symm (α z))) T) ∧
                    0 < D₁ 0 ∧ ρ 0 = 1 ∧ ContDiffOn ℝ ∞ ρ T ∧ (∀ z ∈ T, 0 < ρ z) ∧
                    ∀ V ⊆ T \ Zaxis, ∀ χ : Model 4 → ℝ × Model 3,
                    let κ := fun (δ : Γ) (z : Model 4) => α.symm (O δ (α z))
                    (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ q (α x) = q (α y)) →
                    (∀ δ, ContDiff ℝ 1 (κ δ)) ∧
                    (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) ∧
                    (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro P μ₀ hG hFlat hν Ω hΩ Ω₀ hend x F f E₀ hE hsmall hx hf hbound hheight hNormal hFrames
    TF Z value further BN body htable P₁ Vout hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ path Zero hzero m
  have hpos : 0 < ν := lt_trans Nat.zero_lt_one hν
  have hmass := fun n (Q : Set P) => energy_on_every_set (f n) hpos (hbound n) Q
  let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
  have hself : ∀ n, ∀ᵐ q ∂μ₀, q ∈ Ω₀ → readOriginalFullCurvature S (plus (F n)) q = 0 := by
    intro n
    obtain ⟨a, y, A, W, htrace⟩ := hzero n
    have hside (e : Bool) : ∀ᵐ q ∂μ₀, q ∈ Ω₀ ∩ nativeEndRegion G e →
        readOriginalFullCurvature S (plus (F n)) q = 0 :=
      actual_fixed_window_zero S hpos hG hNormal hFlat hFrames Z value further BN body htable
        P₁ Vout hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ (x n) a y A W htrace (F n) (hx n)
        e (Ω₀ ∩ nativeEndRegion G e) inter_subset_right (fun q h => hheight q h.1)
    filter_upwards [hside false, hside true] with q hfalse htrue
    intro hq
    obtain ⟨e, p, ht, hp⟩ := hend q hq
    cases e
    · exact hfalse ⟨hq, p, ht, hp⟩
    · exact htrue ⟨hq, p, ht, hp⟩
  exact arbitrary_physical_samples_keep_the_same_target_rows_at_one_center
    S hG hFlat hν Ω hΩ hend x F f E₀ hE hsmall hx hf
    (fun n Q _ => (hmass n Q).1) hself (fun n Q _ => (hmass n Q).2) m

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let V := ASDAdjoint.AdjointModel
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    let P := ASDGeometry.Complement G
    let μ₀ := S.measure
    ∀ (hG : S.GeometryConditions), S.BoundaryIsFlat → 1 < ν →
    ∀ Ω : Set (Completion.Ambient disk), IsOpen Ω →
      let Ω₀ := {q : P | q.val ∈ Ω}
      (∀ q ∈ Ω₀, ∃ (side : Bool) (p : UnitS3 × Completion.PositiveTime),
        1 < p.2.val ∧ ASDGeometry.openEndMap (d := disk) side p = q.val) →
      ∀ (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm E)
        (f : ℕ → Lp ActualReadVector 2 μ₀) (E₀ : ℝ),
        0 ≤ E₀ → E₀ < 4 * Real.pi^2 →
        (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
        (∀ n, (fun q => f n q) =ᵐ[μ₀] readOriginalFullCurvature S (F n)) →
        (∀ n, (ν : ℝ) * (‖f n‖ ^ 2 / 2) ≤ E₀) →
        (∀ q ∈ Ω₀, 3 ≤ actualCompletedHeight disk q.val) →
        ActualFlatNormalConvention S → ActualSourceFrameReads S →
      let TF := ASDClosedGraph.TwoForm E
      ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
        (BN : ℕ → ℝ≥0) (body : ActualCore S → Coefficients → PhysicalBodyRead S),
        sharpBodyTable S Z value further BN body →
      ∀ (P₁ : CobordismPerturbations.Data Knot) (Vout : ∀ e, SmoothGradientOutput ν (P₁.family e)),
        P₁.CutoffConditions → (∀ e, P₁.fixed e = 0) →
      ∀ (γ : ℝ) (ε₁ C₁ M₁ L₁ B₁ : Bool → ℝ) (b₁ : Coefficients),
        let path := fun e t => P₁.cutoff e t • P₁.fixed e + P₁.bump e t • P₁.transition e
        let Zero := fun x : S.Configuration =>
          ∃ (a : ℕ → ActualCore S) (r : ℕ → EquationSpace S) (F W : ℕ → TF),
            actualFullZeroTrace S P₁.family Vout path γ ε₁ C₁ M₁ L₁ B₁ body b₁ x a r F W
      (∀ i, Zero (x i)) →
      ∀ m : ℕ → ℕ,
      let b₀ := stdOrthonormalBasis ℝ V
      let hdim : Module.finrank ℝ V = 3 := by
        change Module.finrank ℝ ASDAdjoint.AdjointModel = 3
        rw [AdjointModelIdentification.modelIdentification.val.toLinearEquiv.finrank_eq]
        rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℂ)).finrank_eq]
        simp [Module.finrank_prod, Complex.finrank_real_complex]
      let b := b₀.reindex (finCongr hdim)
      let I₀ := P ⊕ Completion.Surface disk
      let charts := fun s => S.atlas.charts s
      let χ := fun a : P => extChartAt (𝓡 4) a
      let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
      let ctr := fun i : I₀ => Sum.elim (fun a : P => χ a a)
        (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) i
      let valid := fun i : I₀ => Sum.elim
        (fun a : P => (χ a).target ∩ ((χ a).symm ⁻¹' (T a).baseSet))
        (fun s => ASDGeometry.uniformizingSource G ν (charts s).chart) i
      let ord := fun i : I₀ => Sum.elim (fun _ => 1) (fun _ => ν) i
      let ell := fun i : I₀ => Sum.elim (fun _ => 0) (fun s => (charts s).ell) i
      let base := fun i : I₀ => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
      let inside := fun (i : I₀) (r : ℝ) => Sum.elim
        (fun a : P => MapsTo (χ a).symm (Metric.closedBall (χ a a) r) Ω₀)
        (fun s : Completion.Surface disk =>
          let ψ := (charts s).chart.chart
          let c := ψ.symm (Completion.surfaceMap disk s)
          ∃ ρ : ℝ, 0 < ρ ∧ ρ < Real.pi ∧ r = ρ / 2 ∧
            Metric.closedBall c ρ ⊆ ASDGeometry.uniformizingSource G ν (charts s).chart ∧
            {p : P | p.val ∈ ψ.target ∧ dist (ψ.symm p.val) c < ρ} ⊆ Ω₀) i
      let above := fun (i : I₀) (z : Model 4) (q : P) =>
        Sum.elim (fun a : P => (χ a).symm z = q)
          (fun s => ∃ hz : z ∈ atCover S s,
            ASDAdjoint.coverPoint ν (charts s).chart ⟨z,hz⟩ = q) i
      let e₄ := S4StereographicMetric.basis
      let K₀ := Metric.closedBall (0 : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1 / 8 : ℝ)
      let O := Metric.ball (0 : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1 / 8 : ℝ)
      let Q₀ := Metric.closedBall (0 : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1 / 4 : ℝ)
      let _U₀ := Metric.ball (0 : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1 / 2 : ℝ)
      let _encode := fun Y : Fin 4 → V => (WithLp.toLp 2
        (fun p : Fin 3 × Fin 4 => colorRead b p.1 (Y p.2)) : C)
      ∀ p : Completion.Ambient disk, p ∈ Ω →
      ∀ s : ℕ → ℕ, StrictMono s →
      ∃ i : I₀, base i = p ∧
        (∀ a, i = .inr a → ASDGeometry.normalProjection (ctr i) = 0) ∧
        ∃ (R sgn : ℝ) (g : MetricField) (A : ℕ → Fin 4 → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → V)
          (D₀ : ℕ → Fin 4 → Fin 4 → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → V) (L : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 ≃L[ℝ] OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (t : ℝ)
          (α : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 ≃ₜ OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (ρ : ℝ) (vs : ℕ → GaugeSecondJet) (Us : ℕ → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → SU2)
          (r : ℝ) (σ : ℕ → ℕ) (W : ℕ → Fin 4 → (↥K₀ →ᵇ V)) (w : Fin 4 → (↥K₀ →ᵇ V)),
          let K := Metric.closedBall (ctr i) R
          let U := Metric.ball (ctr i) R
          let P₄ : Matrix (Fin 4) (Fin 4) ℝ := fun a j => (L (e₄ j)).ofLp a
          let H := fun z => P₄ᵀ * (g (α z) * P₄)
          let ψ := s ∘ σ
          let T := Metric.ball (0 : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (r / 4)
          let A₀ := fun (n : ℕ) (j : Fin 4) (z : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) =>
            t • ∑ k : Fin 4, (L (e₄ j)).ofLp k • A n k (α z)
          (∀ (i₀ : I₀) (R₀ : ℝ) (Aloc : ℕ → Fin 4 → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → V),
            SameOriginalChartRows S x i₀ R₀ Aloc →
            SameOriginalChartRows S (x ∘ m) i₀ R₀ (Aloc ∘ m) ∧
            SameOriginalChartRows S ((x ∘ m) ∘ ψ) i₀ R₀ ((Aloc ∘ m) ∘ ψ) ∧
            (∀ n, ((Aloc ∘ m) ∘ ψ) n = Aloc (m (s (σ n)))) ∧
            ∀ (L₀ : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 ≃L[ℝ] OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (t₀ : ℝ) (β : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 ≃ₜ OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
              (B₀ : ℕ → Fin 4 → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → V),
              (∀ q, ∀ᵐ z ∂(Flat Q₀), ∀ j,
                B₀ q j z = t₀ • ∑ k : Fin 4, (L₀ (e₄ j)).ofLp k • Aloc q k (β z)) →
              ∀ n, ∀ᵐ z ∂(Flat Q₀), ∀ j,
                B₀ (m (s (σ n))) j z =
                  t₀ • ∑ k : Fin 4, (L₀ (e₄ j)).ofLp k • ((Aloc ∘ m) ∘ ψ) n k (β z)) ∧
          SameFullPhysicalInput S (x ∘ m) (F ∘ m) hG i R sgn g A D₀ ∧
          SameOriginalChartRows S (x ∘ m) i R A ∧
          0 < R ∧ K ⊆ valid i ∧ inside i R ∧
          0 < t ∧ t < 1 ∧ α 0 = ctr i ∧
          (∀ z, α z = L (L.symm (ctr i) + t • z)) ∧
          α '' ClosedBall ⊆ valid i ∧ α '' ClosedBall ⊆ U ∧
          (∀ z ∈ ClosedBall, ∀ q, above i (α z) q → q ∈ Ω₀) ∧
          0 < ρ ∧ Metric.closedBall (ctr i) ρ ⊆ α '' O ∧
          (∀ k z, α (integerDeck (ord i) k z) = ctr i + integerDeck (ord i) k (α z - ctr i)) ∧
          (∀ n, weakMatrixSecond (vs n) ∧ Measurable (Us n) ∧
            ((fun z => (vs n).1 z) =ᵐ[μ] fun z => (Us n z : Matrix2)) ∧
            ∀ k : ℤ, (fun z => Us n (integerDeck (ord i) k z)) =ᵐ[μ]
              fun z => integerLift (ord i) (ell i) k * Us n z * (integerLift (ord i) (ell i) k)⁻¹) ∧
          H 0 = 1 ∧ 0 < r ∧ r < 1 / 8 ∧
          Metric.closedBall (0 : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) r ⊆ {z : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} ∧
          ContDiffOn ℝ ∞ H (Metric.ball 0 r) ∧
          (∀ z ∈ Metric.closedBall (0 : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) r, (H z).PosDef) ∧
          StrictMono σ ∧ StrictMono ψ ∧
          (∀ j, Tendsto (fun n => W n j) atTop (𝓝 (w j))) ∧
          ∃ (F₀ : ℕ → Fin 4 → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → V) (u₀ : ℕ → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → SU2),
            (∀ n, (∀ j, ContinuousOn (F₀ n j) Q₀) ∧
              (∀ᵐ z ∂(Flat Q₀), ∀ j, F₀ n j z = A₀ n j z)) ∧
            (∀ n,
              (u₀ n =ᵐ[Flat O] Us (ψ n)) ∧
              ContDiffOn ℝ 1 (fun z => (u₀ n z : Matrix2)) O ∧
              (∀ z, ∀ hz : z ∈ O, ∀ j,
                fderiv ℝ (fun y => (u₀ n y : Matrix2)) z (e₄ j) =
                  (u₀ n z : Matrix2) * matrixRead (F₀ (ψ n) j z) -
                    matrixRead (W n j ⟨z,Metric.ball_subset_closedBall hz⟩) *
                      (u₀ n z : Matrix2)) ∧
              ∀ᵐ z ∂(Flat O), ∀ j, fderiv ℝ (fun y => (u₀ n y : Matrix2)) z (e₄ j) =
                (vs (ψ n)).2.1 j z) ∧
            ∃ ε : ℝ, |ε| = 1 ∧
              let vol := fun z => Real.sqrt (H z).det
              let Z := fun j n (z : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => if hz : z ∈ K₀ then W n j ⟨z,hz⟩ else 0
              T ⊆ Ball ∧
              Metric.closedBall (0 : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (r / 4) ⊆ {z : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} ∧
              H 0 = 1 ∧ vol 0 = 1 ∧ ContDiffOn ℝ ∞ H T ∧ ContDiffOn ℝ ∞ vol T ∧
              (∀ z ∈ T, (H z).PosDef ∧ 0 < vol z) ∧
              ∃ (ρ₄ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
                (∀ q : Quaternion ℝ,
                  ρ₄ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
                  ρ₄ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
                  ρ₄ q 1 0 = -star (ρ₄ q 0 1) ∧ ρ₄ q 1 1 = star (ρ₄ q 0 0)) ∧
                (∀ A : Matrix2, φ A =
                  (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) ∧
                (∀ q, φ (ρ₄ q) = q) ∧
                (∀ q r, ρ₄ (q * r) = ρ₄ q * ρ₄ r) ∧
                (∀ q, ρ₄ (star q) = star (ρ₄ q)) ∧
                (∀ q r, (Matrix.trace (star (ρ₄ q) * ρ₄ r)).re = 2 * ⟪q, r⟫_ℝ) ∧
                let Y := fun n z => φ (u₀ n z : Matrix2)
                let Aq := fun n j z => φ (matrixRead (F₀ (ψ n) j z))
                let C := fun j n z => φ (matrixRead (Z j n z))
                (∀ j, StrongReadAt 3 0 (C j)) ∧
                (∀ x ∈ T, ∀ j, StrongReadAt 3 x (C j)) ∧
                (∀ n j, ContinuousOn (Aq n j) T ∧ ContinuousOn (C j n) T ∧
                  ∀ z ∈ T, (Aq n j z).re = 0 ∧ (C j n z).re = 0) ∧
                (∀ n, ContDiffOn ℝ 1 (Y n) T ∧ ∀ z ∈ T,
                  ‖Y n z‖ = 1 ∧ ρ₄ (Y n z) = (u₀ n z : Matrix2) ∧
                  ∀ j, fderiv ℝ (Y n) z (EuclideanSpace.single j (1 : ℝ)) +
                    C j n z * Y n z = Y n z * Aq n j z ∧
                    ρ₄ (C j n z) = matrixRead (Z j n z)) ∧
                (∀ n, ∃ a : Fin 4 → Fin 4 → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → Quaternion ℝ,
                  let R := fun z i j => a i j z - a j i z + Aq n i z * Aq n j z - Aq n j z * Aq n i z
                  (∀ O : Set OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, IsOpen O → O ⊆ T →
                    ∀ i j, MemLp (a i j) 2 (volume.restrict O) ∧
                      weakSixLocalDirection O (Aq n j) (a i j) i) ∧
                  (∀ᵐ z ∂(volume.restrict T), ∀ p : Fin 6,
                    R z (pairFirst p) (pairSecond p) +
                      ε • (∑ q : Fin 6, physicalHodgeCoefficient (H z) p q •
                        R z (pairFirst q) (pairSecond q)) = 0)) ∧
                let c := ctr i
                let Wbase : Set P := Sum.elim
                  (fun a : P => (χ a).source ∩ ((χ a) ⁻¹' U))
                  (fun s => {p : P | p.val ∈ (charts s).chart.chart.target ∧
                    dist ((charts s).chart.chart.symm p.val) c < R}) i
                let D := Sum.elim (fun a : P => (χ a).target)
                  (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) i
                let d := Sum.elim (fun a : P => AdjointCoordinateDensity.density G S.metricData.metric a)
                  (fun s => actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
                    (S.metricData.normalConnections s)) i

                let Zaxis := {z : Model 4 | ASDGeometry.normalProjection z = 0}
                let H₁ := ASDAdjoint.CovariantTensor S.bundle 1
                let Phys := fun (x : S.Configuration) (h : H₁) =>
                  ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
                    S.measure S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x h
                let read := fun (j : P ⊕ Completion.Surface disk) (h : H₁) (z : Model 4) =>
                  Sum.elim (fun a : P =>
                    (continuousMultilinearCurryFin1 ℝ (Model 4) V).symm (anchoredHomRead V a h z))
                    (fun s => originalActualOffAxisCoverTensor S.bundle S.adjoint (charts s) 1 h z) j
                ∃ Pscale : Model 4 ≃L[ℝ] Model 4,
                  (∀ z, Pscale z = t • L z) ∧
                  α = actualAffineCoordinateEquiv c Pscale ∧
                  (∀ z, HasFDerivAt α Pscale.toContinuousLinearMap z) ∧
                  (∀ a j : Fin 4, (Pscale (e₄ j)).ofLp a = t * (L (e₄ j)).ofLp a) ∧
                  (∀ k z, Pscale (integerDeck (ord i) k z) = integerDeck (ord i) k (Pscale z)) ∧
                  (∀ z ∈ T, α z ∈ valid i) ∧
                  (∀ s, i = .inr s → ∀ z, α z ∈ Zaxis ↔ z ∈ Zaxis) ∧
                  (∀ z ∈ T, α z ∈ D ↔ ((∃ a, i = .inl a) ∨ z ∉ Zaxis)) ∧
                  α '' (T \ Zaxis) ⊆ D ∧
                  (∀ z ∈ T \ Zaxis, ∃ q : P, above i (α z) q) ∧
                  ∃ refRows : Fin 4 → Model 4 → V, (∀ j, ContDiffOn ℝ ∞ (refRows j) U) ∧
                  let Q := fun k j => (Pscale (e₄ j)).ofLp k
                  let Rc := fun j z => ∑ k : Fin 4, Q k j • refRows k (α z)
                  let B := fun j z => φ (matrixRead (Rc j z))
                  let der₄ := fun (j : Fin 4) (f : Model 4 → Quaternion ℝ) z => fderiv ℝ f z (e₄ j)
                  (∀ j, ContDiffOn ℝ ∞ (Rc j) T ∧ ContDiffOn ℝ ∞ (B j) T ∧
                    ∀ z, (B j z).re = 0 ∧ ρ₄ (B j z) = matrixRead (Rc j z)) ∧
                  (∀ z ∈ T, ∀ j k,
                    der₄ j (B k) z - der₄ k (B j) z + B j z * B k z - B k z * B j z = 0) ∧
                  (∀ n, ∃ h : H₁, Phys (x (m n)) h ∧
                    (∀ y ∈ U, ∀ j, A n j y = refRows j y + read i h y (fun _ => e₄ j)) ∧
                    ∀ᵐ z ∂(volume.restrict T), ∀ j,
                      F₀ n j z = Rc j z + read i h (α z) (fun _ => Pscale (e₄ j))) ∧
                AEMeasurable d (volume.restrict U) ∧
                (∀ᵐ y ∂(volume : Measure (Model 4)).restrict U, 0 ≤ d y) ∧
                ContinuousOn d (Metric.closedBall c (R / 2)) ∧
                (∀ y ∈ Metric.closedBall c (R / 2), 0 < d y) ∧
                MeasurableSet Wbase ∧ (∀ᵐ y ∂(volume : Measure (Model 4)).restrict U, y ∈ D) ∧
                ∃ q₀ q : Model 4 → P,
                  (Sum.elim (fun a : P => q₀ = (χ a).symm)
                    (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
                      q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z) i) ∧
                  Set.EqOn q q₀ D ∧ Measurable q ∧
                  Measure.map q ((volume.restrict U).withDensity (fun z => ENNReal.ofReal (d z))) =
                    S.measure.restrict Wbase ∧
                  (∀ z ∈ T \ Zaxis, above i (α z) (q (α z)) ∧
                    ∀ q', above i (α z) q' → q (α z) = q') ∧
                  ∃ (Γ : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
                      (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (hfin : Fintype Γ),
                    letI : Fintype Γ := hfin
                    let O := fun γ : Γ => γ.val.1.toHomeomorph
                    (∀ δ γ : Γ, ∀ y : Model 4, O δ (O γ y) = O (δ * γ) y) ∧
                    (∀ δ, MeasurePreserving (O δ) volume volume) ∧
                    (∀ δ, O δ '' U = U) ∧
                    (∀ δ, MapsTo (O δ) D D) ∧
                    (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z) ∧
                    let D₁ := fun z : Model 4 => ∑ δ : Γ, d ((O δ).symm (α z))
                    let ρ := fun z => D₁ z / D₁ 0
                    (∀ δ, ContDiffOn ℝ ∞ (fun z => d ((O δ).symm (α z))) T) ∧
                    0 < D₁ 0 ∧ ρ 0 = 1 ∧ ContDiffOn ℝ ∞ ρ T ∧ (∀ z ∈ T, 0 < ρ z) ∧
                    ∀ V ⊆ T \ Zaxis, ∀ χ : Model 4 → ℝ × Model 3,
                    let κ := fun (δ : Γ) (z : Model 4) => α.symm (O δ (α z))
                    (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ q (α x) = q (α y)) →
                    (∀ δ, ContDiff ℝ 1 (κ δ)) ∧
                    (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) ∧
                    (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) := actual_zero_traces_supply_both_physical_tests_for_every_sample_above_three.{u}

end KnotHolonomy.ProofExecution20261113.OriginalActualZeroTracesSupplyBothPhysicalTestsForEverySampleAboveThree
