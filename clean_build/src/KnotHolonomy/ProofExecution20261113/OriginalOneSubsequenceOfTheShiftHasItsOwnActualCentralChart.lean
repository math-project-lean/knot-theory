import KnotHolonomy.ProofExecution20261113.OriginalEveryShiftPastFiveCarriesTheSamePhysicalCurvatureBounds
import KnotHolonomy.ProofExecution20261113.OriginalOneEarlyCenterCarriesTheSignedJetsAndTheAlignedPhysicalGauge

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open Module hiding Flat
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalASDLinearizationToNativeFredholm
  (actualCompletedHeight actualCompletedHeight_continuous actualCompletedHeight_openEnd)

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option synthInstance.maxSize 8100
set_option synthInstance.maxHeartbeats 5000000
set_option linter.style.haveILetI false
open OriginalASDSelectedSourceUsesItsActualFrames (ActualSourceFrameReads)
open OriginalASDActualEndPlateausLocalizeTheNativeConnection
open OriginalASDWeakCurvatureTransformsUnderItsActualGauge
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Family.KnotComplement
open scoped Classical
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)
open OriginalASDLinearizationToNativeFredholm
open OriginalEachFarStripOfTheSameWeakSequenceHasTheActualInteriorCurvature
open OriginalAWholePhysicalConnectionReturnsFromEitherFarEndToOneFixedThickStrip
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 ClosedBall MetricField)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open scoped Matrix Matrix.Norms.Elementwise MatrixOrder
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint (SameFullPhysicalInput)
open OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection (atCover)
open scoped Classical BoundedContinuousFunction
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (C)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets Flat)
set_option maxHeartbeats 1510000000
set_option linter.style.haveILetI false
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet weakJet)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (nativePairRead)
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open OriginalEveryShiftPastFiveCarriesTheSamePhysicalCurvatureBounds
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts (StrongReadAt)
open OriginalOneEarlyCenterCarriesTheSignedJetsAndTheAlignedPhysicalGauge

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSubsequenceOfTheShiftHasItsOwnActualCentralChart

universe u

theorem one_subsequence_of_the_shift_has_its_own_actual_central_chart :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let k := S.order - 1
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (z : S.Configuration) (A : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric μ S.reference.val.val
        S.nativeAdjoint 1 k (fun _ => 1) z A
    let _g := S.metricData.metric
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let _W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let mid := fun e => {p : P | p ∈ U e ∧ 5/2 < h p ∧ h p < 129/32}
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let TF := ASDClosedGraph.TwoForm E
    let _Tan := TangentSpace (𝓡 4) (M := P)
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    0 < ν → ∀ hG : S.GeometryConditions, ActualFlatNormalConvention S →
      S.BoundaryIsFlat → ActualSourceFrameReads S → Measured S → 0 < k →
    ∀ (a : ℕ → S.Configuration) (R : ℕ → TF) (v : ℕ → Lp ActualReadVector 2 μ)
      (Cbound : ℝ),
      (∀ n, sameNativeWeakCurvature S (a n) (R n) ∧
        ((fun p => v n p) =ᵐ[μ] readOriginalFullCurvature S (R n)) ∧
        (ν : ℝ) * (‖v n‖ ^ 2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2)) →
      (∀ (n : ℕ) (H : TF), sameNativeWeakCurvature S (a n) H →
        ∀ᵐ q ∂μ, ‖readOriginalFullCurvature S (plus H) q‖ ≤ Cbound) →
    ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (BN : ℕ → ℝ≥0) (body : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S Z value further BN body →
    ∀ (P₁ : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P₁.family e)),
      P₁.CutoffConditions → (∀ e, P₁.fixed e = 0) →
    ∀ (γ : ℝ) (ε₁ C₁ M₁ L₁ B₁ : Bool → ℝ) (b₁ : Coefficients),
      let path := fun e t => P₁.cutoff e t • P₁.fixed e + P₁.bump e t • P₁.transition e
      let Zero := fun x : S.Configuration =>
        ∃ (a : ℕ → ActualCore S) (r : ℕ → EquationSpace S) (F W : ℕ → TF),
          actualFullZeroTrace S P₁.family V path γ ε₁ C₁ M₁ L₁ B₁ body b₁ x a r F W
      (∀ i, Zero (a i)) →
      ∀ A : ℕ → H, (∀ n, Phys (a n) (A n)) →
      ∀ (e : Bool) (d t₀ : ℕ → ℕ), (∀ n, 5 ≤ t₀ n) →
        ∀ p ∈ Set.range (Emap e), actualCompletedHeight disk p ∈ Set.Icc 3 4 →
        ∃ (f : ℕ → OpenPartialHomeomorph P P) (y : ℕ → S.Configuration) (B : ℕ → H),
          (∀ n,
            (f n).source = U e ∧
            ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (U e) ∧
            (∀ (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
              ∀ hp : Emap e p ∉ Set.range (Completion.surfaceMap disk),
                (f n (ASDGeometry.endPoint G e p hp)).val =
                  Emap e (originalCylinderTimeShift (((t₀ n - 3 : ℕ) : ℝ)) (Nat.cast_nonneg _) p)) ∧
            Phys (y n) (B n) ∧
            (∀ p ∈ mid e, B n p = originalActualAdjointTensorPullback E J e (f n) (A (d n)) p)) ∧
          ∃ F' : ℕ → TF,
          let Ω := (Set.range (Emap e) ∩ (actualCompletedHeight disk) ⁻¹' Set.Ioi 1) ∩
            (actualCompletedHeight disk) ⁻¹' Set.Ioo (5/2) (129/32)
          let Ω₀ := {q : P | q.val ∈ Ω}
          let V := ASDAdjoint.AdjointModel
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
          let _ell := fun i : I₀ => Sum.elim (fun _ => 0) (fun s => (charts s).ell) i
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
          let _K₀ := Metric.closedBall (0 : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1 / 8 : ℝ)
          let _O := Metric.ball (0 : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1 / 8 : ℝ)
          let Q₀ := Metric.closedBall (0 : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1 / 4 : ℝ)
          let _U₀ := Metric.ball (0 : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1 / 2 : ℝ)
          let _encode := fun Y : Fin 4 → V => (WithLp.toLp 2
            (fun p : Fin 3 × Fin 4 => colorRead b p.1 (Y p.2)) : C)
          ∃ i : I₀, base i = p ∧
            (∀ a, i = .inr a → ASDGeometry.normalProjection (ctr i) = 0) ∧
            ∃ (R sgn : ℝ) (g : MetricField) (A : ℕ → Fin 4 → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → V)
              (D₀ : ℕ → Fin 4 → Fin 4 → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → V) (L : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 ≃L[ℝ] OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (t : ℝ)
              (α : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 ≃ₜ OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (r : ℝ) (σ : ℕ → ℕ),
              let K := Metric.closedBall (ctr i) R
              let U := Metric.ball (ctr i) R
              let P₄ : Matrix (Fin 4) (Fin 4) ℝ := fun a j => (L (e₄ j)).ofLp a
              let H := fun z => P₄ᵀ * (g (α z) * P₄)
              let T' := Metric.ball (0 : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (r / 4)
              let A₀ := fun (n : ℕ) (j : Fin 4) (z : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) =>
                t • ∑ k : Fin 4, (L (e₄ j)).ofLp k • A (σ n) k (α z)
              StrictMono σ ∧
              SameFullPhysicalInput S (y ∘ σ) (F' ∘ σ) hG i R sgn g (A ∘ σ) (D₀ ∘ σ) ∧
              SameOriginalChartRows S (y ∘ σ) i R (A ∘ σ) ∧
              0 < R ∧ K ⊆ valid i ∧ inside i R ∧
              0 < t ∧ t < 1 ∧ α 0 = ctr i ∧
              (∀ z, α z = L (L.symm (ctr i) + t • z)) ∧
              α '' ClosedBall ⊆ valid i ∧ α '' ClosedBall ⊆ U ∧
              (∀ z ∈ ClosedBall, ∀ q, above i (α z) q → q ∈ Ω₀) ∧
              (∀ k z, α (integerDeck (ord i) k z) = ctr i + integerDeck (ord i) k (α z - ctr i)) ∧
              H 0 = 1 ∧ 0 < r ∧ r < 1 / 8 ∧
              ContDiffOn ℝ ∞ H T' ∧ (∀ z ∈ T', (H z).PosDef) ∧
              (∃ ε : ℝ, |ε| = 1 ∧
                ∃ J : ℕ → Fin 4 → Jet 2, ∀ n,
                  (∀ j, weakJet (J n j)) ∧
                  (∀ j, (fun z => (J n j).1 z) =ᵐ[OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] A₀ n j) ∧
                  ∀ᵐ z ∂OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ,
                    let K := nativePairRead (curvatureRow (fun j => (J n j).1 z)
                      (fun i j => (J n j).2 i z))
                    ∀ p : Fin 6, K p + ε • (∑ q : Fin 6,
                      physicalHodgeCoefficient (H z) p q • K q) = 0) ∧
              ∃ F₀ : ℕ → Fin 4 → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → V,
                (∀ n j, ContinuousOn (F₀ n j) Q₀) ∧
                (∀ n, ∀ᵐ z ∂(Flat Q₀), ∀ j, F₀ n j z = A₀ n j z) ∧
                ∀ φ : Matrix2 →L[ℝ] Quaternion ℝ,
                  (∀ A : Matrix2, φ A =
                    (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
                  let Aq := fun n j z => φ (matrixRead (F₀ n j z))
                  let dir := fun (j : Fin 4) (f : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → Quaternion ℝ) z =>
                    fderiv ℝ f z (EuclideanSpace.single j (1 : ℝ))
                  ∃ (C₁ : Fin 4 → ℕ → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → Quaternion ℝ) (Yrot : ℕ → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → Quaternion ℝ),
                    (∀ i, StrongReadAt 3 (0 : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (C₁ i)) ∧
                    (∀ n, ContDiffOn ℝ 1 (Yrot n) T' ∧ (∀ x ∈ T', ‖Yrot n x‖ = 1) ∧
                      ∀ i x, x ∈ T' → dir i (Yrot n) x + C₁ i n x * Yrot n x = Yrot n x * Aq n i x) ∧
                    (∀ n i, ContinuousOn (C₁ i n) T') ∧
                    (∀ n i z, z ∈ T' → (C₁ i n z).re = 0) := by
  classical
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro P
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ k H Phys g h Emap W U mid
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro TF Tan plus hν hG hNormal hFlat hFrames hMeasured hk
    a R v Cbound hSource hPlus Z value further BN body htable
    P₁ V hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ path Zero hZero
    A hA e d t₀ ht p hp hht
  obtain ⟨f, y, B, hrows, hlocal⟩ :=
    every_shift_past_five_carries_the_same_physical_curvature_bounds
      S hν hG hNormal hFlat hFrames hMeasured hk
      a R v Cbound hSource hPlus Z value further BN body htable
      P₁ V hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ hZero
      A hA e d t₀ ht
  obtain ⟨ho, hm, hcenter, hE, hsmall, F', u, hw, hr, he, hs, hνe, _⟩ := hlocal
  refine ⟨f, y, B, hrows, F', ?_⟩
  intro Ω Ω₀
  have hmid : mid e = Ω₀ := hm
  have hsub : Ω₀ ⊆ mid e := hmid.ge
  refine one_early_center_carries_the_signed_jets_and_the_aligned_physical_gauge
    S hG hν Ω ho y F' u ((15/16 : ℝ) * (4 * Real.pi^2))
    hE hsmall hw hr ?_ ?_ ?_ p (hcenter p hp hht)
  · intro n Q hQ
    exact he n Q (Set.Subset.trans hQ hsub)
  · intro n
    exact (hs n).mono fun _ hq hΩ => hq (hsub hΩ)
  · intro n Q hQ
    exact hνe n Q (Set.Subset.trans hQ hsub)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let k := S.order - 1
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (z : S.Configuration) (A : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric μ S.reference.val.val
        S.nativeAdjoint 1 k (fun _ => 1) z A
    let _g := S.metricData.metric
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let _W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let mid := fun e => {p : P | p ∈ U e ∧ 5/2 < h p ∧ h p < 129/32}
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let TF := ASDClosedGraph.TwoForm E
    let _Tan := TangentSpace (𝓡 4) (M := P)
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    0 < ν → ∀ hG : S.GeometryConditions, ActualFlatNormalConvention S →
      S.BoundaryIsFlat → ActualSourceFrameReads S → Measured S → 0 < k →
    ∀ (a : ℕ → S.Configuration) (R : ℕ → TF) (v : ℕ → Lp ActualReadVector 2 μ)
      (Cbound : ℝ),
      (∀ n, sameNativeWeakCurvature S (a n) (R n) ∧
        ((fun p => v n p) =ᵐ[μ] readOriginalFullCurvature S (R n)) ∧
        (ν : ℝ) * (‖v n‖ ^ 2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2)) →
      (∀ (n : ℕ) (H : TF), sameNativeWeakCurvature S (a n) H →
        ∀ᵐ q ∂μ, ‖readOriginalFullCurvature S (plus H) q‖ ≤ Cbound) →
    ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (BN : ℕ → ℝ≥0) (body : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S Z value further BN body →
    ∀ (P₁ : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P₁.family e)),
      P₁.CutoffConditions → (∀ e, P₁.fixed e = 0) →
    ∀ (γ : ℝ) (ε₁ C₁ M₁ L₁ B₁ : Bool → ℝ) (b₁ : Coefficients),
      let path := fun e t => P₁.cutoff e t • P₁.fixed e + P₁.bump e t • P₁.transition e
      let Zero := fun x : S.Configuration =>
        ∃ (a : ℕ → ActualCore S) (r : ℕ → EquationSpace S) (F W : ℕ → TF),
          actualFullZeroTrace S P₁.family V path γ ε₁ C₁ M₁ L₁ B₁ body b₁ x a r F W
      (∀ i, Zero (a i)) →
      ∀ A : ℕ → H, (∀ n, Phys (a n) (A n)) →
      ∀ (e : Bool) (d t₀ : ℕ → ℕ), (∀ n, 5 ≤ t₀ n) →
        ∀ p ∈ Set.range (Emap e), actualCompletedHeight disk p ∈ Set.Icc 3 4 →
        ∃ (f : ℕ → OpenPartialHomeomorph P P) (y : ℕ → S.Configuration) (B : ℕ → H),
          (∀ n,
            (f n).source = U e ∧
            ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (U e) ∧
            (∀ (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
              ∀ hp : Emap e p ∉ Set.range (Completion.surfaceMap disk),
                (f n (ASDGeometry.endPoint G e p hp)).val =
                  Emap e (originalCylinderTimeShift (((t₀ n - 3 : ℕ) : ℝ)) (Nat.cast_nonneg _) p)) ∧
            Phys (y n) (B n) ∧
            (∀ p ∈ mid e, B n p = originalActualAdjointTensorPullback E J e (f n) (A (d n)) p)) ∧
          ∃ F' : ℕ → TF,
          let Ω := (Set.range (Emap e) ∩ (actualCompletedHeight disk) ⁻¹' Set.Ioi 1) ∩
            (actualCompletedHeight disk) ⁻¹' Set.Ioo (5/2) (129/32)
          let Ω₀ := {q : P | q.val ∈ Ω}
          let V := ASDAdjoint.AdjointModel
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
          let _ell := fun i : I₀ => Sum.elim (fun _ => 0) (fun s => (charts s).ell) i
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
          let _K₀ := Metric.closedBall (0 : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1 / 8 : ℝ)
          let _O := Metric.ball (0 : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1 / 8 : ℝ)
          let Q₀ := Metric.closedBall (0 : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1 / 4 : ℝ)
          let _U₀ := Metric.ball (0 : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1 / 2 : ℝ)
          let _encode := fun Y : Fin 4 → V => (WithLp.toLp 2
            (fun p : Fin 3 × Fin 4 => colorRead b p.1 (Y p.2)) : C)
          ∃ i : I₀, base i = p ∧
            (∀ a, i = .inr a → ASDGeometry.normalProjection (ctr i) = 0) ∧
            ∃ (R sgn : ℝ) (g : MetricField) (A : ℕ → Fin 4 → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → V)
              (D₀ : ℕ → Fin 4 → Fin 4 → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → V) (L : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 ≃L[ℝ] OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (t : ℝ)
              (α : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 ≃ₜ OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (r : ℝ) (σ : ℕ → ℕ),
              let K := Metric.closedBall (ctr i) R
              let U := Metric.ball (ctr i) R
              let P₄ : Matrix (Fin 4) (Fin 4) ℝ := fun a j => (L (e₄ j)).ofLp a
              let H := fun z => P₄ᵀ * (g (α z) * P₄)
              let T' := Metric.ball (0 : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (r / 4)
              let A₀ := fun (n : ℕ) (j : Fin 4) (z : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) =>
                t • ∑ k : Fin 4, (L (e₄ j)).ofLp k • A (σ n) k (α z)
              StrictMono σ ∧
              SameFullPhysicalInput S (y ∘ σ) (F' ∘ σ) hG i R sgn g (A ∘ σ) (D₀ ∘ σ) ∧
              SameOriginalChartRows S (y ∘ σ) i R (A ∘ σ) ∧
              0 < R ∧ K ⊆ valid i ∧ inside i R ∧
              0 < t ∧ t < 1 ∧ α 0 = ctr i ∧
              (∀ z, α z = L (L.symm (ctr i) + t • z)) ∧
              α '' ClosedBall ⊆ valid i ∧ α '' ClosedBall ⊆ U ∧
              (∀ z ∈ ClosedBall, ∀ q, above i (α z) q → q ∈ Ω₀) ∧
              (∀ k z, α (integerDeck (ord i) k z) = ctr i + integerDeck (ord i) k (α z - ctr i)) ∧
              H 0 = 1 ∧ 0 < r ∧ r < 1 / 8 ∧
              ContDiffOn ℝ ∞ H T' ∧ (∀ z ∈ T', (H z).PosDef) ∧
              (∃ ε : ℝ, |ε| = 1 ∧
                ∃ J : ℕ → Fin 4 → Jet 2, ∀ n,
                  (∀ j, weakJet (J n j)) ∧
                  (∀ j, (fun z => (J n j).1 z) =ᵐ[OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] A₀ n j) ∧
                  ∀ᵐ z ∂OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ,
                    let K := nativePairRead (curvatureRow (fun j => (J n j).1 z)
                      (fun i j => (J n j).2 i z))
                    ∀ p : Fin 6, K p + ε • (∑ q : Fin 6,
                      physicalHodgeCoefficient (H z) p q • K q) = 0) ∧
              ∃ F₀ : ℕ → Fin 4 → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → V,
                (∀ n j, ContinuousOn (F₀ n j) Q₀) ∧
                (∀ n, ∀ᵐ z ∂(Flat Q₀), ∀ j, F₀ n j z = A₀ n j z) ∧
                ∀ φ : Matrix2 →L[ℝ] Quaternion ℝ,
                  (∀ A : Matrix2, φ A =
                    (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
                  let Aq := fun n j z => φ (matrixRead (F₀ n j z))
                  let dir := fun (j : Fin 4) (f : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → Quaternion ℝ) z =>
                    fderiv ℝ f z (EuclideanSpace.single j (1 : ℝ))
                  ∃ (C₁ : Fin 4 → ℕ → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → Quaternion ℝ) (Yrot : ℕ → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → Quaternion ℝ),
                    (∀ i, StrongReadAt 3 (0 : OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (C₁ i)) ∧
                    (∀ n, ContDiffOn ℝ 1 (Yrot n) T' ∧ (∀ x ∈ T', ‖Yrot n x‖ = 1) ∧
                      ∀ i x, x ∈ T' → dir i (Yrot n) x + C₁ i n x * Yrot n x = Yrot n x * Aq n i x) ∧
                    (∀ n i, ContinuousOn (C₁ i n) T') ∧
                    (∀ n i z, z ∈ T' → (C₁ i n z).re = 0) := one_subsequence_of_the_shift_has_its_own_actual_central_chart.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneSubsequenceOfTheShiftHasItsOwnActualCentralChart
