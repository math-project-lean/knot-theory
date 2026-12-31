import KnotHolonomy.ProofExecution20261113.OriginalTheSameLastPhysicalWindowHasBothVanishingTestsAndTheScaledStrongRead

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical

set_option maxHeartbeats 1070000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket curvatureRow matrixRead)
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open scoped Matrix Matrix.Norms.Elementwise
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck)
open OriginalTheSameChosenAffineChartHasTheActualDensityAndAllRegularReadings
open OriginalThatVeryFlatReferenceIsSmoothAcrossTheWholeNormalizedRegularAndBranchedBall
set_option linter.style.haveILetI false

open OriginalVanishingMovedMassSelectsThatSameSmoothReference
open OriginalTheActualScaledReferenceAndItsStrongConnectionShareThePhysicalRows

open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 CovariantSobolev ASDSectors CobordismPerturbations
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalASDRegularSourcePRO002NativeEndJointNorm
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndJointRankOneCoefficients
open OriginalTheActualUncutEndNormSpendsOnlyItsNativeTail

open MeasureTheory Filter
open scoped _root_.Topology ENNReal
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

open KnotHolonomy.ProofExecution20261113.OriginalTheMovedPhysicalConnectionAndThatVeryReferenceGiveBothStrongReads
open KnotHolonomy.ProofExecution20261113.OriginalEveryLastMovingSlabHasVanishingPhysicalColumnMass

open KnotHolonomy.ProofExecution20261113.OriginalTheActualLastStripHasTheStrongConnectionInItsVeryOwnFrame
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)
open KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows (Gram firstPairs)
open Set Filter MeasureTheory
open scoped ContDiff InnerProductSpace Classical _root_.Topology Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (Ball)
open KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
  (StrongReadAt)
local notation "Quat" => Quaternion ℝ
open KnotHolonomy.ProofExecution20261113.OriginalTheSameLastPhysicalWindowHasBothVanishingTestsAndTheScaledStrongRead

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualLastSignChartUsesTheSingleBoundedTable

universe u

theorem the_actual_last_sign_chart_uses_the_single_bounded_table :
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
        (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      let P₀ := ASDGeometry.Complement G
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      letI : MeasurableSpace P₀ := borel P₀
      S.GeometryConditions → S.BoundaryIsFlat → 1 < ν →
      ∀ (i : P₀ ⊕ Completion.Surface disk) (R : ℝ),
        let charts := fun s => S.atlas.charts s
        let X := fun a : P₀ => extChartAt (𝓡 4) a
        let T := fun a : P₀ => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
        let ctr := fun j : P₀ ⊕ Completion.Surface disk => Sum.elim
          (fun a : P₀ => X a a)
          (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) j
        let valid := fun j : P₀ ⊕ Completion.Surface disk => Sum.elim
          (fun a : P₀ => (X a).target ∩ ((X a).symm ⁻¹' (T a).baseSet))
          (fun s => ASDGeometry.uniformizingSource G ν (charts s).chart) j
        let c := ctr i
        let Ω := Metric.ball c R
        let _W : Set P₀ := Sum.elim
          (fun a : P₀ => (X a).source ∩ ((X a) ⁻¹' Ω))
          (fun s => {p : P₀ | p.val ∈ (charts s).chart.chart.target ∧
            dist ((charts s).chart.chart.symm p.val) c < R}) i
        let _D := Sum.elim (fun a : P₀ => (X a).target)
          (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) i
        let _d := Sum.elim (fun a : P₀ => AdjointCoordinateDensity.density G S.metricData.metric a)
          (fun s => actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s)) i

        let ord := fun j : P₀ ⊕ Completion.Surface disk => Sum.elim (fun _ => 1) (fun _ => ν) j
        let above := fun (j : P₀ ⊕ Completion.Surface disk) (z : Model 4) (q : P₀) =>
          Sum.elim (fun a : P₀ => (X a).symm z = q)
            (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
              ASDAdjoint.coverPoint ν (charts s).chart ⟨z, hz⟩ = q) j
        0 < R → Metric.closedBall c R ⊆ valid i →
        (∀ s, i = .inr s → ASDGeometry.normalProjection c = 0) →
        ∀ (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ), 0 < t →
        ∀ α : Model 4 ≃ₜ Model 4,
        (∀ z, α z = L (L.symm c + t • z)) →
        (∀ k z, α (integerDeck (ord i) k z) = c + integerDeck (ord i) k (α z - c)) →
        ∀ U T : Set (Model 4), 0 ∈ U → U ⊆ T → T ⊆ Ball → α '' U ⊆ Ω →
        let _Z := {z : Model 4 | ASDGeometry.normalProjection z = 0}
        let e₄ := S4StereographicMetric.basis
        let V := ASDAdjoint.AdjointModel
        let H₁ := ASDAdjoint.CovariantTensor S.bundle 1
        let Phys := fun (x : S.Configuration) (h : H₁) =>
          ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x h
        let _read := fun (j : P₀ ⊕ Completion.Surface disk) (h : H₁) (z : Model 4) =>
          Sum.elim (fun a : P₀ =>
            (continuousMultilinearCurryFin1 ℝ (Model 4) V).symm (anchoredHomRead V a h z))
            (fun s => originalActualOffAxisCoverTensor S.bundle S.adjoint (charts s) 1 h z) j
        IsOpen U →
        ∀ e : Bool,
        let mid := {p : P₀ |
          (p.val ∈ Set.range (ASDGeometry.openEndMap (d := disk) e) ∧
            1 < actualCompletedHeight disk p.val) ∧
          5 / 2 < actualCompletedHeight disk p.val ∧
          actualCompletedHeight disk p.val < 129 / 32}
        (∀ z ∈ Metric.closedBall (0 : Model 4) 1, ∀ p, above i (α z) p → p ∈ mid) →
        ∀ (y : ℕ → S.Configuration) (A : ℕ → Fin 4 → Model 4 → V),
          SameOriginalChartRows S y i R A →
          ∀ (ρ₄ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
            (∀ q : Quaternion ℝ,
              ρ₄ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
              ρ₄ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
              ρ₄ q 1 0 = -star (ρ₄ q 0 1) ∧ ρ₄ q 1 1 = star (ρ₄ q 0 0)) →
            (∀ A : Matrix2, φ A =
              (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
        ∀ F₀ : ℕ → Fin 4 → Model 4 → V,
          (∀ n, ∀ᵐ z ∂(volume.restrict (Metric.closedBall 0 (1 / 4))), ∀ j,
            F₀ n j z = t • ∑ k : Fin 4, (L (e₄ j)).ofLp k • A n k (α z)) →
        U ⊆ Metric.closedBall 0 (1 / 4) →
        α '' Metric.closedBall 0 1 ⊆ Ω →
        ∀ (c₁ : NativeEndCylinder Knot e ≃ₜ ↥(nativeEndRegion G e)),
          ActualUncutEndRead S e c₁ →
        ∀ (a : ℕ → S.Configuration) (A₁ : ℕ → H₁), (∀ n, Phys (a n) (A₁ n)) →
        let len := fun n : ℕ => n + 1
        let F := fun (x : S.Configuration) (p : P₀) => ∑ j, ‖x.val j p‖ ^ 2
        ∀ N : ℕ → ℕ,
          (∀ n, n + len n + 12 + len n ^ 6 ≤ N n) →
          (∀ n, (∫ p in {p : P₀ | ((N n - len n - 4 : ℕ) : ℝ) ≤ actualCompletedHeight disk p.val},
            F (a n) p ∂S.measure) ≤ (1/4 : ℝ)^n) →
        ∀ (d t₀ : ℕ → ℕ), (∀ n, n ≤ d n) →
          (∀ n, N (d n) - len (d n) - 3 ≤ t₀ n ∧ t₀ n < N (d n) - 3) →
          let μ := fun n => ((volume : Measure ℝ).restrict
            (Icc ((t₀ n : ℝ) - 1) ((t₀ n : ℝ) + 2))).prod (endBaseVolume Knot ν e)
          let σ := fun n => ((↑(d n + 1 : ℕ) : ℝ) ^ 2)
          Tendsto (fun n => (y n).val) atTop (𝓝 0) →
          Tendsto (fun n => σ n • (y n).val) atTop (𝓝 0) →
          let Aq := fun n j z => φ (ASDAdjoint.modelMatrix (F₀ n j z))
          (∀ n j, ContinuousOn (Aq n j) T) →
        let Y := EndBase Knot e
        ∀ C : ℝ≥0∞, C ≠ ⊤ →
        ∀ W : Set (Model 4), volume.restrict W = volume.restrict U →
        ∀ π₀ : ℕ → Model 4 → ℝ × Y, (∀ n, Measurable (π₀ n)) →
          (∀ n, Measure.map (π₀ n) (volume.restrict W) ≤ C • μ n) →
        ∀ (frame : Model 4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
          (M : Model 4 → Matrix (Fin 4) (Fin 4) ℝ),
          (∀ z ∈ W, ∀ j, ∑ k, (M z k j) ^ 2 ≤ (2 : ℝ) ^ 2) →
        ∀ Bc : Fin 4 → Model 4 → Quaternion ℝ,
          (∀ j, ContDiffOn ℝ ∞ (Bc j) T) →
        let E := S.bundle
        letI : ∀ q : P₀, NormedAddCommGroup (E.Fiber q) :=
          fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
        letI : ∀ q : P₀, InnerProductSpace ℂ (E.Fiber q) :=
          fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
        letI : ∀ q : P₀, NormedSpace ℝ (E.Fiber q) :=
          fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
        letI : ∀ q : P₀, IsScalarTower ℝ ℂ (E.Fiber q) :=
          fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
        letI : ∀ q : P₀, FiniteDimensional ℂ (E.Fiber q) :=
          fun q => ASDAdjoint.fiberFiniteDimensional E q
        letI : ∀ q : P₀, CompleteSpace (E.Fiber q) :=
          fun q => ASDAdjoint.fiberCompleteSpace E q
        letI : ∀ q : P₀, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
          fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
        letI : ∀ q : P₀, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
          fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
        letI : ∀ q : P₀, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
          fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
        let η := φ.comp SU2HilbertTrace.toMatrix
        let r (t : ℝ) : Completion.PositiveTime :=
          ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
        let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
          actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
        let Xend (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
            PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
          WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
        (∀ᵐ z ∂volume.restrict W, ∀ n j, Aq n j z - Bc j z =
            ∑ k, M z k j • frame z (Xend (A₁ (d n)) (π₀ n z) k)) →
        ∀ s : ℕ → ℕ, StrictMono s →
        ∀ (split : S4StereographicMetric.E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
          (R₀ ε : ℝ) (G : S4StereographicMetric.E4 → Gram) (ρ : S4StereographicMetric.E4 → ℝ) (Emax : ℝ),
          let C₀ := 16 * 2 * C.toReal ^ (1 / 2 : ℝ)
          let B := Bc
          let x₀ := (0 : S4StereographicMetric.E4)
          let normal := fun x : S4StereographicMetric.E4 => (WithLp.ofLp (split x)).2
          let Z := {x : S4StereographicMetric.E4 | normal x = 0}
          let V := U \ Z
          let μ := volume.restrict V
          let Z₁ := Lp Quat 2 μ
          let L := fun n => ((d n + 1 : ℕ) : ℝ)
          let d₀ := fun (i : Fin 4) (v : S4StereographicMetric.E4 → Quat) (x : S4StereographicMetric.E4) =>
            fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
          let D := fun (C E : Fin 4 → S4StereographicMetric.E4 → Quat)
            (i : Fin 4) (v : S4StereographicMetric.E4 → Quat) x =>
              d₀ i v x + E i x * v x - v x * C i x
          let g₀ := fun (i j : Fin 4) (x : S4StereographicMetric.E4) => ρ x * (G x)⁻¹ j i
          let J := fun (z : Fin 4 → Fin 4 → S4StereographicMetric.E4 → Quat)
            (C : Fin 4 → S4StereographicMetric.E4 → Quat)
            (x : S4StereographicMetric.E4) (i j : Fin 4) =>
              z i j x - z j i x + C i x * C j x - C j x * C i x
          0 < R₀ →
          Metric.closedBall x₀ R₀ ⊆ {x : S4StereographicMetric.E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
          |ε| = 1 →
          ContDiffOn ℝ ∞ G T → (∀ x ∈ T, (G x).PosDef) →
          ContDiffOn ℝ ∞ ρ T → (∀ x ∈ T, 0 < ρ x) →
          (∀ i z, z ∈ T → (B i z).re = 0) →
          G x₀ = 1 → ρ x₀ = 1 →
          (∀ x ∈ T, ∀ i j, J (fun i j => d₀ i (B j)) B x i j = 0) →
          (∀ n, ∃ a : Fin 4 → Fin 4 → S4StereographicMetric.E4 → Quat,
            (∀ O : Set S4StereographicMetric.E4, IsOpen O → O ⊆ T →
              ∀ i j, MemLp (a i j) 2 (volume.restrict O) ∧
                weakSixLocalDirection O (Aq (s n) j) (a i j) i) ∧
            (∀ᵐ x ∂volume.restrict T, ∀ p : Fin 6,
              J a (Aq (s n)) x (pairFirst p) (pairSecond p) +
                ε • (∑ q : Fin 6, physicalHodgeCoefficient (G x) p q •
                  J a (Aq (s n)) x (pairFirst q) (pairSecond q)) = 0)) →
          V ⊆ W → W ⊆ U → volume.restrict V = volume.restrict U →
          let X₀ := ↥(Set.Icc (3 : ℝ) 4) × Y
          let Y₀ := ↥(Set.Icc (3 : ℝ) 4) × UnitS3
          let ι := fun x : X₀ => ((x.1, x.2.val) : Y₀)
          let st := fun y : Y =>
            stereographic' 3 (ASDGeometry.endKnot (K := Knot) e (1 : Circle)) y.val
          ∀ (J₀ : S4StereographicMetric.E4 ≃L[ℝ] (ℝ × Model 3)) (p : Y₀)
            (raw : ℕ → S4StereographicMetric.E4 → Quat) (v : ℕ → ℝ × Y → Quat × PiLp 2 (fun _ : Fin 4 => Quat))
            (err : ℕ → ℝ),
          let enc := fun u : ℝ × Y => J₀.symm (u.1, st u.2)
          (∀ n u, raw n (enc u) = (v n u).1) →
          0 ≤ Emax → (∀ n, err n ≤ Emax) →
          IsOpen W →
          (∀ n, ∀ z ∈ W, ContDiffAt ℝ 1 (enc ∘ π₀ n) z ∧
            (fderiv ℝ (enc ∘ π₀ n) z).IsInvertible) →
          (∀ u : Quat, ContinuousOn (fun z => frame z u) W) →
          (∀ n, MapsTo (π₀ n) W (Ioo ((t₀ n : ℝ) - 1) ((t₀ n : ℝ) + 2) ×ˢ univ)) →
          (∀ z ∈ W, frame z 1 = 1) →
          (∀ δ : ℝ, 0 < δ → ∃ H : Set Y₀, IsOpen H ∧ p ∈ H ∧
            ∀ x : X₀, ι x ∈ H →
              ∃ z ∈ Metric.closedBall x₀ δ, z ∈ W ∧
                ∀ n, π₀ n z = (x.1.val + ((t₀ n - 3 : ℕ) : ℝ), x.2)) →
          (∀ n, ∃ w : Z₁, ∃ R : Fin 4 → Z₁,
            (⇑w =ᵐ[μ] (fun z => frame z ((v n (π₀ n z)).1))) ∧
            (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) = (∑ i, ‖R i‖) ∧
            L n * (∑ i, ‖(L n ^ 2) • R i‖) ≤ C₀ * Real.sqrt (25 * err n) ∧
            (∀ φ : S4StereographicMetric.E4 → Quat,
              ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
              (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂μ) +
                (∫ x, ⟪w x, D (Aq n) B i φ x⟫_ℝ ∂μ) = 0) ∧
              (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪R i x, D (Aq n) B j φ x⟫_ℝ ∂μ) = 0)) →
        ∃ (split : S4StereographicMetric.E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
            (U : Set S4StereographicMetric.E4) (x₀ : S4StereographicMetric.E4) (R₀ ε : ℝ)
            (G : S4StereographicMetric.E4 → Gram) (ρ : S4StereographicMetric.E4 → ℝ) (B : Fin 4 → S4StereographicMetric.E4 → Quaternion ℝ)
            (D₁ : Fin 4 → ℕ → S4StereographicMetric.E4 → Quaternion ℝ)
            (_b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
            (_coord : (Fin 2 × Fin 2) ≃ Fin 4)
            (r' : ℕ → Fin 4 → S4StereographicMetric.E4 → Quaternion ℝ)
            (a : ℕ → Fin 4 → Fin 4 → S4StereographicMetric.E4 → Quaternion ℝ)
            (w₀ : ℕ → S4StereographicMetric.E4 → Quaternion ℝ),
          let normal := fun x : S4StereographicMetric.E4 => (WithLp.ofLp (split x)).2
          let Z := {x : S4StereographicMetric.E4 | normal x = 0}
          let C := fun i n z => B i z + D₁ i n z
          let A := fun n i => C i n
          let d₀ := fun (i : Fin 4) (v : S4StereographicMetric.E4 → Quaternion ℝ)
            (x : S4StereographicMetric.E4) =>
              fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
          let D := fun (C E : Fin 4 → S4StereographicMetric.E4 → Quaternion ℝ)
            (i : Fin 4) (v : S4StereographicMetric.E4 → Quaternion ℝ) x =>
              d₀ i v x + E i x * v x - v x * C i x
          let J := fun (z : Fin 4 → Fin 4 → S4StereographicMetric.E4 → Quaternion ℝ)
            (C : Fin 4 → S4StereographicMetric.E4 → Quaternion ℝ)
            (x : S4StereographicMetric.E4) (i j : Fin 4) =>
              z i j x - z j i x + C i x * C j x - C j x * C i x
          let E₀ := fun (W : Set S4StereographicMetric.E4) n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict W)).toReal
          let g₀ := fun (i j : Fin 4) (x : S4StereographicMetric.E4) => ρ x * (G x)⁻¹ j i
          let V := U \ Z
          let μ := volume.restrict V
          IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ball ∧ 0 < R₀ ∧
          Metric.closedBall x₀ R₀ ⊆ {x : S4StereographicMetric.E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
          |ε| = 1 ∧
          ContDiffOn ℝ ∞ G U ∧ (∀ x ∈ U, (G x).PosDef) ∧
          ContDiffOn ℝ ∞ ρ U ∧ (∀ i, ContDiffOn ℝ ∞ (B i) U) ∧
          G x₀ = 1 ∧ ρ x₀ = 1 ∧
          (∀ x ∈ U, ∀ i j, J (fun i j => d₀ i (B j)) B x i j = 0) ∧
          (∀ j, StrongReadAt 3 x₀ (C j)) ∧
          (∀ i, StrongReadAt 3 x₀ (fun n z => (((d (s n) + 1 : ℕ) : ℝ) ^ 2) • D₁ i n z)) ∧
          (∀ n,
                (∀ i, MemLp (r' n i) 2 (volume.restrict U)) ∧
                (∀ O : Set S4StereographicMetric.E4, IsOpen O → IsCompact (closure O) → closure O ⊆ V →
                  ∀ i j, MemLp (a n i j) 2 (volume.restrict O) ∧
                    weakSixLocalDirection O (A n j) (a n i j) i) ∧
                (∀ᵐ x ∂μ, ∀ k : Fin 3,
                  J (a n) (A n) x (pairFirst (firstPairs k)) (pairSecond (firstPairs k)) +
                    ε • (∑ q : Fin 6, physicalHodgeCoefficient (G x) (firstPairs k) q •
                      J (a n) (A n) x (pairFirst q) (pairSecond q)) = 0) ∧
                (∀ i, ContinuousOn (A n i) V) ∧
                MemLp (w₀ n) 2 μ ∧
                (∀ φ : S4StereographicMetric.E4 → Quaternion ℝ,
                  ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
                  (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂μ) +
                    (∫ x, ⟪w₀ n x, D (A n) B i φ x⟫_ℝ ∂μ) = 0) ∧
                  (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' n i x, D (A n) B j φ x⟫_ℝ ∂μ) = 0)) ∧
            (∀ x ∈ U, 0 < ρ x) ∧
            (∀ n i, ContinuousOn (C i n) U) ∧
            (∀ n i z, z ∈ U → (B i z).re = 0 ∧ (C i n z).re = 0) ∧
          Tendsto (E₀ U) atTop (𝓝 0) ∧
          Tendsto (fun n => |(((d (s n) + 1 : ℕ) : ℝ) ^ 2)| * E₀ U n) atTop (𝓝 0) ∧
          let j := fun n => t₀ (s n)
          ∃ (W : Set S4StereographicMetric.E4) (π₀ : ℕ → S4StereographicMetric.E4 → ℝ × EndBase Knot e) (frame : S4StereographicMetric.E4 → Quat ≃ₗᵢ[ℝ] Quat),
            let χ := fun n => enc ∘ π₀ n
            IsOpen W ∧ W ⊆ U ∧ V ⊆ W ∧
            (∀ n, ∀ z ∈ W, ContDiffAt ℝ 1 (χ n) z ∧
              (fderiv ℝ (χ n) z).IsInvertible) ∧
            (∀ u : Quat, ContinuousOn (fun z => frame z u) W) ∧
            (∀ n, MapsTo (π₀ n) W (Ioo ((j n : ℝ) - 1) ((j n : ℝ) + 2) ×ˢ univ)) ∧
            (∀ z ∈ W, frame z 1 = 1) ∧
            (∀ ρ : ℝ, 0 < ρ → ∃ H : Set Y₀, IsOpen H ∧ p ∈ H ∧
              ∀ x : X₀, ι x ∈ H →
                ∃ z ∈ Metric.closedBall x₀ ρ, z ∈ W ∧
                  ∀ n, (x.1.val + ((j n - 3 : ℕ) : ℝ), x.2) = π₀ n z) ∧
            (∀ n, ∀ᵐ z ∂volume.restrict W, w₀ n z = frame z (raw (s n) (χ n z))) := by
  intro Knot disk ν omega S G P₀
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P₀ := borel P₀
  intro hG hFlat hν i R charts X triv₀ ctr valid c Ω W₀ _D den ord above hR hvalid hc
    L t ht α ha hd U T hzero hUT hT hU _Z e₄ V H₁ Phys _read hopen e mid hmid y A hrows ρ₄ φ hρ₄ hφ F₀ hF₀
    hsub hball c₁ hc₁ a A₁ hA₁ len F N hN htail d t₀ hd₀ ht₀ μ σ hy hσ Aq hcont
    Y C hC W hW π₀ hπ hdom frame M hM Bc hBc E
    η Ypos row Xend hdiff s hs
    split R₀ ε G₀ ρ Emax C₀ B x₀ normal plane V₀ μ₀ Z₁ L₀ d₀ D g₀ J
    hR₀ hbox hε hmetric hpos hρ hρpos him hG₀ hρ₀ hflat hweak hVW hWU hfull
    X₀ Y₀ ι st J₀ p raw v err enc hraw hmax herr hopenW hχ hframe hmap hone hlift htest
  let obs := fun n z => frame z (raw (s n) (enc (π₀ (s n) z)))
  have hproj : ∀ n, ∃ w : Z₁, ∃ R : Fin 4 → Z₁,
      (⇑w =ᵐ[μ₀] obs n) ∧
      (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) = (∑ i, ‖R i‖) ∧
      L₀ (s n) * (∑ i, ‖(L₀ (s n) ^ 2) • R i‖) ≤ C₀ * Real.sqrt (25 * err (s n)) ∧
      (∀ φ : S4StereographicMetric.E4 → Quat,
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V₀ →
        (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂μ₀) +
          (∫ x, ⟪w x, D (Aq (s n)) B i φ x⟫_ℝ ∂μ₀) = 0) ∧
        (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪R i x, D (Aq (s n)) B j φ x⟫_ℝ ∂μ₀) = 0) := by
    intro n
    obtain ⟨w, R', hw, hnorm, hbound, hpair⟩ := htest (s n)
    refine ⟨w, R', ?_, hnorm, hbound, hpair⟩
    filter_upwards [hw] with z hz
    change w z = frame z (raw (s n) (enc (π₀ (s n) z)))
    rw [hraw]
    exact hz
  obtain ⟨b, coord, r', a', w₀, hwindow⟩ :=
    the_same_last_physical_window_has_both_vanishing_tests_and_the_scaled_strong_read
      S hG hFlat hν i R hR hvalid hc L t ht α ha hd U T hzero hUT hT hU hopen e hmid
      y A hrows ρ₄ φ hρ₄ hφ F₀ hF₀ hsub hball c₁ hc₁ a A₁ hA₁ N hN htail d t₀ hd₀ ht₀
      hy hσ hcont C hC W hW π₀ hπ hdom frame M hM Bc hBc hdiff s hs
      split R₀ ε G₀ ρ Emax (err ∘ s) obs hR₀ hbox hε hmetric hpos hρ hρpos him
      hG₀ hρ₀ hflat hweak hVW hWU hfull hmax (fun n => herr (s n)) hproj
  obtain ⟨ho, hz, hball', hr, hbox', heps, hg, hp, hρ', hb, hg₀, hρ₀', hflat',
    hstrong, hscaled, htests, hpositive, hcontinuous, hreal, hsmall, hsmall₂, hobs⟩ := hwindow
  refine ⟨split, U, x₀, R₀, ε, G₀, ρ, B, (fun i n z => Aq (s n) i z - B i z),
    b, coord, r', a', w₀, ho, hz, hball', hr, hbox', heps, hg, hp, hρ', hb, hg₀, hρ₀',
    hflat', hstrong, hscaled, htests, hpositive, hcontinuous, hreal, hsmall, hsmall₂,
    W, π₀ ∘ s, frame, hopenW, hWU, hVW, (fun n => hχ (s n)), hframe,
    (fun n => hmap (s n)), hone, ?_, hobs⟩
  intro δ hδ
  obtain ⟨H, hH, hpH, hsample⟩ := hlift δ hδ
  refine ⟨H, hH, hpH, ?_⟩
  intro x hx
  obtain ⟨z, hzδ, hzW, hall⟩ := hsample x hx
  exact ⟨z, hzδ, hzW, fun n => (hall (s n)).symm⟩

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
        (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      let P₀ := ASDGeometry.Complement G
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      letI : MeasurableSpace P₀ := borel P₀
      S.GeometryConditions → S.BoundaryIsFlat → 1 < ν →
      ∀ (i : P₀ ⊕ Completion.Surface disk) (R : ℝ),
        let charts := fun s => S.atlas.charts s
        let X := fun a : P₀ => extChartAt (𝓡 4) a
        let T := fun a : P₀ => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
        let ctr := fun j : P₀ ⊕ Completion.Surface disk => Sum.elim
          (fun a : P₀ => X a a)
          (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) j
        let valid := fun j : P₀ ⊕ Completion.Surface disk => Sum.elim
          (fun a : P₀ => (X a).target ∩ ((X a).symm ⁻¹' (T a).baseSet))
          (fun s => ASDGeometry.uniformizingSource G ν (charts s).chart) j
        let c := ctr i
        let Ω := Metric.ball c R
        let _W : Set P₀ := Sum.elim
          (fun a : P₀ => (X a).source ∩ ((X a) ⁻¹' Ω))
          (fun s => {p : P₀ | p.val ∈ (charts s).chart.chart.target ∧
            dist ((charts s).chart.chart.symm p.val) c < R}) i
        let _D := Sum.elim (fun a : P₀ => (X a).target)
          (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) i
        let _d := Sum.elim (fun a : P₀ => AdjointCoordinateDensity.density G S.metricData.metric a)
          (fun s => actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s)) i

        let ord := fun j : P₀ ⊕ Completion.Surface disk => Sum.elim (fun _ => 1) (fun _ => ν) j
        let above := fun (j : P₀ ⊕ Completion.Surface disk) (z : Model 4) (q : P₀) =>
          Sum.elim (fun a : P₀ => (X a).symm z = q)
            (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
              ASDAdjoint.coverPoint ν (charts s).chart ⟨z, hz⟩ = q) j
        0 < R → Metric.closedBall c R ⊆ valid i →
        (∀ s, i = .inr s → ASDGeometry.normalProjection c = 0) →
        ∀ (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ), 0 < t →
        ∀ α : Model 4 ≃ₜ Model 4,
        (∀ z, α z = L (L.symm c + t • z)) →
        (∀ k z, α (integerDeck (ord i) k z) = c + integerDeck (ord i) k (α z - c)) →
        ∀ U T : Set (Model 4), 0 ∈ U → U ⊆ T → T ⊆ Ball → α '' U ⊆ Ω →
        let _Z := {z : Model 4 | ASDGeometry.normalProjection z = 0}
        let e₄ := S4StereographicMetric.basis
        let V := ASDAdjoint.AdjointModel
        let H₁ := ASDAdjoint.CovariantTensor S.bundle 1
        let Phys := fun (x : S.Configuration) (h : H₁) =>
          ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x h
        let _read := fun (j : P₀ ⊕ Completion.Surface disk) (h : H₁) (z : Model 4) =>
          Sum.elim (fun a : P₀ =>
            (continuousMultilinearCurryFin1 ℝ (Model 4) V).symm (anchoredHomRead V a h z))
            (fun s => originalActualOffAxisCoverTensor S.bundle S.adjoint (charts s) 1 h z) j
        IsOpen U →
        ∀ e : Bool,
        let mid := {p : P₀ |
          (p.val ∈ Set.range (ASDGeometry.openEndMap (d := disk) e) ∧
            1 < actualCompletedHeight disk p.val) ∧
          5 / 2 < actualCompletedHeight disk p.val ∧
          actualCompletedHeight disk p.val < 129 / 32}
        (∀ z ∈ Metric.closedBall (0 : Model 4) 1, ∀ p, above i (α z) p → p ∈ mid) →
        ∀ (y : ℕ → S.Configuration) (A : ℕ → Fin 4 → Model 4 → V),
          SameOriginalChartRows S y i R A →
          ∀ (ρ₄ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
            (∀ q : Quaternion ℝ,
              ρ₄ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
              ρ₄ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
              ρ₄ q 1 0 = -star (ρ₄ q 0 1) ∧ ρ₄ q 1 1 = star (ρ₄ q 0 0)) →
            (∀ A : Matrix2, φ A =
              (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
        ∀ F₀ : ℕ → Fin 4 → Model 4 → V,
          (∀ n, ∀ᵐ z ∂(volume.restrict (Metric.closedBall 0 (1 / 4))), ∀ j,
            F₀ n j z = t • ∑ k : Fin 4, (L (e₄ j)).ofLp k • A n k (α z)) →
        U ⊆ Metric.closedBall 0 (1 / 4) →
        α '' Metric.closedBall 0 1 ⊆ Ω →
        ∀ (c₁ : NativeEndCylinder Knot e ≃ₜ ↥(nativeEndRegion G e)),
          ActualUncutEndRead S e c₁ →
        ∀ (a : ℕ → S.Configuration) (A₁ : ℕ → H₁), (∀ n, Phys (a n) (A₁ n)) →
        let len := fun n : ℕ => n + 1
        let F := fun (x : S.Configuration) (p : P₀) => ∑ j, ‖x.val j p‖ ^ 2
        ∀ N : ℕ → ℕ,
          (∀ n, n + len n + 12 + len n ^ 6 ≤ N n) →
          (∀ n, (∫ p in {p : P₀ | ((N n - len n - 4 : ℕ) : ℝ) ≤ actualCompletedHeight disk p.val},
            F (a n) p ∂S.measure) ≤ (1/4 : ℝ)^n) →
        ∀ (d t₀ : ℕ → ℕ), (∀ n, n ≤ d n) →
          (∀ n, N (d n) - len (d n) - 3 ≤ t₀ n ∧ t₀ n < N (d n) - 3) →
          let μ := fun n => ((volume : Measure ℝ).restrict
            (Icc ((t₀ n : ℝ) - 1) ((t₀ n : ℝ) + 2))).prod (endBaseVolume Knot ν e)
          let σ := fun n => ((↑(d n + 1 : ℕ) : ℝ) ^ 2)
          Tendsto (fun n => (y n).val) atTop (𝓝 0) →
          Tendsto (fun n => σ n • (y n).val) atTop (𝓝 0) →
          let Aq := fun n j z => φ (ASDAdjoint.modelMatrix (F₀ n j z))
          (∀ n j, ContinuousOn (Aq n j) T) →
        let Y := EndBase Knot e
        ∀ C : ℝ≥0∞, C ≠ ⊤ →
        ∀ W : Set (Model 4), volume.restrict W = volume.restrict U →
        ∀ π₀ : ℕ → Model 4 → ℝ × Y, (∀ n, Measurable (π₀ n)) →
          (∀ n, Measure.map (π₀ n) (volume.restrict W) ≤ C • μ n) →
        ∀ (frame : Model 4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
          (M : Model 4 → Matrix (Fin 4) (Fin 4) ℝ),
          (∀ z ∈ W, ∀ j, ∑ k, (M z k j) ^ 2 ≤ (2 : ℝ) ^ 2) →
        ∀ Bc : Fin 4 → Model 4 → Quaternion ℝ,
          (∀ j, ContDiffOn ℝ ∞ (Bc j) T) →
        let E := S.bundle
        letI : ∀ q : P₀, NormedAddCommGroup (E.Fiber q) :=
          fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
        letI : ∀ q : P₀, InnerProductSpace ℂ (E.Fiber q) :=
          fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
        letI : ∀ q : P₀, NormedSpace ℝ (E.Fiber q) :=
          fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
        letI : ∀ q : P₀, IsScalarTower ℝ ℂ (E.Fiber q) :=
          fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
        letI : ∀ q : P₀, FiniteDimensional ℂ (E.Fiber q) :=
          fun q => ASDAdjoint.fiberFiniteDimensional E q
        letI : ∀ q : P₀, CompleteSpace (E.Fiber q) :=
          fun q => ASDAdjoint.fiberCompleteSpace E q
        letI : ∀ q : P₀, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
          fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
        letI : ∀ q : P₀, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
          fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
        letI : ∀ q : P₀, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
          fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
        let η := φ.comp SU2HilbertTrace.toMatrix
        let r (t : ℝ) : Completion.PositiveTime :=
          ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
        let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
          actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
        let Xend (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
            PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
          WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
        (∀ᵐ z ∂volume.restrict W, ∀ n j, Aq n j z - Bc j z =
            ∑ k, M z k j • frame z (Xend (A₁ (d n)) (π₀ n z) k)) →
        ∀ s : ℕ → ℕ, StrictMono s →
        ∀ (split : S4StereographicMetric.E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
          (R₀ ε : ℝ) (G : S4StereographicMetric.E4 → Gram) (ρ : S4StereographicMetric.E4 → ℝ) (Emax : ℝ),
          let C₀ := 16 * 2 * C.toReal ^ (1 / 2 : ℝ)
          let B := Bc
          let x₀ := (0 : S4StereographicMetric.E4)
          let normal := fun x : S4StereographicMetric.E4 => (WithLp.ofLp (split x)).2
          let Z := {x : S4StereographicMetric.E4 | normal x = 0}
          let V := U \ Z
          let μ := volume.restrict V
          let Z₁ := Lp Quat 2 μ
          let L := fun n => ((d n + 1 : ℕ) : ℝ)
          let d₀ := fun (i : Fin 4) (v : S4StereographicMetric.E4 → Quat) (x : S4StereographicMetric.E4) =>
            fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
          let D := fun (C E : Fin 4 → S4StereographicMetric.E4 → Quat)
            (i : Fin 4) (v : S4StereographicMetric.E4 → Quat) x =>
              d₀ i v x + E i x * v x - v x * C i x
          let g₀ := fun (i j : Fin 4) (x : S4StereographicMetric.E4) => ρ x * (G x)⁻¹ j i
          let J := fun (z : Fin 4 → Fin 4 → S4StereographicMetric.E4 → Quat)
            (C : Fin 4 → S4StereographicMetric.E4 → Quat)
            (x : S4StereographicMetric.E4) (i j : Fin 4) =>
              z i j x - z j i x + C i x * C j x - C j x * C i x
          0 < R₀ →
          Metric.closedBall x₀ R₀ ⊆ {x : S4StereographicMetric.E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
          |ε| = 1 →
          ContDiffOn ℝ ∞ G T → (∀ x ∈ T, (G x).PosDef) →
          ContDiffOn ℝ ∞ ρ T → (∀ x ∈ T, 0 < ρ x) →
          (∀ i z, z ∈ T → (B i z).re = 0) →
          G x₀ = 1 → ρ x₀ = 1 →
          (∀ x ∈ T, ∀ i j, J (fun i j => d₀ i (B j)) B x i j = 0) →
          (∀ n, ∃ a : Fin 4 → Fin 4 → S4StereographicMetric.E4 → Quat,
            (∀ O : Set S4StereographicMetric.E4, IsOpen O → O ⊆ T →
              ∀ i j, MemLp (a i j) 2 (volume.restrict O) ∧
                weakSixLocalDirection O (Aq (s n) j) (a i j) i) ∧
            (∀ᵐ x ∂volume.restrict T, ∀ p : Fin 6,
              J a (Aq (s n)) x (pairFirst p) (pairSecond p) +
                ε • (∑ q : Fin 6, physicalHodgeCoefficient (G x) p q •
                  J a (Aq (s n)) x (pairFirst q) (pairSecond q)) = 0)) →
          V ⊆ W → W ⊆ U → volume.restrict V = volume.restrict U →
          let X₀ := ↥(Set.Icc (3 : ℝ) 4) × Y
          let Y₀ := ↥(Set.Icc (3 : ℝ) 4) × UnitS3
          let ι := fun x : X₀ => ((x.1, x.2.val) : Y₀)
          let st := fun y : Y =>
            stereographic' 3 (ASDGeometry.endKnot (K := Knot) e (1 : Circle)) y.val
          ∀ (J₀ : S4StereographicMetric.E4 ≃L[ℝ] (ℝ × Model 3)) (p : Y₀)
            (raw : ℕ → S4StereographicMetric.E4 → Quat) (v : ℕ → ℝ × Y → Quat × PiLp 2 (fun _ : Fin 4 => Quat))
            (err : ℕ → ℝ),
          let enc := fun u : ℝ × Y => J₀.symm (u.1, st u.2)
          (∀ n u, raw n (enc u) = (v n u).1) →
          0 ≤ Emax → (∀ n, err n ≤ Emax) →
          IsOpen W →
          (∀ n, ∀ z ∈ W, ContDiffAt ℝ 1 (enc ∘ π₀ n) z ∧
            (fderiv ℝ (enc ∘ π₀ n) z).IsInvertible) →
          (∀ u : Quat, ContinuousOn (fun z => frame z u) W) →
          (∀ n, MapsTo (π₀ n) W (Ioo ((t₀ n : ℝ) - 1) ((t₀ n : ℝ) + 2) ×ˢ univ)) →
          (∀ z ∈ W, frame z 1 = 1) →
          (∀ δ : ℝ, 0 < δ → ∃ H : Set Y₀, IsOpen H ∧ p ∈ H ∧
            ∀ x : X₀, ι x ∈ H →
              ∃ z ∈ Metric.closedBall x₀ δ, z ∈ W ∧
                ∀ n, π₀ n z = (x.1.val + ((t₀ n - 3 : ℕ) : ℝ), x.2)) →
          (∀ n, ∃ w : Z₁, ∃ R : Fin 4 → Z₁,
            (⇑w =ᵐ[μ] (fun z => frame z ((v n (π₀ n z)).1))) ∧
            (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) = (∑ i, ‖R i‖) ∧
            L n * (∑ i, ‖(L n ^ 2) • R i‖) ≤ C₀ * Real.sqrt (25 * err n) ∧
            (∀ φ : S4StereographicMetric.E4 → Quat,
              ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
              (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂μ) +
                (∫ x, ⟪w x, D (Aq n) B i φ x⟫_ℝ ∂μ) = 0) ∧
              (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪R i x, D (Aq n) B j φ x⟫_ℝ ∂μ) = 0)) →
        ∃ (split : S4StereographicMetric.E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
            (U : Set S4StereographicMetric.E4) (x₀ : S4StereographicMetric.E4) (R₀ ε : ℝ)
            (G : S4StereographicMetric.E4 → Gram) (ρ : S4StereographicMetric.E4 → ℝ) (B : Fin 4 → S4StereographicMetric.E4 → Quaternion ℝ)
            (D₁ : Fin 4 → ℕ → S4StereographicMetric.E4 → Quaternion ℝ)
            (_b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
            (_coord : (Fin 2 × Fin 2) ≃ Fin 4)
            (r' : ℕ → Fin 4 → S4StereographicMetric.E4 → Quaternion ℝ)
            (a : ℕ → Fin 4 → Fin 4 → S4StereographicMetric.E4 → Quaternion ℝ)
            (w₀ : ℕ → S4StereographicMetric.E4 → Quaternion ℝ),
          let normal := fun x : S4StereographicMetric.E4 => (WithLp.ofLp (split x)).2
          let Z := {x : S4StereographicMetric.E4 | normal x = 0}
          let C := fun i n z => B i z + D₁ i n z
          let A := fun n i => C i n
          let d₀ := fun (i : Fin 4) (v : S4StereographicMetric.E4 → Quaternion ℝ)
            (x : S4StereographicMetric.E4) =>
              fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
          let D := fun (C E : Fin 4 → S4StereographicMetric.E4 → Quaternion ℝ)
            (i : Fin 4) (v : S4StereographicMetric.E4 → Quaternion ℝ) x =>
              d₀ i v x + E i x * v x - v x * C i x
          let J := fun (z : Fin 4 → Fin 4 → S4StereographicMetric.E4 → Quaternion ℝ)
            (C : Fin 4 → S4StereographicMetric.E4 → Quaternion ℝ)
            (x : S4StereographicMetric.E4) (i j : Fin 4) =>
              z i j x - z j i x + C i x * C j x - C j x * C i x
          let E₀ := fun (W : Set S4StereographicMetric.E4) n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict W)).toReal
          let g₀ := fun (i j : Fin 4) (x : S4StereographicMetric.E4) => ρ x * (G x)⁻¹ j i
          let V := U \ Z
          let μ := volume.restrict V
          IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ball ∧ 0 < R₀ ∧
          Metric.closedBall x₀ R₀ ⊆ {x : S4StereographicMetric.E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
          |ε| = 1 ∧
          ContDiffOn ℝ ∞ G U ∧ (∀ x ∈ U, (G x).PosDef) ∧
          ContDiffOn ℝ ∞ ρ U ∧ (∀ i, ContDiffOn ℝ ∞ (B i) U) ∧
          G x₀ = 1 ∧ ρ x₀ = 1 ∧
          (∀ x ∈ U, ∀ i j, J (fun i j => d₀ i (B j)) B x i j = 0) ∧
          (∀ j, StrongReadAt 3 x₀ (C j)) ∧
          (∀ i, StrongReadAt 3 x₀ (fun n z => (((d (s n) + 1 : ℕ) : ℝ) ^ 2) • D₁ i n z)) ∧
          (∀ n,
                (∀ i, MemLp (r' n i) 2 (volume.restrict U)) ∧
                (∀ O : Set S4StereographicMetric.E4, IsOpen O → IsCompact (closure O) → closure O ⊆ V →
                  ∀ i j, MemLp (a n i j) 2 (volume.restrict O) ∧
                    weakSixLocalDirection O (A n j) (a n i j) i) ∧
                (∀ᵐ x ∂μ, ∀ k : Fin 3,
                  J (a n) (A n) x (pairFirst (firstPairs k)) (pairSecond (firstPairs k)) +
                    ε • (∑ q : Fin 6, physicalHodgeCoefficient (G x) (firstPairs k) q •
                      J (a n) (A n) x (pairFirst q) (pairSecond q)) = 0) ∧
                (∀ i, ContinuousOn (A n i) V) ∧
                MemLp (w₀ n) 2 μ ∧
                (∀ φ : S4StereographicMetric.E4 → Quaternion ℝ,
                  ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
                  (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂μ) +
                    (∫ x, ⟪w₀ n x, D (A n) B i φ x⟫_ℝ ∂μ) = 0) ∧
                  (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' n i x, D (A n) B j φ x⟫_ℝ ∂μ) = 0)) ∧
            (∀ x ∈ U, 0 < ρ x) ∧
            (∀ n i, ContinuousOn (C i n) U) ∧
            (∀ n i z, z ∈ U → (B i z).re = 0 ∧ (C i n z).re = 0) ∧
          Tendsto (E₀ U) atTop (𝓝 0) ∧
          Tendsto (fun n => |(((d (s n) + 1 : ℕ) : ℝ) ^ 2)| * E₀ U n) atTop (𝓝 0) ∧
          let j := fun n => t₀ (s n)
          ∃ (W : Set S4StereographicMetric.E4) (π₀ : ℕ → S4StereographicMetric.E4 → ℝ × EndBase Knot e) (frame : S4StereographicMetric.E4 → Quat ≃ₗᵢ[ℝ] Quat),
            let χ := fun n => enc ∘ π₀ n
            IsOpen W ∧ W ⊆ U ∧ V ⊆ W ∧
            (∀ n, ∀ z ∈ W, ContDiffAt ℝ 1 (χ n) z ∧
              (fderiv ℝ (χ n) z).IsInvertible) ∧
            (∀ u : Quat, ContinuousOn (fun z => frame z u) W) ∧
            (∀ n, MapsTo (π₀ n) W (Ioo ((j n : ℝ) - 1) ((j n : ℝ) + 2) ×ˢ univ)) ∧
            (∀ z ∈ W, frame z 1 = 1) ∧
            (∀ ρ : ℝ, 0 < ρ → ∃ H : Set Y₀, IsOpen H ∧ p ∈ H ∧
              ∀ x : X₀, ι x ∈ H →
                ∃ z ∈ Metric.closedBall x₀ ρ, z ∈ W ∧
                  ∀ n, (x.1.val + ((j n - 3 : ℕ) : ℝ), x.2) = π₀ n z) ∧
            (∀ n, ∀ᵐ z ∂volume.restrict W, w₀ n z = frame z (raw (s n) (χ n z))) := the_actual_last_sign_chart_uses_the_single_bounded_table.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualLastSignChartUsesTheSingleBoundedTable
