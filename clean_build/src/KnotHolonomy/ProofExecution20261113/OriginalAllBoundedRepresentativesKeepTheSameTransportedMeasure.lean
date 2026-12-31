import KnotHolonomy.ProofExecution20261113.OriginalEveryRelativeNeighborhoodSuppliesTheSignedMovingWindowTest
import KnotHolonomy.ProofExecution20261113.OriginalTheEntireNeighborhoodAndItsTransportedMeasureUseOnePairedTable
import KnotHolonomy.ProofExecution20261113.OriginalOneBoundedRepresentativeRetainsEveryMovingTestForEachChosenTable

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 1510000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

open Set Filter MeasureTheory Function Bundle Manifold
open scoped _root_.Topology EuclideanSpace Manifold BigOperators ContDiff InnerProductSpace Classical Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections GaugeGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndMapDerivative
open Pro002Resume.OriginalEndJointNativeDirections
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open CovariantSobolev CobordismPerturbations
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalASDRegularSourcePRO002NativeEndJointNorm
open Pro002Resume.OriginalEndJointRankOneCoefficients
open scoped ENNReal
open OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint (SameFullPhysicalInput)
local notation "E4" => AffineSpace4
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck)
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalTheFourEndRowsMeasureExactlyTheSameZeroSlotDifference
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (Gram)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts (StrongReadAt)
open scoped NNReal
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open OriginalASDSelectedSourceUsesItsActualFrames (ActualSourceFrameReads)
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)
local notation "Quat" => Quaternion ℝ
local notation "ℍᵣ" => Quaternion ℝ
open OriginalEveryRelativeNeighborhoodSuppliesTheSignedMovingWindowTest
open OriginalTheEntireNeighborhoodAndItsTransportedMeasureUseOnePairedTable
open OriginalOneBoundedRepresentativeRetainsEveryMovingTestForEachChosenTable
open private bounds_from_paired_windows from
  KnotHolonomy.ProofExecution20261113.OriginalOneBoundedRepresentativeRetainsEveryMovingTestForEachChosenTable

namespace KnotHolonomy.ProofExecution20261113.OriginalAllBoundedRepresentativesKeepTheSameTransportedMeasure

universe u

theorem all_bounded_representatives_keep_the_same_transported_measure :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    let P := NativeP S
    let Bundle₀ := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let H := ASDAdjoint.CovariantTensor Bundle₀ 1
    let Phys := fun (x : S.Configuration) (h : H) =>
      ASDDomains.PhysicalRealization Bundle₀ J S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x h
    let G := S.completion
    let I := P ⊕ Completion.Surface disk
    let chartAt := fun s => (S.atlas.charts s).chart
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let ctr := fun i : I => Sum.elim (fun a : P => extChartAt (𝓡 4) a a)
      (fun s => (chartAt s).chart.symm (Completion.surfaceMap disk s)) i
    let trivAt := fun a : P => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
    let valid := fun i : I => Sum.elim
      (fun a : P => (extChartAt (𝓡 4) a).target ∩
        ((extChartAt (𝓡 4) a).symm ⁻¹' (trivAt a).baseSet))
      (fun s => ASDGeometry.uniformizingSource G ν (chartAt s)) i
    let Amb := Completion.Ambient disk
    let X := Model 4
    ∀ hG : S.GeometryConditions, S.BoundaryIsFlat → 1 < ν →
    ∀ (e : Bool) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
      (∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    let Y := EndBase K e
    ∃ Good : H → ℝ → ℝ → ℝ → (ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) → Prop,
     (letI : ∀ q : P, NormedAddCommGroup (Bundle₀.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.normedFiber Bundle₀ q
      letI : ∀ q : P, InnerProductSpace ℂ (Bundle₀.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.hermitianFiber Bundle₀ q
      letI : ∀ q : P, NormedSpace ℝ (Bundle₀.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.realNormedFiber Bundle₀ q
      letI : ∀ q : P, IsScalarTower ℝ ℂ (Bundle₀.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.scalarTower Bundle₀ q
      letI : ∀ q : P, FiniteDimensional ℂ (Bundle₀.Fiber q) :=
        fun q => ASDAdjoint.fiberFiniteDimensional Bundle₀ q
      letI : ∀ q : P, CompleteSpace (Bundle₀.Fiber q) :=
        fun q => ASDAdjoint.fiberCompleteSpace Bundle₀ q
      letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber Bundle₀ q) :=
        fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
      letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber Bundle₀ q) :=
        fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
      letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber Bundle₀ q) :=
        fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
      ∀ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e),
      (∀ e, ActualUncutEndRead S e (c e)) →
      ∀ θ : NativeP S → ℝ × EndBase K e,
      (∀ x, θ (c e x).val = endTimeProduct K e x) →
      ∀ (α : CobordismPerturbations.ConnectionCore S)
        (A : ASDConfiguration.SmoothSU2Connection Bundle₀) (F₀ : ASDClosedGraph.TwoForm Bundle₀),
      A.val.val = CobordismPerturbations.coreConnection S α →
      ASDClosedGraph.CurvatureRepresents Bundle₀ A.val.val F₀ →
      let d := fun q : P => ‖readOriginalFullCurvature S F₀ q‖ ^ 2 / (2 : ℝ)
      Integrable d S.measure →
      let rows := fun e (s : ℝ) =>
        ∫ y, d (c e (endTimeCylinder K e (s, y))).val ∂endBaseVolume K ν e
      let cost := fun s => rows false s + rows true s
      let μ := endBaseVolume K ν e
      let U := α.val.val
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U →
      ∀ (a b : ℝ) (ha : 2 < a) (hab : a < b),
      ∀ R₁ : CobordismPerturbations.EndRestrictionOutput S
        (CobordismPerturbations.coreConnection S α),
      ∀ (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e))
        (g₀ : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge (ASDGeometry.endKnot (K := K) e)),
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g₀ (S.boundary e) = A₀.val →
      let hb₁ : 1 < b := lt_trans (by norm_num : (1 : ℝ) < 2) (ha.trans hab)
      let rows := fun y : Y =>
        formRows ν (R₁.connection e ⟨b, zero_lt_one.trans hb₁⟩ hb₁) y - formRows ν A₀.val y
      MemLp rows 2 μ →
      let Z (T : ASDAdjoint.CovariantTensor Bundle₀ 1) (q : P) :=
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber Bundle₀)
          (p := 1) ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (T q)
      ∀ (x : S.Configuration) (T : ASDAdjoint.CovariantTensor Bundle₀ 1),
        ((fun q => x.val 0 q) =ᵐ[S.measure] Z T) →
      ∀ (y : S.Configuration),
        ((fun q => y.val 0 q) =ᵐ[S.measure] Z U) →
      ∀ (s N c' : ℝ), a ≤ s → b ∈ Ioc s (s + 1) → s ≤ N → 0 ≤ c' →
      IntegrableOn cost (Ioc a (N + 1)) →
      (∀ᵐ t ∂volume.restrict (Ioc a (N + 1)), 0 ≤ cost t) →
      (∫ y, ‖rows y‖ ^ 2 ∂μ) ≤ (2 * c') ^ 2 * (∫ t in Ioc s (s + 1), cost t) →
      let wt := fun t : ℝ => 1 + t - a
      let m := ∫ t in Ioc a (N + 1), (wt t) ^ 3 * cost t
        ∀ (η₀ δ₀ K₀ : ℝ), 0 ≤ η₀ → 0 ≤ δ₀ → 0 ≤ K₀ →
        (N + 2) ^ 4 * δ₀ ≤ η₀ → m ≤ η₀ → dist y x ≤ K₀ * δ₀ → δ₀ ≤ 1 →
        ∃ v : ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ), Good T a b ((2 + 4 * (2 * c') ^ 2 + K₀ ^ 2) * η₀) v) ∧
    (∀ (T : H) (a b err : ℝ) (v : ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)), Good T a b err v →
      let m₀ := ((volume : Measure ℝ).restrict (Icc a b)).prod (endBaseVolume K ν e)
      0 ≤ err ∧ MemLp (fun p => (v p).2) 2 m₀ ∧
      (∫ p, (1 + p.1 - a) * ‖(v p).2‖ ^ 2 ∂m₀) ≤ 25 * err) ∧
    (∀ (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
      let j := fun x : NativeEndCylinder K e => (c x).val
      let dEnd := endTimeProduct K e
      let Uend := nativeEndRegion S.completion e
      ∃ θ : NativeP S → ℝ × EndBase K e,
        Measurable θ ∧ (∀ x, θ (j x) = dEnd x) ∧
        IsOpen Uend ∧ ContinuousOn θ Uend ∧
      let m := ASDGeometry.openEndMap (d := disk) e
      let X₀ := ↥(Set.Icc (3 : ℝ) 4) × EndBase K e
      let Y₀ := ↥(Set.Icc (3 : ℝ) 4) × UnitS3
      let ι := fun x : X₀ => ((x.1, x.2.val) : Y₀)
      let Fend : Y₀ → Amb := fun y =>
        m (y.2, ⟨y.1.val, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) y.1.property.1⟩)
      let _u : X₀ → P := fun x =>
        (c (x.2, ⟨x.1.val, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) x.1.property.1⟩)).val
      ∀ p : Y₀, p ∈ closure (Set.range ι) →
        actualCompletedHeight disk (Fend p) ∈ Set.Icc (3 : ℝ) 4 ∧
        Fend p ∈ Set.range m ∧
        ∀ i : I, base i = Fend p →
        ∀ (L : X ≃L[ℝ] X) (t R : ℝ) (α : X ≃ₜ X),
          (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) →
          0 < R →
          Metric.closedBall (ctr i) R ⊆ valid i →
          0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
          α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
          let charts := fun s => S.atlas.charts s
          let coord := fun a : P => extChartAt (𝓡 4) a
          let c₀ := ctr i
          let Ω := Metric.ball c₀ R
          let _Wphys : Set P := Sum.elim
            (fun a : P => (coord a).source ∩ ((coord a) ⁻¹' Ω))
            (fun s => {p : P | p.val ∈ (charts s).chart.chart.target ∧
              dist ((charts s).chart.chart.symm p.val) c₀ < R}) i
          let D := Sum.elim (fun a : P => (coord a).target)
            (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) i
          let _d := Sum.elim (fun a : P => AdjointCoordinateDensity.density G S.metricData.metric a)
            (fun s => actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
              (S.metricData.normalConnections s)) i

          let ord := fun j : P ⊕ Completion.Surface disk => Sum.elim (fun _ => 1) (fun _ => ν) j
          let above := fun (j : P ⊕ Completion.Surface disk) (z : Model 4) (q : P) =>
            Sum.elim (fun a : P => (coord a).symm z = q)
              (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
                ASDAdjoint.coverPoint ν (charts s).chart ⟨z, hz⟩ = q) j
          (∀ k z, α (integerDeck (ord i) k z) = c₀ + integerDeck (ord i) k (α z - c₀)) →
          let mid := {p : P |
            (p.val ∈ Set.range (ASDGeometry.openEndMap (d := disk) e) ∧
              1 < actualCompletedHeight disk p.val) ∧
            5 / 2 < actualCompletedHeight disk p.val ∧
            actualCompletedHeight disk p.val < 129 / 32}
          (∀ z ∈ Metric.closedBall (0 : Model 4) 1, ∀ p, above i (α z) p → p ∈ mid) →
          ∀ T : Set (Model 4), IsOpen T → 0 ∈ T → T ⊆ Metric.closedBall 0 (1 / 4) →
          t < 1 →
        let F := ℝ × Model 3
        let st := fun y : Y =>
          stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
        let eᵢ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
        ∀ (y : ℕ → S.Configuration) (Fraw : ℕ → ASDClosedGraph.TwoForm S.bundle)
          (sgn : ℝ) (g : E4 → Matrix (Fin 4) (Fin 4) ℝ)
          (A : ℕ → Fin 4 → E4 → ASDAdjoint.AdjointModel)
          (D₀ : ℕ → Fin 4 → Fin 4 → E4 → ASDAdjoint.AdjointModel),
        SameFullPhysicalInput S y Fraw hG i R sgn g A D₀ →
          let P₀ := Matrix.of (fun i j : Fin 4 => (L (eᵢ j)) i)
          let Glocal := fun z => P₀ᵀ * (g (α z) * P₀)
          Glocal 0 = 1 → ContDiffOn ℝ ∞ Glocal T → (∀ z ∈ T, (Glocal z).PosDef) →
              SameOriginalChartRows S y i R A →
          let Z₀ := {z : Model 4 | ASDGeometry.normalProjection z = 0}
          ∃ density : E4 → ℝ, density 0 = 1 ∧
            ContDiffOn ℝ ∞ density T ∧ (∀ z ∈ T, 0 < density z) ∧
            ∃ C : ℝ≥0∞, C ≠ (⊤ : ℝ≥0∞) ∧
                ∃ split : X ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ),
                  let Z := {z : X | (WithLp.ofLp (split z)).2 = 0}
                  Z = Z₀ ∧ volume Z = 0 ∧
                  ∃ ρ : ℝ, 0 < ρ ∧
                    let U := Metric.ball (0 : X) ρ
                    let V := U \ Z
                    let W := U ∩ α ⁻¹' D
                    U ⊆ T ∧
                    IsOpen V ∧ IsOpen W ∧ V ⊆ W ∧ W ⊆ U ∧
                    volume.restrict V = volume.restrict U ∧
                    ∀ t₀ : ℕ → ℕ, (∀ n, 3 ≤ t₀ n) →
                    let a := fun n => (t₀ n : ℝ) - 1
                    let b := fun n => (t₀ n : ℝ) + 2
              let s := fun n => ((t₀ n - 3 : ℕ) : ℝ)
              ∀ f : ℕ → P → P,
              (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) Uend) →
              (∀ n (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
                ∀ hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk),
                  (f n (ASDGeometry.endPoint S.completion e z hz)).val =
                    ASDGeometry.openEndMap (d := disk) e
                      (originalCylinderTimeShift (s n) (Nat.cast_nonneg _) z)) →
              ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2),
                (∀ q : Quaternion ℝ,
                  ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
                  ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
                  ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
              ∀ F₀ : ℕ → Fin 4 → E4 → ASDAdjoint.AdjointModel,
                (∀ n, ∀ᵐ z ∂(volume.restrict (Metric.closedBall 0 (1 / 4))), ∀ j,
                  F₀ n j z = t • ∑ k : Fin 4, (L (eᵢ j)).ofLp k • A n k (α z)) →
              let band := {p : P | p ∈ Uend ∧ 5 / 2 < actualCompletedHeight disk p.val ∧
                actualCompletedHeight disk p.val < 129 / 32}
              ∀ B A₁ : ℕ → H, (∀ n, Phys (y n) (B n)) →
                (∀ n, ∀ p ∈ band, B n p =
                  originalActualAdjointTensorPullback S.bundle S.adjoint e (f n) (A₁ n) p) →
                let Aq := fun n j z => ψ (ASDAdjoint.modelMatrix (F₀ n j z))
                (∀ n i, ContinuousOn (Aq n i) T) →
                let dir := fun (j : Fin 4) (f : E4 → Quaternion ℝ) z => fderiv ℝ f z (eᵢ j)
                ∃ (Bc : Fin 4 → E4 → Quaternion ℝ)
                  (frame : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
                  (π₀ : ℕ → E4 → ℝ × Y),
                  let χ := fun (n : ℕ) (z : E4) => ((π₀ n z).1, st (π₀ n z).2)
                  (∀ j, ContDiffOn ℝ ∞ (Bc j) T ∧ ∀ z, (Bc j z).re = 0) ∧
                  (∀ z ∈ T, ∀ j k,
                    dir j (Bc k) z - dir k (Bc j) z + Bc j z * Bc k z - Bc k z * Bc j z = 0) ∧
                  (∀ n, ∀ z ∈ W, ∀ J : E4 ≃L[ℝ] F,
                    ContDiffAt ℝ 1 (J.symm ∘ χ n) z ∧
                      (fderiv ℝ (J.symm ∘ χ n) z).IsInvertible) ∧
                  (∀ x : Quaternion ℝ, ContinuousOn (fun z => frame z x) W) ∧
                  (∀ n, MapsTo (π₀ n) W (Ioo (a n) (b n) ×ˢ univ)) ∧
                  (∀ n, Measurable (π₀ n) ∧
                    Measure.map (π₀ n) (volume.restrict W) ≤
                      C • (((volume : Measure ℝ).restrict (Icc (a n) (b n))).prod (endBaseVolume K ν e))) ∧
                    (∀ z ∈ W, frame z 1 = 1) ∧
                    (∀ δ : ℝ, 0 < δ → ∃ H : Set Y₀, IsOpen H ∧ p ∈ H ∧
                      ∀ x : X₀, ι x ∈ H →
                        ∃ z ∈ Metric.closedBall (0 : E4) δ, z ∈ W ∧
                          ∀ n, π₀ n z = (x.1.val + s n, x.2)) ∧
                  (∃ M : E4 → Matrix (Fin 4) (Fin 4) ℝ,
                    (∀ z ∈ W, ∀ j, ∑ k, (M z k j) ^ 2 ≤ (2 : ℝ) ^ 2) ∧
                    (∀ z ∈ W, (M z)ᵀ * M z = t ^ 2 • Glocal z) ∧
                    letI : ∀ q : P, NormedAddCommGroup (Bundle₀.Fiber q) :=
                      fun q => ASDSectors.FramedSU2Bundle.normedFiber Bundle₀ q
                    letI : ∀ q : P, InnerProductSpace ℂ (Bundle₀.Fiber q) :=
                      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber Bundle₀ q
                    letI : ∀ q : P, NormedSpace ℝ (Bundle₀.Fiber q) :=
                      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber Bundle₀ q
                    letI : ∀ q : P, IsScalarTower ℝ ℂ (Bundle₀.Fiber q) :=
                      fun q => ASDSectors.FramedSU2Bundle.scalarTower Bundle₀ q
                    letI : ∀ q : P, FiniteDimensional ℂ (Bundle₀.Fiber q) :=
                      fun q => ASDAdjoint.fiberFiniteDimensional Bundle₀ q
                    letI : ∀ q : P, CompleteSpace (Bundle₀.Fiber q) :=
                      fun q => ASDAdjoint.fiberCompleteSpace Bundle₀ q
                    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber Bundle₀ q) :=
                      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
                    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber Bundle₀ q) :=
                      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
                    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber Bundle₀ q) :=
                      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
                    let toQ := ψ.comp SU2HilbertTrace.toMatrix
                    let pos (t : ℝ) : Completion.PositiveTime :=
                      ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
                    let row (T : ASDAdjoint.CovariantTensor Bundle₀ 1) (p : ℝ × Y) :=
                      actualEndRankOneCoefficients Bundle₀ e (ν : ℝ) 1 T (p.2, pos p.1)
                    let Xend (T : ASDAdjoint.CovariantTensor Bundle₀ 1) (p : ℝ × Y) :
                        PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
                      WithLp.toLp 2 (fun i : Fin 4 => toQ (row T p i))
                    (∀ᵐ z ∂volume.restrict W, ∀ n j,
                      Aq n j z - Bc j z =
                        ∑ k, M z k j • frame z (Xend (A₁ n) (π₀ n z) k))) ∧
                  ∀ (n : ℕ) (a₀ b₀ err : ℝ) (v : ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)),
                    Good (A₁ n) a₀ b₀ err v → a₀ ≤ a n → b n ≤ b₀ →
                    let τ := volume.restrict V
                    let m₀ := ((volume : Measure ℝ).restrict (Icc a₀ b₀)).prod (endBaseVolume K ν e)
                    let Z₁ := Lp ℍᵣ 2 τ
                    (∃ W₁ b' : Z₁, ∃ R : Fin 4 → Z₁,
                    (∀ i, MemLp (⇑(R i)) 2 τ) ∧ MemLp (⇑W₁) 2 τ ∧
                    (⇑W₁ =ᵐ[τ] fun u => frame u ((v (π₀ n u)).1)) ∧
                    (∀ᵐ z ∂τ, ‖b' z‖ = 1) ∧
                    ‖W₁ - b'‖ ^ 2 ≤ C.toReal * (125 * err) ∧
                    (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) ≤
                      16 * (2 : ℝ) * C.toReal ^ (1 / 2 : ℝ) * Real.sqrt (25 * err) ∧
                    (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) = (∑ i, ‖R i‖) ∧
                    (∑ i, ‖R i‖) ≤ 16 * (2 : ℝ) * C.toReal ^ (1 / 2 : ℝ) *
                      Real.sqrt (∫ p in {p : ℝ × Y | |p.1 - (t₀ n : ℝ)| ≤ 2}, ‖(v p).2‖ ^ 2 ∂m₀) ∧
                    ((∀ᵐ z ∂τ, b₀ - 6 ≤ (π₀ n z).1) →
                      (1 + b₀ - a₀) * ‖W₁ - b'‖ ^ 2 ≤ C.toReal * (216 * Real.exp 6 * err)) ∧
                    (∀ n₂ N₂ : ℕ, a₀ ≤ (n₂ : ℝ) → n₂ + (n₂ + 1) + 12 + (n₂ + 1) ^ 6 ≤ N₂ →
                      (N₂ : ℝ) - 1 < b₀ → N₂ - (n₂ + 1) - 3 ≤ t₀ n → t₀ n < N₂ - 3 →
                      let L : ℝ := ↑(n₂ + 1 : ℕ)
                      L * (∑ i, ‖(L ^ 2) • R i‖) ≤ 16 * (2 : ℝ) * C.toReal ^ (1 / 2 : ℝ) *
                        Real.sqrt (25 * err)) ∧
                    ∀ φ : E4 → ℍᵣ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
                    let u := fun i z => fderiv ℝ φ z (eᵢ i) + Bc i z * φ z - φ z * Aq n i z
                    let g₁ := fun i j z => density z * (Glocal z)⁻¹ j i
                    (∀ i, MemLp (u i) 2 τ) ∧
                    (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪W₁ x, u i x⟫_ℝ ∂τ) = 0) ∧
                    Integrable (fun z => ∑ i, ∑ j, g₁ i j z * ⟪R i z, u j z⟫_ℝ) τ ∧
                    (∫ z, ∑ i, ∑ j, g₁ i j z * ⟪R i z, u j z⟫_ℝ ∂τ) = 0)) ∧
    ∀ (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
    letI := G.ambientSecondCountable
    let μ := S.measure
    let k := S.order - 1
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
    let TF := ASDClosedGraph.TwoForm Bundle₀
    let plus := ASDClosedGraph.selfDualPart Bundle₀ S.metricData.metric
    ActualFlatNormalConvention S → ActualSourceFrameReads S → Measured S → 0 < k →
    ∀ (a : ℕ → S.Configuration) (Rseq : ℕ → TF) (v : ℕ → Lp ActualReadVector 2 μ)
      (Cbound : ℝ),
      (∀ n, sameNativeWeakCurvature S (a n) (Rseq n) ∧
        ((fun p => v n p) =ᵐ[μ] readOriginalFullCurvature S (Rseq n)) ∧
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
    ∀ (J₀ : E4 ≃L[ℝ] (ℝ × Model 3)) (N : ℕ → ℕ) (R : ℕ)
      (b err : ℕ × ℕ → ℝ) (vrow : ℕ × ℕ → ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)),
      (∀ u n : ℕ, R ≤ u → u ≤ n →
        (N n : ℝ) - 1 < b (u, n) ∧ Good (A n) (u : ℝ) (b (u, n)) (err (u, n)) (vrow (u, n))) →
      (∀ u n : ℕ → ℕ, Tendsto u atTop atTop → (∀ k, u k ≤ n k) →
        Tendsto (fun k => err (u k, n k)) atTop (𝓝 0)) →
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let P₀ := ℝ × Y
    let enc := fun p : P₀ => J₀.symm (p.1, σ p.2)
    ∃ raw g : (ℕ × ℕ) → E4 → Quat,
      (∀ i p, raw i (enc p) = (vrow i p).1) ∧
      (∀ n : ℕ × ℕ,
        (∀ U : Set E4, IsOpen U → ∀ f : E4 → Quat, ContinuousOn f U →
          (f =ᵐ[volume.restrict U] raw n) → EqOn (g n) f U) ∧
        ∀ (U : Set E4) (χ : E4 → E4) (A : E4 → Quat ≃ₗᵢ[ℝ] Quat)
          (F Y : E4 → Quat), IsOpen U →
          (∀ z ∈ U, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
          (∀ u : Quat, ContinuousOn (fun z => A z u) U) →
          ContinuousOn F U → ContinuousOn Y U →
          (∀ z ∈ U, ‖Y z‖ = 1) →
          (∀ᵐ z ∂volume.restrict U,
            F z = A z (raw n (χ z)) * (Y z)⁻¹) →
          ContinuousOn (g n ∘ χ) U ∧
          ContinuousOn (g n) (χ '' U) ∧
          (g n =ᵐ[volume.restrict (χ '' U)] raw n) ∧
          ∀ z ∈ U,
            A z (g n (χ z)) = F z * Y z ∧
            ‖g n (χ z)‖ = ‖F z‖ ∧
            (F z ≠ 0 →
              (‖F z‖⁻¹ • F z) * Y z =
                ‖A z (g n (χ z))‖⁻¹ • A z (g n (χ z)))) ∧
    let X := ↥(Set.Icc (3 : ℝ) 4) × Y
    let read := fun (j : ℕ) (x : X) => (x.1.val + ((j - 3 : ℕ) : ℝ), x.2)
    let good := fun (a n j : ℕ) (x : X) =>
      1 / 2 ≤ ‖g (a, n) (enc (read j x))‖ ∧ ‖g (a, n) (enc (read j x))‖ ≤ 2
    (∃ a₀ : ℕ, 3 ≤ a₀ ∧ ∀ a ≥ a₀, ∀ n ≥ a, ∀ j : ℕ, a + 1 ≤ j → j + 3 ≤ N n →
      (∀ x : X, good a n j x) ∧
      ∀ t : ℝ, (j : ℝ) ≤ t → t ≤ (j : ℝ) + 1 → ∀ y : Y,
        1 / 2 ≤ ‖g (a, n) (enc (t, y))‖ ∧ ‖g (a, n) (enc (t, y))‖ ≤ 2) ∧
    ∀ u n j : ℕ → ℕ, Tendsto j atTop atTop →
      (∀ᶠ k in atTop, R ≤ u k ∧ u k ≤ n k ∧ u k + 1 ≤ j k ∧ j k + 3 ≤ N (n k)) →
      ∀ x₀ : ℕ → X,
      let idx := fun k => (u k, n k)
      let t₀ := j
      let a := fun k => (t₀ k : ℝ) - 1
      let b₁ := fun k => (t₀ k : ℝ) + 2
      let s := fun k => ((t₀ k - 3 : ℕ) : ℝ)
      let a₀ := fun k => (u k : ℝ)
      let b₀ := b ∘ idx
      let v := vrow ∘ idx
      ∃ s' : ℕ → ℕ, StrictMono s' ∧
      ∃ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
        let normal := fun x : E4 => (WithLp.ofLp (split x)).2
        let Z := {x : E4 | normal x = 0}
        ∃ (U T : Set E4), IsOpen U ∧ (0 : E4) ∈ U ∧ U ⊆ T ∧ T ⊆ Ball ∧
        ∃ R₀ : ℝ, 0 < R₀ ∧
        Metric.closedBall (0 : E4) R₀ ⊆
          {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
        ∃ ε : ℝ, |ε| = 1 ∧
        ∃ (H : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quaternion ℝ),
          ContDiffOn ℝ ∞ H T ∧ (∀ x ∈ T, (H x).PosDef) ∧
          ContDiffOn ℝ ∞ ρ T ∧ (∀ x ∈ T, 0 < ρ x) ∧
          (∀ i, ContDiffOn ℝ ∞ (B i) T) ∧ (∀ i z, z ∈ T → (B i z).re = 0) ∧
          H 0 = 1 ∧ ρ 0 = 1 ∧
          let d := fun (i : Fin 4) (v : E4 → Quaternion ℝ) (x : E4) =>
            fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
          let D := fun (A : Fin 4 → E4 → Quaternion ℝ)
            (i : Fin 4) (v : E4 → Quaternion ℝ) x =>
              d i v x + B i x * v x - v x * A i x
          (∀ x ∈ T, ∀ i j,
            d i (B j) x - d j (B i) x + B i x * B j x - B j x * B i x = 0) ∧
          ∃ (C : Fin 4 → ℕ → E4 → Quaternion ℝ)
            (Aq : ℕ → Fin 4 → E4 → Quaternion ℝ) (Yg : ℕ → E4 → Quaternion ℝ),
          (∀ j, StrongReadAt 3 0 (C j)) ∧
          (∀ n j, ContinuousOn (Aq n j) T ∧ ContinuousOn (C j n) T ∧
            ∀ z ∈ T, (C j n z).re = 0) ∧
          (∀ n, ContDiffOn ℝ 1 (Yg n) T ∧ ∀ z ∈ T,
            ‖Yg n z‖ = 1 ∧ ∀ j, d j (Yg n) z + C j n z * Yg n z = Yg n z * Aq n j z) ∧
          (∀ n, ∃ a : Fin 4 → Fin 4 → E4 → Quaternion ℝ,
            let R := fun z i j =>
              a i j z - a j i z + Aq n i z * Aq n j z - Aq n j z * Aq n i z
            (∀ O : Set E4, IsOpen O → O ⊆ T →
              ∀ i j, MemLp (a i j) 2 (volume.restrict O) ∧
                weakSixLocalDirection O (Aq n j) (a i j) i) ∧
            (∀ᵐ z ∂(volume.restrict T), ∀ p : Fin 6,
              R z (pairFirst p) (pairSecond p) +
                ε • (∑ q : Fin 6, physicalHodgeCoefficient (H z) p q •
                  R z (pairFirst q) (pairSecond q)) = 0)) ∧
          let V := U \ Z
          let μ := (volume : Measure E4).restrict V
          μ = volume.restrict U ∧
          ∃ (W : Set E4) (π₁ : ℕ → E4 → ℝ × EndBase K e) (frame : E4 → Quat ≃ₗᵢ[ℝ] Quat),
            IsOpen W ∧ V ⊆ W ∧ W ⊆ U ∧
            (∀ n, ∀ z ∈ W, ContDiffAt ℝ 1 (enc ∘ π₁ n) z ∧
              (fderiv ℝ (enc ∘ π₁ n) z).IsInvertible) ∧
            (∀ u : Quat, ContinuousOn (fun z => frame z u) W) ∧
            (∃ z : ℕ → E4, Tendsto z atTop (𝓝 0) ∧
              ∀ᶠ n in atTop, z n ∈ W ∧
                ((x₀ (s' n)).1.val + s (s' n), (x₀ (s' n)).2) = π₁ n (z n)) ∧
            ∃ c : ℝ≥0∞, c ≠ (⊤ : ℝ≥0∞) ∧
            (∀ n, MapsTo (π₁ n) V (Ioo (a (s' n)) (b₁ (s' n)) ×ˢ univ)) ∧
            let E := err ∘ idx ∘ s'
            ∀ n, ∃ W₁ b' : Lp Quat 2 μ, ∃ R : Fin 4 → Lp Quat 2 μ,
              (⇑W₁ =ᵐ[μ] fun z => frame z (v (s' n) (π₁ n z)).1) ∧
              (∀ᵐ z ∂μ, ‖b' z‖ = 1) ∧
              ‖W₁ - b'‖ ^ 2 ≤ c.toReal * (125 * E n) ∧
              (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) ≤
                16 * 2 * c.toReal ^ (1 / 2 : ℝ) * Real.sqrt (25 * E n) ∧
              let m₀ := ((volume : Measure ℝ).restrict (Icc (a₀ (s' n)) (b₀ (s' n)))).prod
                (endBaseVolume K ν e)
              (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) = (∑ i, ‖R i‖) ∧
              (∑ i, ‖R i‖) ≤ 16 * (2 : ℝ) * c.toReal ^ (1 / 2 : ℝ) *
                Real.sqrt (∫ p in {p : ℝ × Y | |p.1 - (t₀ (s' n) : ℝ)| ≤ 2}, ‖(v (s' n) p).2‖ ^ 2 ∂m₀) ∧
              ((∀ᵐ z ∂μ, b₀ (s' n) - 6 ≤ (π₁ n z).1) →
                (1 + b₀ (s' n) - a₀ (s' n)) * ‖W₁ - b'‖ ^ 2 ≤ c.toReal * (216 * Real.exp 6 * E n)) ∧
              (∀ n₂ N₂ : ℕ, a₀ (s' n) ≤ (n₂ : ℝ) → n₂ + (n₂ + 1) + 12 + (n₂ + 1) ^ 6 ≤ N₂ →
                (N₂ : ℝ) - 1 < b₀ (s' n) → N₂ - (n₂ + 1) - 3 ≤ t₀ (s' n) → t₀ (s' n) < N₂ - 3 →
                let L : ℝ := ↑(n₂ + 1 : ℕ)
                L * (∑ i, ‖(L ^ 2) • R i‖) ≤ 16 * (2 : ℝ) * c.toReal ^ (1 / 2 : ℝ) *
                  Real.sqrt (25 * E n)) ∧
              ∀ φ : E4 → Quat, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
              (∀ i, MemLp (D (Aq n) i φ) 2 μ) ∧
              (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂μ) +
                (∫ x, ⟪W₁ x, D (Aq n) i φ x⟫_ℝ ∂μ) = 0) ∧
              Integrable (fun x => ∑ i, ∑ j, (ρ x * (H x)⁻¹ j i) *
                ⟪R i x, D (Aq n) j φ x⟫_ℝ) μ ∧
              (∫ x, ∑ i, ∑ j, (ρ x * (H x)⁻¹ j i) *
                ⟪R i x, D (Aq n) j φ x⟫_ℝ ∂μ) = 0 := by
  intro K disk ν omega S
  letI := S.completion.ambientT2
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro P Bundle₀ J
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro H Phys G I chartAt base ctr trivAt valid Amb X hG hflat hν e ψ hψ Y
  obtain ⟨Good, hsupply, hcost, hchoose⟩ :=
    the_entire_neighborhood_and_its_transported_measure_use_one_paired_table
      S hG hflat hν e ψ hψ
  refine ⟨Good, hsupply, hcost, hchoose, bounds_from_paired_windows S hG hflat hν e ψ hψ Good
    (every_relative_neighborhood_supplies_the_signed_moving_window_test
      S hG hflat hν e ψ hψ Good ?_)⟩
  intro c hc j dEnd Uend
  obtain ⟨θ, hm, hθ, hU, hcont, chooseSample⟩ := hchoose c hc
  refine ⟨θ, hm, hθ, hU, hcont, ?_⟩
  intro m X₀ Y₀ ι Fend _u p hp
  obtain ⟨hheight, hrange, windows⟩ := chooseSample p hp
  refine ⟨hheight, hrange, ?_⟩
  intro i hi L t R α haxis hR hvalid ht hα hball charts coord c₀ Ω Wphys D d ord
    above hdeck mid hmid T hopen hzero hT ht₁ F st eᵢ y Fraw sgn g A D₀ hraw
    P₀ Glocal hId hsmooth hpd hrows Z₀
  obtain ⟨density, hone, hdensity, hdensityPos, C, hC, split, he, hnull, ρ, hρ,
      hUT, hv, hw, hvw, hwu, hμv, slabs⟩ :=
    windows i hi L t R α haxis hR hvalid ht hα hball hdeck hmid T hopen hzero hT ht₁
      y Fraw sgn g A D₀ hraw hId hsmooth hpd hrows
  refine ⟨density, hone, hdensity, hdensityPos, C, hC, split, ?_⟩
  intro Z
  refine ⟨he, hnull, ρ, hρ, ?_⟩
  intro U V W
  refine ⟨hUT, hv, hw, hvw, hwu, hμv, ?_⟩
  intro t₀ ht₀ a b s f hf hshift ρ₀ hρ₀ F₀ hF band B A₁ hB hpull Aq hAq dir
  obtain ⟨Bc, frame, π₀, hBc, hcurv, hπ, hframe, htargets, _, hrest⟩ :=
    slabs t₀ ht₀ f hf hshift ρ₀ hρ₀ F₀ hF B A₁ hB hpull hAq
  refine ⟨Bc, frame, π₀, ?_⟩
  intro χ
  exact ⟨hBc, hcurv, hπ, hframe, htargets, hrest⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    let P := NativeP S
    let Bundle₀ := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let H := ASDAdjoint.CovariantTensor Bundle₀ 1
    let Phys := fun (x : S.Configuration) (h : H) =>
      ASDDomains.PhysicalRealization Bundle₀ J S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x h
    let G := S.completion
    let I := P ⊕ Completion.Surface disk
    let chartAt := fun s => (S.atlas.charts s).chart
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let ctr := fun i : I => Sum.elim (fun a : P => extChartAt (𝓡 4) a a)
      (fun s => (chartAt s).chart.symm (Completion.surfaceMap disk s)) i
    let trivAt := fun a : P => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
    let valid := fun i : I => Sum.elim
      (fun a : P => (extChartAt (𝓡 4) a).target ∩
        ((extChartAt (𝓡 4) a).symm ⁻¹' (trivAt a).baseSet))
      (fun s => ASDGeometry.uniformizingSource G ν (chartAt s)) i
    let Amb := Completion.Ambient disk
    let X := Model 4
    ∀ hG : S.GeometryConditions, S.BoundaryIsFlat → 1 < ν →
    ∀ (e : Bool) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
      (∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    let Y := EndBase K e
    ∃ Good : H → ℝ → ℝ → ℝ → (ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) → Prop,
     (letI : ∀ q : P, NormedAddCommGroup (Bundle₀.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.normedFiber Bundle₀ q
      letI : ∀ q : P, InnerProductSpace ℂ (Bundle₀.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.hermitianFiber Bundle₀ q
      letI : ∀ q : P, NormedSpace ℝ (Bundle₀.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.realNormedFiber Bundle₀ q
      letI : ∀ q : P, IsScalarTower ℝ ℂ (Bundle₀.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.scalarTower Bundle₀ q
      letI : ∀ q : P, FiniteDimensional ℂ (Bundle₀.Fiber q) :=
        fun q => ASDAdjoint.fiberFiniteDimensional Bundle₀ q
      letI : ∀ q : P, CompleteSpace (Bundle₀.Fiber q) :=
        fun q => ASDAdjoint.fiberCompleteSpace Bundle₀ q
      letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber Bundle₀ q) :=
        fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
      letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber Bundle₀ q) :=
        fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
      letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber Bundle₀ q) :=
        fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
      ∀ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e),
      (∀ e, ActualUncutEndRead S e (c e)) →
      ∀ θ : NativeP S → ℝ × EndBase K e,
      (∀ x, θ (c e x).val = endTimeProduct K e x) →
      ∀ (α : CobordismPerturbations.ConnectionCore S)
        (A : ASDConfiguration.SmoothSU2Connection Bundle₀) (F₀ : ASDClosedGraph.TwoForm Bundle₀),
      A.val.val = CobordismPerturbations.coreConnection S α →
      ASDClosedGraph.CurvatureRepresents Bundle₀ A.val.val F₀ →
      let d := fun q : P => ‖readOriginalFullCurvature S F₀ q‖ ^ 2 / (2 : ℝ)
      Integrable d S.measure →
      let rows := fun e (s : ℝ) =>
        ∫ y, d (c e (endTimeCylinder K e (s, y))).val ∂endBaseVolume K ν e
      let cost := fun s => rows false s + rows true s
      let μ := endBaseVolume K ν e
      let U := α.val.val
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U →
      ∀ (a b : ℝ) (ha : 2 < a) (hab : a < b),
      ∀ R₁ : CobordismPerturbations.EndRestrictionOutput S
        (CobordismPerturbations.coreConnection S α),
      ∀ (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e))
        (g₀ : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge (ASDGeometry.endKnot (K := K) e)),
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g₀ (S.boundary e) = A₀.val →
      let hb₁ : 1 < b := lt_trans (by norm_num : (1 : ℝ) < 2) (ha.trans hab)
      let rows := fun y : Y =>
        formRows ν (R₁.connection e ⟨b, zero_lt_one.trans hb₁⟩ hb₁) y - formRows ν A₀.val y
      MemLp rows 2 μ →
      let Z (T : ASDAdjoint.CovariantTensor Bundle₀ 1) (q : P) :=
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber Bundle₀)
          (p := 1) ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (T q)
      ∀ (x : S.Configuration) (T : ASDAdjoint.CovariantTensor Bundle₀ 1),
        ((fun q => x.val 0 q) =ᵐ[S.measure] Z T) →
      ∀ (y : S.Configuration),
        ((fun q => y.val 0 q) =ᵐ[S.measure] Z U) →
      ∀ (s N c' : ℝ), a ≤ s → b ∈ Ioc s (s + 1) → s ≤ N → 0 ≤ c' →
      IntegrableOn cost (Ioc a (N + 1)) →
      (∀ᵐ t ∂volume.restrict (Ioc a (N + 1)), 0 ≤ cost t) →
      (∫ y, ‖rows y‖ ^ 2 ∂μ) ≤ (2 * c') ^ 2 * (∫ t in Ioc s (s + 1), cost t) →
      let wt := fun t : ℝ => 1 + t - a
      let m := ∫ t in Ioc a (N + 1), (wt t) ^ 3 * cost t
        ∀ (η₀ δ₀ K₀ : ℝ), 0 ≤ η₀ → 0 ≤ δ₀ → 0 ≤ K₀ →
        (N + 2) ^ 4 * δ₀ ≤ η₀ → m ≤ η₀ → dist y x ≤ K₀ * δ₀ → δ₀ ≤ 1 →
        ∃ v : ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ), Good T a b ((2 + 4 * (2 * c') ^ 2 + K₀ ^ 2) * η₀) v) ∧
    (∀ (T : H) (a b err : ℝ) (v : ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)), Good T a b err v →
      let m₀ := ((volume : Measure ℝ).restrict (Icc a b)).prod (endBaseVolume K ν e)
      0 ≤ err ∧ MemLp (fun p => (v p).2) 2 m₀ ∧
      (∫ p, (1 + p.1 - a) * ‖(v p).2‖ ^ 2 ∂m₀) ≤ 25 * err) ∧
    (∀ (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
      let j := fun x : NativeEndCylinder K e => (c x).val
      let dEnd := endTimeProduct K e
      let Uend := nativeEndRegion S.completion e
      ∃ θ : NativeP S → ℝ × EndBase K e,
        Measurable θ ∧ (∀ x, θ (j x) = dEnd x) ∧
        IsOpen Uend ∧ ContinuousOn θ Uend ∧
      let m := ASDGeometry.openEndMap (d := disk) e
      let X₀ := ↥(Set.Icc (3 : ℝ) 4) × EndBase K e
      let Y₀ := ↥(Set.Icc (3 : ℝ) 4) × UnitS3
      let ι := fun x : X₀ => ((x.1, x.2.val) : Y₀)
      let Fend : Y₀ → Amb := fun y =>
        m (y.2, ⟨y.1.val, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) y.1.property.1⟩)
      let _u : X₀ → P := fun x =>
        (c (x.2, ⟨x.1.val, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) x.1.property.1⟩)).val
      ∀ p : Y₀, p ∈ closure (Set.range ι) →
        actualCompletedHeight disk (Fend p) ∈ Set.Icc (3 : ℝ) 4 ∧
        Fend p ∈ Set.range m ∧
        ∀ i : I, base i = Fend p →
        ∀ (L : X ≃L[ℝ] X) (t R : ℝ) (α : X ≃ₜ X),
          (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) →
          0 < R →
          Metric.closedBall (ctr i) R ⊆ valid i →
          0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
          α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
          let charts := fun s => S.atlas.charts s
          let coord := fun a : P => extChartAt (𝓡 4) a
          let c₀ := ctr i
          let Ω := Metric.ball c₀ R
          let _Wphys : Set P := Sum.elim
            (fun a : P => (coord a).source ∩ ((coord a) ⁻¹' Ω))
            (fun s => {p : P | p.val ∈ (charts s).chart.chart.target ∧
              dist ((charts s).chart.chart.symm p.val) c₀ < R}) i
          let D := Sum.elim (fun a : P => (coord a).target)
            (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) i
          let _d := Sum.elim (fun a : P => AdjointCoordinateDensity.density G S.metricData.metric a)
            (fun s => actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
              (S.metricData.normalConnections s)) i

          let ord := fun j : P ⊕ Completion.Surface disk => Sum.elim (fun _ => 1) (fun _ => ν) j
          let above := fun (j : P ⊕ Completion.Surface disk) (z : Model 4) (q : P) =>
            Sum.elim (fun a : P => (coord a).symm z = q)
              (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
                ASDAdjoint.coverPoint ν (charts s).chart ⟨z, hz⟩ = q) j
          (∀ k z, α (integerDeck (ord i) k z) = c₀ + integerDeck (ord i) k (α z - c₀)) →
          let mid := {p : P |
            (p.val ∈ Set.range (ASDGeometry.openEndMap (d := disk) e) ∧
              1 < actualCompletedHeight disk p.val) ∧
            5 / 2 < actualCompletedHeight disk p.val ∧
            actualCompletedHeight disk p.val < 129 / 32}
          (∀ z ∈ Metric.closedBall (0 : Model 4) 1, ∀ p, above i (α z) p → p ∈ mid) →
          ∀ T : Set (Model 4), IsOpen T → 0 ∈ T → T ⊆ Metric.closedBall 0 (1 / 4) →
          t < 1 →
        let F := ℝ × Model 3
        let st := fun y : Y =>
          stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
        let eᵢ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
        ∀ (y : ℕ → S.Configuration) (Fraw : ℕ → ASDClosedGraph.TwoForm S.bundle)
          (sgn : ℝ) (g : E4 → Matrix (Fin 4) (Fin 4) ℝ)
          (A : ℕ → Fin 4 → E4 → ASDAdjoint.AdjointModel)
          (D₀ : ℕ → Fin 4 → Fin 4 → E4 → ASDAdjoint.AdjointModel),
        SameFullPhysicalInput S y Fraw hG i R sgn g A D₀ →
          let P₀ := Matrix.of (fun i j : Fin 4 => (L (eᵢ j)) i)
          let Glocal := fun z => P₀ᵀ * (g (α z) * P₀)
          Glocal 0 = 1 → ContDiffOn ℝ ∞ Glocal T → (∀ z ∈ T, (Glocal z).PosDef) →
              SameOriginalChartRows S y i R A →
          let Z₀ := {z : Model 4 | ASDGeometry.normalProjection z = 0}
          ∃ density : E4 → ℝ, density 0 = 1 ∧
            ContDiffOn ℝ ∞ density T ∧ (∀ z ∈ T, 0 < density z) ∧
            ∃ C : ℝ≥0∞, C ≠ (⊤ : ℝ≥0∞) ∧
                ∃ split : X ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ),
                  let Z := {z : X | (WithLp.ofLp (split z)).2 = 0}
                  Z = Z₀ ∧ volume Z = 0 ∧
                  ∃ ρ : ℝ, 0 < ρ ∧
                    let U := Metric.ball (0 : X) ρ
                    let V := U \ Z
                    let W := U ∩ α ⁻¹' D
                    U ⊆ T ∧
                    IsOpen V ∧ IsOpen W ∧ V ⊆ W ∧ W ⊆ U ∧
                    volume.restrict V = volume.restrict U ∧
                    ∀ t₀ : ℕ → ℕ, (∀ n, 3 ≤ t₀ n) →
                    let a := fun n => (t₀ n : ℝ) - 1
                    let b := fun n => (t₀ n : ℝ) + 2
              let s := fun n => ((t₀ n - 3 : ℕ) : ℝ)
              ∀ f : ℕ → P → P,
              (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) Uend) →
              (∀ n (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
                ∀ hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk),
                  (f n (ASDGeometry.endPoint S.completion e z hz)).val =
                    ASDGeometry.openEndMap (d := disk) e
                      (originalCylinderTimeShift (s n) (Nat.cast_nonneg _) z)) →
              ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2),
                (∀ q : Quaternion ℝ,
                  ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
                  ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
                  ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
              ∀ F₀ : ℕ → Fin 4 → E4 → ASDAdjoint.AdjointModel,
                (∀ n, ∀ᵐ z ∂(volume.restrict (Metric.closedBall 0 (1 / 4))), ∀ j,
                  F₀ n j z = t • ∑ k : Fin 4, (L (eᵢ j)).ofLp k • A n k (α z)) →
              let band := {p : P | p ∈ Uend ∧ 5 / 2 < actualCompletedHeight disk p.val ∧
                actualCompletedHeight disk p.val < 129 / 32}
              ∀ B A₁ : ℕ → H, (∀ n, Phys (y n) (B n)) →
                (∀ n, ∀ p ∈ band, B n p =
                  originalActualAdjointTensorPullback S.bundle S.adjoint e (f n) (A₁ n) p) →
                let Aq := fun n j z => ψ (ASDAdjoint.modelMatrix (F₀ n j z))
                (∀ n i, ContinuousOn (Aq n i) T) →
                let dir := fun (j : Fin 4) (f : E4 → Quaternion ℝ) z => fderiv ℝ f z (eᵢ j)
                ∃ (Bc : Fin 4 → E4 → Quaternion ℝ)
                  (frame : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
                  (π₀ : ℕ → E4 → ℝ × Y),
                  let χ := fun (n : ℕ) (z : E4) => ((π₀ n z).1, st (π₀ n z).2)
                  (∀ j, ContDiffOn ℝ ∞ (Bc j) T ∧ ∀ z, (Bc j z).re = 0) ∧
                  (∀ z ∈ T, ∀ j k,
                    dir j (Bc k) z - dir k (Bc j) z + Bc j z * Bc k z - Bc k z * Bc j z = 0) ∧
                  (∀ n, ∀ z ∈ W, ∀ J : E4 ≃L[ℝ] F,
                    ContDiffAt ℝ 1 (J.symm ∘ χ n) z ∧
                      (fderiv ℝ (J.symm ∘ χ n) z).IsInvertible) ∧
                  (∀ x : Quaternion ℝ, ContinuousOn (fun z => frame z x) W) ∧
                  (∀ n, MapsTo (π₀ n) W (Ioo (a n) (b n) ×ˢ univ)) ∧
                  (∀ n, Measurable (π₀ n) ∧
                    Measure.map (π₀ n) (volume.restrict W) ≤
                      C • (((volume : Measure ℝ).restrict (Icc (a n) (b n))).prod (endBaseVolume K ν e))) ∧
                    (∀ z ∈ W, frame z 1 = 1) ∧
                    (∀ δ : ℝ, 0 < δ → ∃ H : Set Y₀, IsOpen H ∧ p ∈ H ∧
                      ∀ x : X₀, ι x ∈ H →
                        ∃ z ∈ Metric.closedBall (0 : E4) δ, z ∈ W ∧
                          ∀ n, π₀ n z = (x.1.val + s n, x.2)) ∧
                  (∃ M : E4 → Matrix (Fin 4) (Fin 4) ℝ,
                    (∀ z ∈ W, ∀ j, ∑ k, (M z k j) ^ 2 ≤ (2 : ℝ) ^ 2) ∧
                    (∀ z ∈ W, (M z)ᵀ * M z = t ^ 2 • Glocal z) ∧
                    letI : ∀ q : P, NormedAddCommGroup (Bundle₀.Fiber q) :=
                      fun q => ASDSectors.FramedSU2Bundle.normedFiber Bundle₀ q
                    letI : ∀ q : P, InnerProductSpace ℂ (Bundle₀.Fiber q) :=
                      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber Bundle₀ q
                    letI : ∀ q : P, NormedSpace ℝ (Bundle₀.Fiber q) :=
                      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber Bundle₀ q
                    letI : ∀ q : P, IsScalarTower ℝ ℂ (Bundle₀.Fiber q) :=
                      fun q => ASDSectors.FramedSU2Bundle.scalarTower Bundle₀ q
                    letI : ∀ q : P, FiniteDimensional ℂ (Bundle₀.Fiber q) :=
                      fun q => ASDAdjoint.fiberFiniteDimensional Bundle₀ q
                    letI : ∀ q : P, CompleteSpace (Bundle₀.Fiber q) :=
                      fun q => ASDAdjoint.fiberCompleteSpace Bundle₀ q
                    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber Bundle₀ q) :=
                      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
                    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber Bundle₀ q) :=
                      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
                    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber Bundle₀ q) :=
                      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
                    let toQ := ψ.comp SU2HilbertTrace.toMatrix
                    let pos (t : ℝ) : Completion.PositiveTime :=
                      ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
                    let row (T : ASDAdjoint.CovariantTensor Bundle₀ 1) (p : ℝ × Y) :=
                      actualEndRankOneCoefficients Bundle₀ e (ν : ℝ) 1 T (p.2, pos p.1)
                    let Xend (T : ASDAdjoint.CovariantTensor Bundle₀ 1) (p : ℝ × Y) :
                        PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
                      WithLp.toLp 2 (fun i : Fin 4 => toQ (row T p i))
                    (∀ᵐ z ∂volume.restrict W, ∀ n j,
                      Aq n j z - Bc j z =
                        ∑ k, M z k j • frame z (Xend (A₁ n) (π₀ n z) k))) ∧
                  ∀ (n : ℕ) (a₀ b₀ err : ℝ) (v : ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)),
                    Good (A₁ n) a₀ b₀ err v → a₀ ≤ a n → b n ≤ b₀ →
                    let τ := volume.restrict V
                    let m₀ := ((volume : Measure ℝ).restrict (Icc a₀ b₀)).prod (endBaseVolume K ν e)
                    let Z₁ := Lp ℍᵣ 2 τ
                    (∃ W₁ b' : Z₁, ∃ R : Fin 4 → Z₁,
                    (∀ i, MemLp (⇑(R i)) 2 τ) ∧ MemLp (⇑W₁) 2 τ ∧
                    (⇑W₁ =ᵐ[τ] fun u => frame u ((v (π₀ n u)).1)) ∧
                    (∀ᵐ z ∂τ, ‖b' z‖ = 1) ∧
                    ‖W₁ - b'‖ ^ 2 ≤ C.toReal * (125 * err) ∧
                    (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) ≤
                      16 * (2 : ℝ) * C.toReal ^ (1 / 2 : ℝ) * Real.sqrt (25 * err) ∧
                    (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) = (∑ i, ‖R i‖) ∧
                    (∑ i, ‖R i‖) ≤ 16 * (2 : ℝ) * C.toReal ^ (1 / 2 : ℝ) *
                      Real.sqrt (∫ p in {p : ℝ × Y | |p.1 - (t₀ n : ℝ)| ≤ 2}, ‖(v p).2‖ ^ 2 ∂m₀) ∧
                    ((∀ᵐ z ∂τ, b₀ - 6 ≤ (π₀ n z).1) →
                      (1 + b₀ - a₀) * ‖W₁ - b'‖ ^ 2 ≤ C.toReal * (216 * Real.exp 6 * err)) ∧
                    (∀ n₂ N₂ : ℕ, a₀ ≤ (n₂ : ℝ) → n₂ + (n₂ + 1) + 12 + (n₂ + 1) ^ 6 ≤ N₂ →
                      (N₂ : ℝ) - 1 < b₀ → N₂ - (n₂ + 1) - 3 ≤ t₀ n → t₀ n < N₂ - 3 →
                      let L : ℝ := ↑(n₂ + 1 : ℕ)
                      L * (∑ i, ‖(L ^ 2) • R i‖) ≤ 16 * (2 : ℝ) * C.toReal ^ (1 / 2 : ℝ) *
                        Real.sqrt (25 * err)) ∧
                    ∀ φ : E4 → ℍᵣ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
                    let u := fun i z => fderiv ℝ φ z (eᵢ i) + Bc i z * φ z - φ z * Aq n i z
                    let g₁ := fun i j z => density z * (Glocal z)⁻¹ j i
                    (∀ i, MemLp (u i) 2 τ) ∧
                    (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪W₁ x, u i x⟫_ℝ ∂τ) = 0) ∧
                    Integrable (fun z => ∑ i, ∑ j, g₁ i j z * ⟪R i z, u j z⟫_ℝ) τ ∧
                    (∫ z, ∑ i, ∑ j, g₁ i j z * ⟪R i z, u j z⟫_ℝ ∂τ) = 0)) ∧
    ∀ (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
    letI := G.ambientSecondCountable
    let μ := S.measure
    let k := S.order - 1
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
    let TF := ASDClosedGraph.TwoForm Bundle₀
    let plus := ASDClosedGraph.selfDualPart Bundle₀ S.metricData.metric
    ActualFlatNormalConvention S → ActualSourceFrameReads S → Measured S → 0 < k →
    ∀ (a : ℕ → S.Configuration) (Rseq : ℕ → TF) (v : ℕ → Lp ActualReadVector 2 μ)
      (Cbound : ℝ),
      (∀ n, sameNativeWeakCurvature S (a n) (Rseq n) ∧
        ((fun p => v n p) =ᵐ[μ] readOriginalFullCurvature S (Rseq n)) ∧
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
    ∀ (J₀ : E4 ≃L[ℝ] (ℝ × Model 3)) (N : ℕ → ℕ) (R : ℕ)
      (b err : ℕ × ℕ → ℝ) (vrow : ℕ × ℕ → ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)),
      (∀ u n : ℕ, R ≤ u → u ≤ n →
        (N n : ℝ) - 1 < b (u, n) ∧ Good (A n) (u : ℝ) (b (u, n)) (err (u, n)) (vrow (u, n))) →
      (∀ u n : ℕ → ℕ, Tendsto u atTop atTop → (∀ k, u k ≤ n k) →
        Tendsto (fun k => err (u k, n k)) atTop (𝓝 0)) →
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let P₀ := ℝ × Y
    let enc := fun p : P₀ => J₀.symm (p.1, σ p.2)
    ∃ raw g : (ℕ × ℕ) → E4 → Quat,
      (∀ i p, raw i (enc p) = (vrow i p).1) ∧
      (∀ n : ℕ × ℕ,
        (∀ U : Set E4, IsOpen U → ∀ f : E4 → Quat, ContinuousOn f U →
          (f =ᵐ[volume.restrict U] raw n) → EqOn (g n) f U) ∧
        ∀ (U : Set E4) (χ : E4 → E4) (A : E4 → Quat ≃ₗᵢ[ℝ] Quat)
          (F Y : E4 → Quat), IsOpen U →
          (∀ z ∈ U, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
          (∀ u : Quat, ContinuousOn (fun z => A z u) U) →
          ContinuousOn F U → ContinuousOn Y U →
          (∀ z ∈ U, ‖Y z‖ = 1) →
          (∀ᵐ z ∂volume.restrict U,
            F z = A z (raw n (χ z)) * (Y z)⁻¹) →
          ContinuousOn (g n ∘ χ) U ∧
          ContinuousOn (g n) (χ '' U) ∧
          (g n =ᵐ[volume.restrict (χ '' U)] raw n) ∧
          ∀ z ∈ U,
            A z (g n (χ z)) = F z * Y z ∧
            ‖g n (χ z)‖ = ‖F z‖ ∧
            (F z ≠ 0 →
              (‖F z‖⁻¹ • F z) * Y z =
                ‖A z (g n (χ z))‖⁻¹ • A z (g n (χ z)))) ∧
    let X := ↥(Set.Icc (3 : ℝ) 4) × Y
    let read := fun (j : ℕ) (x : X) => (x.1.val + ((j - 3 : ℕ) : ℝ), x.2)
    let good := fun (a n j : ℕ) (x : X) =>
      1 / 2 ≤ ‖g (a, n) (enc (read j x))‖ ∧ ‖g (a, n) (enc (read j x))‖ ≤ 2
    (∃ a₀ : ℕ, 3 ≤ a₀ ∧ ∀ a ≥ a₀, ∀ n ≥ a, ∀ j : ℕ, a + 1 ≤ j → j + 3 ≤ N n →
      (∀ x : X, good a n j x) ∧
      ∀ t : ℝ, (j : ℝ) ≤ t → t ≤ (j : ℝ) + 1 → ∀ y : Y,
        1 / 2 ≤ ‖g (a, n) (enc (t, y))‖ ∧ ‖g (a, n) (enc (t, y))‖ ≤ 2) ∧
    ∀ u n j : ℕ → ℕ, Tendsto j atTop atTop →
      (∀ᶠ k in atTop, R ≤ u k ∧ u k ≤ n k ∧ u k + 1 ≤ j k ∧ j k + 3 ≤ N (n k)) →
      ∀ x₀ : ℕ → X,
      let idx := fun k => (u k, n k)
      let t₀ := j
      let a := fun k => (t₀ k : ℝ) - 1
      let b₁ := fun k => (t₀ k : ℝ) + 2
      let s := fun k => ((t₀ k - 3 : ℕ) : ℝ)
      let a₀ := fun k => (u k : ℝ)
      let b₀ := b ∘ idx
      let v := vrow ∘ idx
      ∃ s' : ℕ → ℕ, StrictMono s' ∧
      ∃ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
        let normal := fun x : E4 => (WithLp.ofLp (split x)).2
        let Z := {x : E4 | normal x = 0}
        ∃ (U T : Set E4), IsOpen U ∧ (0 : E4) ∈ U ∧ U ⊆ T ∧ T ⊆ Ball ∧
        ∃ R₀ : ℝ, 0 < R₀ ∧
        Metric.closedBall (0 : E4) R₀ ⊆
          {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
        ∃ ε : ℝ, |ε| = 1 ∧
        ∃ (H : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quaternion ℝ),
          ContDiffOn ℝ ∞ H T ∧ (∀ x ∈ T, (H x).PosDef) ∧
          ContDiffOn ℝ ∞ ρ T ∧ (∀ x ∈ T, 0 < ρ x) ∧
          (∀ i, ContDiffOn ℝ ∞ (B i) T) ∧ (∀ i z, z ∈ T → (B i z).re = 0) ∧
          H 0 = 1 ∧ ρ 0 = 1 ∧
          let d := fun (i : Fin 4) (v : E4 → Quaternion ℝ) (x : E4) =>
            fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
          let D := fun (A : Fin 4 → E4 → Quaternion ℝ)
            (i : Fin 4) (v : E4 → Quaternion ℝ) x =>
              d i v x + B i x * v x - v x * A i x
          (∀ x ∈ T, ∀ i j,
            d i (B j) x - d j (B i) x + B i x * B j x - B j x * B i x = 0) ∧
          ∃ (C : Fin 4 → ℕ → E4 → Quaternion ℝ)
            (Aq : ℕ → Fin 4 → E4 → Quaternion ℝ) (Yg : ℕ → E4 → Quaternion ℝ),
          (∀ j, StrongReadAt 3 0 (C j)) ∧
          (∀ n j, ContinuousOn (Aq n j) T ∧ ContinuousOn (C j n) T ∧
            ∀ z ∈ T, (C j n z).re = 0) ∧
          (∀ n, ContDiffOn ℝ 1 (Yg n) T ∧ ∀ z ∈ T,
            ‖Yg n z‖ = 1 ∧ ∀ j, d j (Yg n) z + C j n z * Yg n z = Yg n z * Aq n j z) ∧
          (∀ n, ∃ a : Fin 4 → Fin 4 → E4 → Quaternion ℝ,
            let R := fun z i j =>
              a i j z - a j i z + Aq n i z * Aq n j z - Aq n j z * Aq n i z
            (∀ O : Set E4, IsOpen O → O ⊆ T →
              ∀ i j, MemLp (a i j) 2 (volume.restrict O) ∧
                weakSixLocalDirection O (Aq n j) (a i j) i) ∧
            (∀ᵐ z ∂(volume.restrict T), ∀ p : Fin 6,
              R z (pairFirst p) (pairSecond p) +
                ε • (∑ q : Fin 6, physicalHodgeCoefficient (H z) p q •
                  R z (pairFirst q) (pairSecond q)) = 0)) ∧
          let V := U \ Z
          let μ := (volume : Measure E4).restrict V
          μ = volume.restrict U ∧
          ∃ (W : Set E4) (π₁ : ℕ → E4 → ℝ × EndBase K e) (frame : E4 → Quat ≃ₗᵢ[ℝ] Quat),
            IsOpen W ∧ V ⊆ W ∧ W ⊆ U ∧
            (∀ n, ∀ z ∈ W, ContDiffAt ℝ 1 (enc ∘ π₁ n) z ∧
              (fderiv ℝ (enc ∘ π₁ n) z).IsInvertible) ∧
            (∀ u : Quat, ContinuousOn (fun z => frame z u) W) ∧
            (∃ z : ℕ → E4, Tendsto z atTop (𝓝 0) ∧
              ∀ᶠ n in atTop, z n ∈ W ∧
                ((x₀ (s' n)).1.val + s (s' n), (x₀ (s' n)).2) = π₁ n (z n)) ∧
            ∃ c : ℝ≥0∞, c ≠ (⊤ : ℝ≥0∞) ∧
            (∀ n, MapsTo (π₁ n) V (Ioo (a (s' n)) (b₁ (s' n)) ×ˢ univ)) ∧
            let E := err ∘ idx ∘ s'
            ∀ n, ∃ W₁ b' : Lp Quat 2 μ, ∃ R : Fin 4 → Lp Quat 2 μ,
              (⇑W₁ =ᵐ[μ] fun z => frame z (v (s' n) (π₁ n z)).1) ∧
              (∀ᵐ z ∂μ, ‖b' z‖ = 1) ∧
              ‖W₁ - b'‖ ^ 2 ≤ c.toReal * (125 * E n) ∧
              (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) ≤
                16 * 2 * c.toReal ^ (1 / 2 : ℝ) * Real.sqrt (25 * E n) ∧
              let m₀ := ((volume : Measure ℝ).restrict (Icc (a₀ (s' n)) (b₀ (s' n)))).prod
                (endBaseVolume K ν e)
              (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) = (∑ i, ‖R i‖) ∧
              (∑ i, ‖R i‖) ≤ 16 * (2 : ℝ) * c.toReal ^ (1 / 2 : ℝ) *
                Real.sqrt (∫ p in {p : ℝ × Y | |p.1 - (t₀ (s' n) : ℝ)| ≤ 2}, ‖(v (s' n) p).2‖ ^ 2 ∂m₀) ∧
              ((∀ᵐ z ∂μ, b₀ (s' n) - 6 ≤ (π₁ n z).1) →
                (1 + b₀ (s' n) - a₀ (s' n)) * ‖W₁ - b'‖ ^ 2 ≤ c.toReal * (216 * Real.exp 6 * E n)) ∧
              (∀ n₂ N₂ : ℕ, a₀ (s' n) ≤ (n₂ : ℝ) → n₂ + (n₂ + 1) + 12 + (n₂ + 1) ^ 6 ≤ N₂ →
                (N₂ : ℝ) - 1 < b₀ (s' n) → N₂ - (n₂ + 1) - 3 ≤ t₀ (s' n) → t₀ (s' n) < N₂ - 3 →
                let L : ℝ := ↑(n₂ + 1 : ℕ)
                L * (∑ i, ‖(L ^ 2) • R i‖) ≤ 16 * (2 : ℝ) * c.toReal ^ (1 / 2 : ℝ) *
                  Real.sqrt (25 * E n)) ∧
              ∀ φ : E4 → Quat, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
              (∀ i, MemLp (D (Aq n) i φ) 2 μ) ∧
              (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂μ) +
                (∫ x, ⟪W₁ x, D (Aq n) i φ x⟫_ℝ ∂μ) = 0) ∧
              Integrable (fun x => ∑ i, ∑ j, (ρ x * (H x)⁻¹ j i) *
                ⟪R i x, D (Aq n) j φ x⟫_ℝ) μ ∧
              (∫ x, ∑ i, ∑ j, (ρ x * (H x)⁻¹ j i) *
                ⟪R i x, D (Aq n) j φ x⟫_ℝ ∂μ) = 0 := all_bounded_representatives_keep_the_same_transported_measure.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAllBoundedRepresentativesKeepTheSameTransportedMeasure
