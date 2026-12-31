import KnotHolonomy.ProofExecution20261113.OriginalTheLastPhysicalTableAlreadyContradictsEscapeInItsOwnWindow
import KnotHolonomy.ProofExecution20261113.OriginalNoAuxiliaryWindowHasToBeSelectedForTheLastPhysicalTable


noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 132000
set_option maxHeartbeats 1100000000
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
local notation "ℍᵣ" => Quaternion ℝ
open private universalMovingTest from
  KnotHolonomy.ProofExecution20261113.OriginalOnePairedTableKeepsEveryAdmissiblePhysicalChartTest

open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts

open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open OriginalASDEndHigherGraphAndPhysicalDecay (tailCutoff)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet weakJet)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (nativePairRead)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (μ)

namespace KnotHolonomy.ProofExecution20261113.OriginalNoEscapeRemainsAfterReadingTheVerySameChosenWindow

universe u

theorem no_escape_remains_after_reading_the_very_same_chosen_window :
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
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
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
          let _read := fun (i : P ⊕ Completion.Surface disk) (h : H) (z : E4) => Sum.elim
            (fun a : P => (continuousMultilinearCurryFin1 ℝ E4 ASDAdjoint.AdjointModel).symm
              (anchoredHomRead ASDAdjoint.AdjointModel a h z))
            (fun s => originalActualOffAxisCoverTensor Bundle₀ J (S.atlas.charts s) 1 h z) i
          let coord := fun a : P => extChartAt (𝓡 4) a
          let c₀ := ctr i
          let Ω := Metric.ball c₀ R
          let Wphys : Set P := Sum.elim
            (fun a : P => (coord a).source ∩ ((coord a) ⁻¹' Ω))
            (fun s => {p : P | p.val ∈ (charts s).chart.chart.target ∧
              dist ((charts s).chart.chart.symm p.val) c₀ < R}) i
          let D := Sum.elim (fun a : P => (coord a).target)
            (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) i
          let d := Sum.elim (fun a : P => AdjointCoordinateDensity.density G S.metricData.metric a)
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
          ∃ O : Set (Model 4), ∃ height : Model 4 → ℝ,
          IsOpen O ∧ 0 ∈ O ∧ O ⊆ Metric.closedBall 0 (1 / 4) ∧
          Metric.closedBall (ctr i) R ⊆
            Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
              (fun s => ASDGeometry.uniformizingSource G ν (chartAt s)) i ∧
          (∀ a : P, i = .inl a →
            Metric.closedBall (ctr i) R ⊆ AdjointTensorChartReadout.chartDomain Bundle₀ J a) ∧
          (t < 1 →
        let Y := EndBase K e
        let F := ℝ × Model 3
        let st := fun y : Y =>
          stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
        let E : Fin 4 → Y → F :=
          Fin.cons (fun _ => (1, 0)) (fun k y =>
            (0, mfderiv (𝓡 3) (𝓡 3) st y
              (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
        let eᵢ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
        ∀ (y : ℕ → S.Configuration) (Fraw : ℕ → ASDClosedGraph.TwoForm S.bundle)
          (sgn : ℝ) (g : E4 → Matrix (Fin 4) (Fin 4) ℝ)
          (A : ℕ → Fin 4 → E4 → ASDAdjoint.AdjointModel)
          (D₀ : ℕ → Fin 4 → Fin 4 → E4 → ASDAdjoint.AdjointModel),
        SameFullPhysicalInput S y Fraw hG i R sgn g A D₀ →
          let P₀ := Matrix.of (fun i j : Fin 4 => (L (eᵢ j)) i)
          let Glocal := fun z => P₀ᵀ * (g (α z) * P₀)
          Glocal 0 = 1 → ContDiffOn ℝ ∞ Glocal O → (∀ z ∈ O, (Glocal z).PosDef) →
              SameOriginalChartRows S y i R A →
          let Z₀ := {z : Model 4 | ASDGeometry.normalProjection z = 0}
          ∃ Pscale : Model 4 ≃L[ℝ] Model 4,
            (∀ z, Pscale z = t • L z) ∧
            α = actualAffineCoordinateEquiv c₀ Pscale ∧
            α '' O ⊆ Ω ∧
            (∀ z ∈ O, α z ∈ D ↔ ((∃ a, i = .inl a) ∨ z ∉ Z₀)) ∧
          ContinuousOn d (Metric.closedBall c₀ (R / 2)) ∧
          (∀ y ∈ Metric.closedBall c₀ (R / 2), 0 < d y) ∧
          MeasurableSet Wphys ∧
          ∃ q₀ q : Model 4 → P,
            (Sum.elim (fun a : P => q₀ = (coord a).symm)
              (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
                q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z) i) ∧
            Set.EqOn q q₀ D ∧ Measurable q ∧
            Measure.map q ((volume.restrict Ω).withDensity (fun z => ENNReal.ofReal (d z))) =
              S.measure.restrict Wphys ∧
        AEMeasurable d (volume.restrict Ω) ∧
        (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, 0 ≤ d y) ∧
        (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, y ∈ D) ∧
          ∃ (Γ : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
              (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (hfin : Fintype Γ),
            letI : Fintype Γ := hfin
            let action := fun γ : Γ => γ.val.1.toHomeomorph
            (∀ δ γ : Γ, ∀ y : Model 4, action δ (action γ y) = action (δ * γ) y) ∧
            (∀ δ, MeasurePreserving (action δ) volume volume) ∧
            (∀ δ, action δ '' Ω = Ω) ∧
            (∀ δ, MapsTo (action δ) D D) ∧
            (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, action δ y = z) ∧
            let D₁ := fun z : Model 4 => ∑ δ : Γ, d ((action δ).symm (α z))
            let density := fun z => D₁ z / D₁ 0
            (∀ δ, ContDiffOn ℝ ∞ (fun z => d ((action δ).symm (α z))) O) ∧
            0 < D₁ 0 ∧ density 0 = 1 ∧ ContDiffOn ℝ ∞ density O ∧ (∀ z ∈ O, 0 < density z) ∧
            ∃ C : ℝ≥0∞, C ≠ (⊤ : ℝ≥0∞) ∧
                ∃ split : X ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ),
                  let Z := {z : X | (WithLp.ofLp (split z)).2 = 0}
                  Z = Z₀ ∧ volume Z = 0 ∧
                  ∃ ρ : ℝ, 0 < ρ ∧
                    let U := Metric.ball (0 : X) ρ
                    let V := U \ Z
                    let W := U ∩ α ⁻¹' D
                    U ⊆ O ∧
                    IsOpen V ∧ IsOpen W ∧ V ⊆ W ∧ W ⊆ U ∧
                    ((∃ a, i = .inl a) → W = U) ∧
                    ((∃ s, i = .inr s) → W = V) ∧
                    volume.restrict V = volume.restrict U ∧
                    volume.restrict W = volume.restrict U ∧
                    α '' W ⊆ D ∧ Set.MapsTo (q ∘ α) W (nativeEndRegion G e) ∧
                    ContDiffOn ℝ ∞ height U ∧
                    MapsTo height U (Ioo (5 / 2 : ℝ) (129 / 32)) ∧
                    EqOn (fun z => (θ (q (α z))).1) height W ∧
                    (∀ z ∈ W, actualCompletedHeight disk (q (α z)).val ∈ Set.Ioo (5 / 2) (129 / 32) ∧
                      ∀ k : ℕ, 3 ≤ k →
                        actualCompletedHeight disk (q (α z)).val + ((k - 3 : ℕ) : ℝ) ∈
                          Set.Ioo ((k : ℝ) - 1) ((k : ℝ) + 2)) ∧
                    ∀ (t₀ N₀ dIdx : ℕ → ℕ) (aBase : ℕ)
                      (a : ℕ → S.Configuration) (Aend : ℕ → H), (∀ n, Phys (a n) (Aend n)) →
                    let len := fun n : ℕ => n + 1
                    let mass := fun (x : S.Configuration) (p : P) => ∑ j, ‖x.val j p‖ ^ 2
                    (∀ n, n + len n + 12 + len n ^ 6 ≤ N₀ n) →
                    (∀ n, (∫ p in {p : P | ((N₀ n - len n - 4 : ℕ) : ℝ) ≤ actualCompletedHeight disk p.val},
                      mass (a n) p ∂S.measure) ≤ (1/4 : ℝ)^n) →
                    (∀ n, n ≤ dIdx n) →
                    (∀ n, aBase ≤ dIdx n) →
                    let j₀ := fun n => N₀ (dIdx n) - len (dIdx n) - 3
                    (∀ n, j₀ n ≤ t₀ n ∧ t₀ n + 4 ≤ N₀ (dIdx n)) →
                    let σ := fun n => (↑(dIdx n + 1 : ℕ) : ℝ)
                    Tendsto (fun n => σ n • (y n).val) atTop (𝓝 0) →
              let s := fun n => ((t₀ n - 3 : ℕ) : ℝ)
              let Q := q ∘ α
              let Q₀ := q₀ ∘ α
              let π₀ := fun (n : ℕ) (z : E4) => ((θ (Q z)).1 + s n, (θ (Q z)).2)
              let χ := fun (n : ℕ) (z : E4) => ((π₀ n z).1, st (π₀ n z).2)
              ∀ f : ℕ → P → P,
              (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) Uend) →
              (∀ n (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
                ∀ hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk),
                  (f n (ASDGeometry.endPoint S.completion e z hz)).val =
                    ASDGeometry.openEndMap (d := disk) e
                      (originalCylinderTimeShift (s n) (Nat.cast_nonneg _) z)) →
              ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
                (∀ q : Quaternion ℝ,
                  ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
                  ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
                  ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
                (∀ A : Matrix2, φ A =
                  (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
              ∀ F₀ : ℕ → Fin 4 → E4 → ASDAdjoint.AdjointModel,
                (∀ n, ∀ᵐ z ∂(volume.restrict (Metric.closedBall 0 (1 / 4))), ∀ j,
                  F₀ n j z = t • ∑ k : Fin 4, (L (eᵢ j)).ofLp k • A n k (α z)) →
              let band := {p : P | p ∈ Uend ∧ 5 / 2 < actualCompletedHeight disk p.val ∧
                actualCompletedHeight disk p.val < 129 / 32}
              ∀ B : ℕ → H, (∀ n, Phys (y n) (B n)) →
                (∀ n, ∀ p ∈ band, B n p =
                  originalActualAdjointTensorPullback S.bundle S.adjoint e (f n) (Aend (dIdx n)) p) →
                let Aq := fun n j z => φ (ASDAdjoint.modelMatrix (F₀ n j z))
                (∀ n i, ContinuousOn (Aq n i) O) →
              ∀ (Zcost Ycost : ℕ → H) (c₁ : ℕ → ℝ),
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
                let Cend := S.boundary e
                let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
                let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
                  Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
                    (GaugeGeometry.tangentFormToSU2 (𝓡 3) Cend.val Cend.property.1 p.2 (v₀ p.2 j)))
                let toQ := φ.comp SU2HilbertTrace.toMatrix
                let pos (t : ℝ) : Completion.PositiveTime :=
                  ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
                let row (T : ASDAdjoint.CovariantTensor Bundle₀ 1) (p : ℝ × Y) :=
                  actualEndRankOneCoefficients Bundle₀ e (ν : ℝ) 1 T (p.2, pos p.1)
                let Xend (T : ASDAdjoint.CovariantTensor Bundle₀ 1) (p : ℝ × Y) :
                    PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
                  WithLp.toLp 2 (fun i : Fin 4 => toQ (row T p i))
                let B' := fun k p => toQ (b₀ k p)
                let A' := fun (A : ASDAdjoint.CovariantTensor Bundle₀ 1) k p => B' k p + Xend A p k
                let _dir := fun (j : Fin 4) (f : E4 → Quaternion ℝ) z => fderiv ℝ f z (eᵢ j)
                (∀ n, ∀ p ∈ band, Ycost n p =
                  c₁ n • originalActualAdjointTensorPullback S.bundle S.adjoint e (f n) (Zcost n) p) →
                ∀ (J₀ : E4 ≃L[ℝ] F)
                  (g' : ℕ × ℕ → E4 → Quaternion ℝ) (qOrig : ℕ → ℝ → ℝ) (ε₀ : ℝ),
                let s' := fun z => (θ (Q z)).1
                let enc := fun p : ℝ × Y => J₀.symm (p.1, st p.2)
                let g₁ := fun n => g' (aBase, dIdx n)
                let Q₁ := fun n => qOrig (dIdx n)
                let _ramp := fun n z => qOrig (dIdx n) (s' z + (t₀ n : ℝ) - 3)
                let V₁ := fun n (p : F) =>
                  (1 - Q₁ n p.1) • (ε₀ • g₁ n (J₀.symm p)) + Q₁ n p.1 • (1 : Quaternion ℝ)
                let G₁ := fun n p => ‖V₁ n p‖⁻¹ • V₁ n p
                (Measure.QuasiMeasurePreserving Q (volume.restrict W) S.measure →
                  Set.EqOn Q Q₀ W → MapsTo Q W Uend →
                  (∀ n, ∀ z ∈ W, f n (Q₀ z) ∈ Uend ∧ θ (f n (Q₀ z)) = π₀ n z) →
                  (∀ n, ∀ᵐ z ∂volume.restrict W,
                    let p := χ n z
                    DifferentiableAt ℝ (G₁ n) p ∧
                    (∀ k, fderiv ℝ (G₁ n) p (E k (π₀ n z).2) + B' k (π₀ n z) * G₁ n p -
                      G₁ n p * A' (Aend (dIdx n)) k (π₀ n z) + Xend (Zcost n) (π₀ n z) k * G₁ n p = 0))) →
                    ∀ Good : H → ℝ → ℝ → ℝ →
                      (ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) → Prop,
                    universalMovingTest S e φ Good →
                    ∀ (b' : ℕ → ℝ) (err : ℕ × ℕ → ℝ)
                      (vrow : ℕ × ℕ → ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)),
                    (∀ m ≥ aBase, ∀ j : ℕ, aBase + 2 ≤ j → j + 4 ≤ N₀ m →
                      (aBase : ℝ) ≤ (j : ℝ) - 1 ∧ (j : ℝ) + 2 ≤ b' m ∧
                      Good (Aend m) (aBase : ℝ) (b' m) (err (aBase, m)) (vrow (aBase, m))) →
                  S.order = 4 →
                  ∀ y' : ℕ → S.Configuration, (∀ n, Phys (y' n) (Ycost n)) →
                  ∀ ε : ℝ, |ε| = 1 →
                  let A₀ := fun (n : ℕ) (j : Fin 4) (z : E4) =>
                    t • ∑ k : Fin 4, (L (eᵢ j)).ofLp k • A n k (α z)
                  (∃ J₁ : ℕ → Fin 4 → Jet 2, ∀ n,
                    (∀ j, weakJet (J₁ n j)) ∧
                    (∀ j, (fun z => (J₁ n j).1 z) =ᵐ[μ] A₀ n j) ∧
                    let K := fun z => nativePairRead
                      (curvatureRow (fun j => (J₁ n j).1 z) (fun i j => (J₁ n j).2 i z))
                    (∀ᵐ z ∂μ, ∀ p : Fin 6, K z p +
                      ε • (∑ q : Fin 6, physicalHodgeCoefficient (Glocal z) p q • K z q) = 0)) →
                  ∀ Φ κ : ℕ → ℕ, StrictMono Φ → StrictMono κ → (∀ i, aBase ≤ Φ i) →
                  dIdx = Φ ∘ κ →
                  let Dend := fun n : ℕ =>
                    let m₀ := ((volume : Measure ℝ).restrict (Icc (aBase : ℝ) (b' (dIdx n)))).prod (endBaseVolume K ν e)
                    ∫ p in {p : ℝ × Y | |p.1 - (t₀ n : ℝ)| ≤ 2}, ‖(vrow (aBase, dIdx n) p).2‖ ^ 2 ∂m₀
                  Tendsto Dend atTop (𝓝 0) →
                  Tendsto (fun n => (σ n)^2 * Dend n) atTop (𝓝 0) →
                  (ε₀ = 1 ∨ ε₀ = -1) → c₁ = σ →
                  let cutoff := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
                  qOrig = (fun (m : ℕ) (t : ℝ) =>
                    (∑ k ∈ Finset.range (m + 1), cutoff (t - (((N₀ m - (m + 1) - 3 : ℕ) : ℝ) + (k : ℝ)) + 3)) /
                      ((m + 1 : ℕ) : ℝ)) →
                  ∀ raw : ℕ × ℕ → E4 → ℍᵣ,
                  (∀ n p, raw n (enc p) = (vrow n p).1) →
                  (∀ n : ℕ × ℕ,
                        ∀ (V : Set E4) (χ : E4 → E4) (A : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
                          (F Y : E4 → Quaternion ℝ), IsOpen V →
                          (∀ z ∈ V, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
                          (∀ u : Quaternion ℝ, ContinuousOn (fun z => A z u) V) →
                          ContinuousOn F V → ContinuousOn Y V →
                          (∀ z ∈ V, ‖Y z‖ = 1) →
                          (∀ᵐ z ∂volume.restrict V,
                            F z = A z (raw n (χ z)) * (Y z)⁻¹) →
                          ContinuousOn (g' n ∘ χ) V ∧
                          ContinuousOn (g' n) (χ '' V) ∧
                          (g' n =ᵐ[volume.restrict (χ '' V)] raw n) ∧
                          ∀ z ∈ V,
                            A z (g' n (χ z)) = F z * Y z ∧
                            ‖g' n (χ z)‖ = ‖F z‖ ∧
                            (F z ≠ 0 →
                              (‖F z‖⁻¹ • F z) * Y z =
                                ‖A z (g' n (χ z))‖⁻¹ • A z (g' n (χ z)))) →
                  (∀ n ≥ aBase, ∀ k : ℕ, aBase + 1 ≤ k → k + 3 ≤ N₀ n →
                    ∀ t : ℝ, (k : ℝ) ≤ t → t ≤ (k : ℝ) + 1 → ∀ y : Y,
                      1 / 2 ≤ ‖g' (aBase, n) (enc (t, y))‖ ∧ ‖g' (aBase, n) (enc (t, y))‖ ≤ 2) →
                  (∀ i,
                    let Q := qOrig (Φ i)
                    let H := fun t y => (1 - Q t) • (ε₀ • g' (aBase, Φ i) (enc (t, y))) + Q t • (1 : ℍᵣ)
                    let p := fun t y => ‖H t y‖⁻¹ • H t y
                    ContDiff ℝ ∞ Q ∧
                    (∀ t : ℝ, (aBase : ℝ) + 1 ≤ t → ∀ y : Y,
                      5 / 32 ≤ ‖H t y‖ ^ 2 ∧ ‖H t y‖ ≤ 2 ∧ ‖p t y‖ = 1)) →
                  (∀ ρ : ℕ → ℕ, StrictMono ρ →
                      ∀ Z : Set (Completion.Ambient disk), base i ∈ interior Z →
                        ¬ (∀ j : Fin (S.order - 1 + 1), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
                          N ≤ m → N ≤ n →
                          eLpNorm (fun p => (y' (ρ m)).val j p - (y' (ρ n)).val j p)
                            2 (S.measure.restrict ((fun p : P => p.val) ⁻¹' Z)) < ENNReal.ofReal ε)) → False) := by
  intro K disk ν omega S
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro P Bundle₀ J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro H Phys G I chartAt base ctr trivAt valid Amb X hG hflat hν e c hc j dEnd Uend
  obtain ⟨θ, hm, hθ, hU, hcont, chooseSample⟩ :=
    OriginalNoAuxiliaryWindowHasToBeSelectedForTheLastPhysicalTable.no_auxiliary_window_has_to_be_selected_for_the_last_physical_table S hG hflat hν e c hc
  refine ⟨θ, hm, hθ, hU, hcont, ?_⟩
  intro m X₀ Y₀ ι Fend p hp
  obtain ⟨hheight, hrange, windows⟩ := chooseSample p hp
  refine ⟨hheight, hrange, ?_⟩
  intro i hi L t R α haxis hR hvalid ht hα hball charts read coord c₀ Ω Wphys D d ord
    above hdeck mid hmid
  obtain ⟨O, height, hO, hzero, hsmall, hsourceBall, hdomain, chooseScale⟩ :=
    windows i hi L t R α haxis hR hvalid ht hα hball hdeck hmid
  refine ⟨O, height, hO, hzero, hsmall, hsourceBall, hdomain, ?_⟩
  intro ht₁ Y F st E eᵢ y Fraw sgn g A D₀ hraw P₀ Glocal hId hsmooth hpd hrows Z₀
  obtain ⟨Pscale, htL, heq, himage, hsource, hd, hpos, hW,
      q₀, q, hread, hEqOn, hq, hmap, hdmeas, hdnn, hDae,
      Γ, hfin, hgroup, hpres, hΩ, hstable, horbit,
      hterm, hden, hone, hdensity, hdensityPos, C, hC,
      split, he, hnull, ρ, hρ, hUO, hv, hw, hvw, hwu,
      hreg, hsing, hμv, hμw, hD, hmaps, hdiff, hband, htime, hslabs, tables⟩ :=
    chooseScale ht₁ y Fraw sgn g A D₀ hraw hId hsmooth hpd hrows
  let _ : Fintype Γ := hfin
  refine ⟨Pscale, htL, heq, himage, hsource, hd, hpos, hW,
    q₀, q, hread, hEqOn, hq, hmap, hdmeas, hdnn, hDae,
    Γ, hfin, hgroup, hpres, hΩ, hstable, horbit,
    hterm, hden, hone, hdensity, hdensityPos, C, hC, ?_⟩
  refine ⟨split, ?_⟩
  intro Z
  refine ⟨he, hnull, ρ, hρ, ?_⟩
  intro U V W
  refine ⟨hUO, hv, hw, hvw, hwu, hreg, hsing, hμv, hμw, hD, hmaps,
    hdiff, hband, htime, hslabs, ?_⟩
  intro t₀ N₀ dIdx aBase a Aend ha len mass hN hmass hidx hbase j₀ hj σ hy
    s Q Q₀ π₀ χ f hf hshift ρ₀ φ hρ₀ hφ F₀ hF band B hB hpull Aq hAq
    Zcost Ycost c₁
    Cend v₀ b₀ toQ pos row Xend B' A' dir hcost J₀ g' qOrig ε₀
    s' enc g₁ Q₁ ramp V₁ G₁ hmove Good htest b' err vrow hgood
  obtain ⟨Bc, frame, hs, hcurv, hχ, hframe, hπ, hMatrix, _, htable, hlate, hstrong⟩ :=
    tables t₀ N₀ dIdx aBase a Aend ha hN hmass hidx hbase hj hy
      f hf hshift ρ₀ φ hρ₀ hφ F₀ hF B hB hpull hAq Zcost Ycost c₁ hcost
      J₀ g' qOrig ε₀ hmove Good htest b' err vrow hgood
  intro hOrder y' hPhys ε hε A₀ hjets Φ κ hΦ hκ haΦ hidxEq Dend hDend hscaled
    hε₀ hc₁ cutoff hformula raw henc hglobal hnorm hsafe hbad
  have hreadEq : read = (fun j : I => Sum.elim
      (fun (a : P) (H : ASDAdjoint.CovariantTensor Bundle₀ 1) (z : X) =>
        (continuousMultilinearCurryFin1 ℝ X ASDAdjoint.AdjointModel).symm
          (anchoredHomRead ASDAdjoint.AdjointModel a H z))
      (fun s (H : ASDAdjoint.CovariantTensor Bundle₀ 1) =>
        originalActualOffAxisCoverTensor Bundle₀ J (S.atlas.charts s) 1 H) j) := by
    funext j
    cases j <;> rfl
  change
    (let W₀ := fun n z => ε₀ • frame z (g' (aBase, dIdx n) (enc (π₀ n z)));
    let V₀ := fun n z => (1 - ramp n z) • W₀ n z + ramp n z • (1 : Quaternion ℝ);
    let test := fun n z => ‖V₀ n z‖⁻¹ • V₀ n z;
    ∀ n, ∀ᵐ z ∂volume.restrict V,
      DifferentiableAt ℝ (test n) z → ‖test n z‖ = 1 → ∀ l : Fin 4,
      matrixRead (read i (Ycost n) (α z) (fun _ => t • L (eᵢ l))) =
        ρ₀ (c₁ n • (-((fderiv ℝ (test n) z (eᵢ l) +
          Bc l z * test n z - test n z * φ (matrixRead (F₀ n l z))) *
            star (test n z))))) at hMatrix
  rw [hreadEq] at hMatrix
  subst c₁
  subst qOrig
  subst dIdx
  exact OriginalTheLastPhysicalTableAlreadyContradictsEscapeInItsOwnWindow.the_last_physical_table_already_contradicts_escape_in_its_own_window
    S hG (lt_trans Nat.zero_lt_one hν) hOrder i L t R α haxis hsourceBall ht hα hball hdomain
    y' Ycost hPhys ρ₀ φ hρ₀ hφ split U Metric.isOpen_ball (Metric.mem_ball_self hρ)
    O hO hUO ε hε Glocal (fun z => (∑ δ : Γ, d ((δ.val.1.toHomeomorph).symm (α z))) /
      (∑ δ : Γ, d ((δ.val.1.toHomeomorph).symm (α 0))))
    (hsmooth.mono hUO) (fun z hz => hpd z (hUO hz)) (hdensity.mono hUO) hId hone
    A (hUO.trans hsmall) F₀ hF hv hjets (fun z hz => hdensityPos z (hUO hz))
    W hvw hwu hμv Y (endBaseVolume K ν e) aBase b' N₀ Φ κ t₀ π₀ vrow
    hΦ hκ haΦ hN hDend hscaled ε₀ hε₀ height s' htime hdiff hband hw enc raw g'
    henc hglobal hj hnorm hsafe
    ⟨Bc, frame, hs, hcurv, hχ, hframe, hπ, hMatrix, htable, hlate, hstrong⟩ hbad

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
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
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
          let _read := fun (i : P ⊕ Completion.Surface disk) (h : H) (z : E4) => Sum.elim
            (fun a : P => (continuousMultilinearCurryFin1 ℝ E4 ASDAdjoint.AdjointModel).symm
              (anchoredHomRead ASDAdjoint.AdjointModel a h z))
            (fun s => originalActualOffAxisCoverTensor Bundle₀ J (S.atlas.charts s) 1 h z) i
          let coord := fun a : P => extChartAt (𝓡 4) a
          let c₀ := ctr i
          let Ω := Metric.ball c₀ R
          let Wphys : Set P := Sum.elim
            (fun a : P => (coord a).source ∩ ((coord a) ⁻¹' Ω))
            (fun s => {p : P | p.val ∈ (charts s).chart.chart.target ∧
              dist ((charts s).chart.chart.symm p.val) c₀ < R}) i
          let D := Sum.elim (fun a : P => (coord a).target)
            (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) i
          let d := Sum.elim (fun a : P => AdjointCoordinateDensity.density G S.metricData.metric a)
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
          ∃ O : Set (Model 4), ∃ height : Model 4 → ℝ,
          IsOpen O ∧ 0 ∈ O ∧ O ⊆ Metric.closedBall 0 (1 / 4) ∧
          Metric.closedBall (ctr i) R ⊆
            Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
              (fun s => ASDGeometry.uniformizingSource G ν (chartAt s)) i ∧
          (∀ a : P, i = .inl a →
            Metric.closedBall (ctr i) R ⊆ AdjointTensorChartReadout.chartDomain Bundle₀ J a) ∧
          (t < 1 →
        let Y := EndBase K e
        let F := ℝ × Model 3
        let st := fun y : Y =>
          stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
        let E : Fin 4 → Y → F :=
          Fin.cons (fun _ => (1, 0)) (fun k y =>
            (0, mfderiv (𝓡 3) (𝓡 3) st y
              (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
        let eᵢ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
        ∀ (y : ℕ → S.Configuration) (Fraw : ℕ → ASDClosedGraph.TwoForm S.bundle)
          (sgn : ℝ) (g : E4 → Matrix (Fin 4) (Fin 4) ℝ)
          (A : ℕ → Fin 4 → E4 → ASDAdjoint.AdjointModel)
          (D₀ : ℕ → Fin 4 → Fin 4 → E4 → ASDAdjoint.AdjointModel),
        SameFullPhysicalInput S y Fraw hG i R sgn g A D₀ →
          let P₀ := Matrix.of (fun i j : Fin 4 => (L (eᵢ j)) i)
          let Glocal := fun z => P₀ᵀ * (g (α z) * P₀)
          Glocal 0 = 1 → ContDiffOn ℝ ∞ Glocal O → (∀ z ∈ O, (Glocal z).PosDef) →
              SameOriginalChartRows S y i R A →
          let Z₀ := {z : Model 4 | ASDGeometry.normalProjection z = 0}
          ∃ Pscale : Model 4 ≃L[ℝ] Model 4,
            (∀ z, Pscale z = t • L z) ∧
            α = actualAffineCoordinateEquiv c₀ Pscale ∧
            α '' O ⊆ Ω ∧
            (∀ z ∈ O, α z ∈ D ↔ ((∃ a, i = .inl a) ∨ z ∉ Z₀)) ∧
          ContinuousOn d (Metric.closedBall c₀ (R / 2)) ∧
          (∀ y ∈ Metric.closedBall c₀ (R / 2), 0 < d y) ∧
          MeasurableSet Wphys ∧
          ∃ q₀ q : Model 4 → P,
            (Sum.elim (fun a : P => q₀ = (coord a).symm)
              (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
                q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z) i) ∧
            Set.EqOn q q₀ D ∧ Measurable q ∧
            Measure.map q ((volume.restrict Ω).withDensity (fun z => ENNReal.ofReal (d z))) =
              S.measure.restrict Wphys ∧
        AEMeasurable d (volume.restrict Ω) ∧
        (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, 0 ≤ d y) ∧
        (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, y ∈ D) ∧
          ∃ (Γ : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
              (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (hfin : Fintype Γ),
            letI : Fintype Γ := hfin
            let action := fun γ : Γ => γ.val.1.toHomeomorph
            (∀ δ γ : Γ, ∀ y : Model 4, action δ (action γ y) = action (δ * γ) y) ∧
            (∀ δ, MeasurePreserving (action δ) volume volume) ∧
            (∀ δ, action δ '' Ω = Ω) ∧
            (∀ δ, MapsTo (action δ) D D) ∧
            (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, action δ y = z) ∧
            let D₁ := fun z : Model 4 => ∑ δ : Γ, d ((action δ).symm (α z))
            let density := fun z => D₁ z / D₁ 0
            (∀ δ, ContDiffOn ℝ ∞ (fun z => d ((action δ).symm (α z))) O) ∧
            0 < D₁ 0 ∧ density 0 = 1 ∧ ContDiffOn ℝ ∞ density O ∧ (∀ z ∈ O, 0 < density z) ∧
            ∃ C : ℝ≥0∞, C ≠ (⊤ : ℝ≥0∞) ∧
                ∃ split : X ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ),
                  let Z := {z : X | (WithLp.ofLp (split z)).2 = 0}
                  Z = Z₀ ∧ volume Z = 0 ∧
                  ∃ ρ : ℝ, 0 < ρ ∧
                    let U := Metric.ball (0 : X) ρ
                    let V := U \ Z
                    let W := U ∩ α ⁻¹' D
                    U ⊆ O ∧
                    IsOpen V ∧ IsOpen W ∧ V ⊆ W ∧ W ⊆ U ∧
                    ((∃ a, i = .inl a) → W = U) ∧
                    ((∃ s, i = .inr s) → W = V) ∧
                    volume.restrict V = volume.restrict U ∧
                    volume.restrict W = volume.restrict U ∧
                    α '' W ⊆ D ∧ Set.MapsTo (q ∘ α) W (nativeEndRegion G e) ∧
                    ContDiffOn ℝ ∞ height U ∧
                    MapsTo height U (Ioo (5 / 2 : ℝ) (129 / 32)) ∧
                    EqOn (fun z => (θ (q (α z))).1) height W ∧
                    (∀ z ∈ W, actualCompletedHeight disk (q (α z)).val ∈ Set.Ioo (5 / 2) (129 / 32) ∧
                      ∀ k : ℕ, 3 ≤ k →
                        actualCompletedHeight disk (q (α z)).val + ((k - 3 : ℕ) : ℝ) ∈
                          Set.Ioo ((k : ℝ) - 1) ((k : ℝ) + 2)) ∧
                    ∀ (t₀ N₀ dIdx : ℕ → ℕ) (aBase : ℕ)
                      (a : ℕ → S.Configuration) (Aend : ℕ → H), (∀ n, Phys (a n) (Aend n)) →
                    let len := fun n : ℕ => n + 1
                    let mass := fun (x : S.Configuration) (p : P) => ∑ j, ‖x.val j p‖ ^ 2
                    (∀ n, n + len n + 12 + len n ^ 6 ≤ N₀ n) →
                    (∀ n, (∫ p in {p : P | ((N₀ n - len n - 4 : ℕ) : ℝ) ≤ actualCompletedHeight disk p.val},
                      mass (a n) p ∂S.measure) ≤ (1/4 : ℝ)^n) →
                    (∀ n, n ≤ dIdx n) →
                    (∀ n, aBase ≤ dIdx n) →
                    let j₀ := fun n => N₀ (dIdx n) - len (dIdx n) - 3
                    (∀ n, j₀ n ≤ t₀ n ∧ t₀ n + 4 ≤ N₀ (dIdx n)) →
                    let σ := fun n => (↑(dIdx n + 1 : ℕ) : ℝ)
                    Tendsto (fun n => σ n • (y n).val) atTop (𝓝 0) →
              let s := fun n => ((t₀ n - 3 : ℕ) : ℝ)
              let Q := q ∘ α
              let Q₀ := q₀ ∘ α
              let π₀ := fun (n : ℕ) (z : E4) => ((θ (Q z)).1 + s n, (θ (Q z)).2)
              let χ := fun (n : ℕ) (z : E4) => ((π₀ n z).1, st (π₀ n z).2)
              ∀ f : ℕ → P → P,
              (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) Uend) →
              (∀ n (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
                ∀ hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk),
                  (f n (ASDGeometry.endPoint S.completion e z hz)).val =
                    ASDGeometry.openEndMap (d := disk) e
                      (originalCylinderTimeShift (s n) (Nat.cast_nonneg _) z)) →
              ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
                (∀ q : Quaternion ℝ,
                  ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
                  ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
                  ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
                (∀ A : Matrix2, φ A =
                  (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
              ∀ F₀ : ℕ → Fin 4 → E4 → ASDAdjoint.AdjointModel,
                (∀ n, ∀ᵐ z ∂(volume.restrict (Metric.closedBall 0 (1 / 4))), ∀ j,
                  F₀ n j z = t • ∑ k : Fin 4, (L (eᵢ j)).ofLp k • A n k (α z)) →
              let band := {p : P | p ∈ Uend ∧ 5 / 2 < actualCompletedHeight disk p.val ∧
                actualCompletedHeight disk p.val < 129 / 32}
              ∀ B : ℕ → H, (∀ n, Phys (y n) (B n)) →
                (∀ n, ∀ p ∈ band, B n p =
                  originalActualAdjointTensorPullback S.bundle S.adjoint e (f n) (Aend (dIdx n)) p) →
                let Aq := fun n j z => φ (ASDAdjoint.modelMatrix (F₀ n j z))
                (∀ n i, ContinuousOn (Aq n i) O) →
              ∀ (Zcost Ycost : ℕ → H) (c₁ : ℕ → ℝ),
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
                let Cend := S.boundary e
                let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
                let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
                  Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
                    (GaugeGeometry.tangentFormToSU2 (𝓡 3) Cend.val Cend.property.1 p.2 (v₀ p.2 j)))
                let toQ := φ.comp SU2HilbertTrace.toMatrix
                let pos (t : ℝ) : Completion.PositiveTime :=
                  ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
                let row (T : ASDAdjoint.CovariantTensor Bundle₀ 1) (p : ℝ × Y) :=
                  actualEndRankOneCoefficients Bundle₀ e (ν : ℝ) 1 T (p.2, pos p.1)
                let Xend (T : ASDAdjoint.CovariantTensor Bundle₀ 1) (p : ℝ × Y) :
                    PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
                  WithLp.toLp 2 (fun i : Fin 4 => toQ (row T p i))
                let B' := fun k p => toQ (b₀ k p)
                let A' := fun (A : ASDAdjoint.CovariantTensor Bundle₀ 1) k p => B' k p + Xend A p k
                let _dir := fun (j : Fin 4) (f : E4 → Quaternion ℝ) z => fderiv ℝ f z (eᵢ j)
                (∀ n, ∀ p ∈ band, Ycost n p =
                  c₁ n • originalActualAdjointTensorPullback S.bundle S.adjoint e (f n) (Zcost n) p) →
                ∀ (J₀ : E4 ≃L[ℝ] F)
                  (g' : ℕ × ℕ → E4 → Quaternion ℝ) (qOrig : ℕ → ℝ → ℝ) (ε₀ : ℝ),
                let s' := fun z => (θ (Q z)).1
                let enc := fun p : ℝ × Y => J₀.symm (p.1, st p.2)
                let g₁ := fun n => g' (aBase, dIdx n)
                let Q₁ := fun n => qOrig (dIdx n)
                let _ramp := fun n z => qOrig (dIdx n) (s' z + (t₀ n : ℝ) - 3)
                let V₁ := fun n (p : F) =>
                  (1 - Q₁ n p.1) • (ε₀ • g₁ n (J₀.symm p)) + Q₁ n p.1 • (1 : Quaternion ℝ)
                let G₁ := fun n p => ‖V₁ n p‖⁻¹ • V₁ n p
                (Measure.QuasiMeasurePreserving Q (volume.restrict W) S.measure →
                  Set.EqOn Q Q₀ W → MapsTo Q W Uend →
                  (∀ n, ∀ z ∈ W, f n (Q₀ z) ∈ Uend ∧ θ (f n (Q₀ z)) = π₀ n z) →
                  (∀ n, ∀ᵐ z ∂volume.restrict W,
                    let p := χ n z
                    DifferentiableAt ℝ (G₁ n) p ∧
                    (∀ k, fderiv ℝ (G₁ n) p (E k (π₀ n z).2) + B' k (π₀ n z) * G₁ n p -
                      G₁ n p * A' (Aend (dIdx n)) k (π₀ n z) + Xend (Zcost n) (π₀ n z) k * G₁ n p = 0))) →
                    ∀ Good : H → ℝ → ℝ → ℝ →
                      (ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) → Prop,
                    universalMovingTest S e φ Good →
                    ∀ (b' : ℕ → ℝ) (err : ℕ × ℕ → ℝ)
                      (vrow : ℕ × ℕ → ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)),
                    (∀ m ≥ aBase, ∀ j : ℕ, aBase + 2 ≤ j → j + 4 ≤ N₀ m →
                      (aBase : ℝ) ≤ (j : ℝ) - 1 ∧ (j : ℝ) + 2 ≤ b' m ∧
                      Good (Aend m) (aBase : ℝ) (b' m) (err (aBase, m)) (vrow (aBase, m))) →
                  S.order = 4 →
                  ∀ y' : ℕ → S.Configuration, (∀ n, Phys (y' n) (Ycost n)) →
                  ∀ ε : ℝ, |ε| = 1 →
                  let A₀ := fun (n : ℕ) (j : Fin 4) (z : E4) =>
                    t • ∑ k : Fin 4, (L (eᵢ j)).ofLp k • A n k (α z)
                  (∃ J₁ : ℕ → Fin 4 → Jet 2, ∀ n,
                    (∀ j, weakJet (J₁ n j)) ∧
                    (∀ j, (fun z => (J₁ n j).1 z) =ᵐ[μ] A₀ n j) ∧
                    let K := fun z => nativePairRead
                      (curvatureRow (fun j => (J₁ n j).1 z) (fun i j => (J₁ n j).2 i z))
                    (∀ᵐ z ∂μ, ∀ p : Fin 6, K z p +
                      ε • (∑ q : Fin 6, physicalHodgeCoefficient (Glocal z) p q • K z q) = 0)) →
                  ∀ Φ κ : ℕ → ℕ, StrictMono Φ → StrictMono κ → (∀ i, aBase ≤ Φ i) →
                  dIdx = Φ ∘ κ →
                  let Dend := fun n : ℕ =>
                    let m₀ := ((volume : Measure ℝ).restrict (Icc (aBase : ℝ) (b' (dIdx n)))).prod (endBaseVolume K ν e)
                    ∫ p in {p : ℝ × Y | |p.1 - (t₀ n : ℝ)| ≤ 2}, ‖(vrow (aBase, dIdx n) p).2‖ ^ 2 ∂m₀
                  Tendsto Dend atTop (𝓝 0) →
                  Tendsto (fun n => (σ n)^2 * Dend n) atTop (𝓝 0) →
                  (ε₀ = 1 ∨ ε₀ = -1) → c₁ = σ →
                  let cutoff := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
                  qOrig = (fun (m : ℕ) (t : ℝ) =>
                    (∑ k ∈ Finset.range (m + 1), cutoff (t - (((N₀ m - (m + 1) - 3 : ℕ) : ℝ) + (k : ℝ)) + 3)) /
                      ((m + 1 : ℕ) : ℝ)) →
                  ∀ raw : ℕ × ℕ → E4 → ℍᵣ,
                  (∀ n p, raw n (enc p) = (vrow n p).1) →
                  (∀ n : ℕ × ℕ,
                        ∀ (V : Set E4) (χ : E4 → E4) (A : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
                          (F Y : E4 → Quaternion ℝ), IsOpen V →
                          (∀ z ∈ V, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
                          (∀ u : Quaternion ℝ, ContinuousOn (fun z => A z u) V) →
                          ContinuousOn F V → ContinuousOn Y V →
                          (∀ z ∈ V, ‖Y z‖ = 1) →
                          (∀ᵐ z ∂volume.restrict V,
                            F z = A z (raw n (χ z)) * (Y z)⁻¹) →
                          ContinuousOn (g' n ∘ χ) V ∧
                          ContinuousOn (g' n) (χ '' V) ∧
                          (g' n =ᵐ[volume.restrict (χ '' V)] raw n) ∧
                          ∀ z ∈ V,
                            A z (g' n (χ z)) = F z * Y z ∧
                            ‖g' n (χ z)‖ = ‖F z‖ ∧
                            (F z ≠ 0 →
                              (‖F z‖⁻¹ • F z) * Y z =
                                ‖A z (g' n (χ z))‖⁻¹ • A z (g' n (χ z)))) →
                  (∀ n ≥ aBase, ∀ k : ℕ, aBase + 1 ≤ k → k + 3 ≤ N₀ n →
                    ∀ t : ℝ, (k : ℝ) ≤ t → t ≤ (k : ℝ) + 1 → ∀ y : Y,
                      1 / 2 ≤ ‖g' (aBase, n) (enc (t, y))‖ ∧ ‖g' (aBase, n) (enc (t, y))‖ ≤ 2) →
                  (∀ i,
                    let Q := qOrig (Φ i)
                    let H := fun t y => (1 - Q t) • (ε₀ • g' (aBase, Φ i) (enc (t, y))) + Q t • (1 : ℍᵣ)
                    let p := fun t y => ‖H t y‖⁻¹ • H t y
                    ContDiff ℝ ∞ Q ∧
                    (∀ t : ℝ, (aBase : ℝ) + 1 ≤ t → ∀ y : Y,
                      5 / 32 ≤ ‖H t y‖ ^ 2 ∧ ‖H t y‖ ≤ 2 ∧ ‖p t y‖ = 1)) →
                  (∀ ρ : ℕ → ℕ, StrictMono ρ →
                      ∀ Z : Set (Completion.Ambient disk), base i ∈ interior Z →
                        ¬ (∀ j : Fin (S.order - 1 + 1), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
                          N ≤ m → N ≤ n →
                          eLpNorm (fun p => (y' (ρ m)).val j p - (y' (ρ n)).val j p)
                            2 (S.measure.restrict ((fun p : P => p.val) ⁻¹' Z)) < ENNReal.ofReal ε)) → False) := no_escape_remains_after_reading_the_very_same_chosen_window.{u}

end KnotHolonomy.ProofExecution20261113.OriginalNoEscapeRemainsAfterReadingTheVerySameChosenWindow
