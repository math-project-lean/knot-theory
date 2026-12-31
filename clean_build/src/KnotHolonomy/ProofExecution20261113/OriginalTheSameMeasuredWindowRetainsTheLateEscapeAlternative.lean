import KnotHolonomy.ProofExecution20261113.OriginalTheActualThirdRowAndTheWeakPairShareEveryWindow
import KnotHolonomy.ProofExecution20261113.OriginalTheLateScaleAndTheMeasuredColumnsGiveExactlyTheEscapeBranch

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameMeasuredWindowRetainsTheLateEscapeAlternative

universe u

theorem the_same_measured_window_retains_the_late_escape_alternative :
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
          let read := fun (i : P ⊕ Completion.Surface disk) (h : H) (z : E4) => Sum.elim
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
          ∀ T : Set (Model 4), IsOpen T → 0 ∈ T → T ⊆ Metric.closedBall 0 (1 / 4) →
          t < 1 →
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
          Glocal 0 = 1 → ContDiffOn ℝ ∞ Glocal T → (∀ z ∈ T, (Glocal z).PosDef) →
              SameOriginalChartRows S y i R A →
          let Z₀ := {z : Model 4 | ASDGeometry.normalProjection z = 0}
          ∃ Pscale : Model 4 ≃L[ℝ] Model 4,
            (∀ z, Pscale z = t • L z) ∧
            α = actualAffineCoordinateEquiv c₀ Pscale ∧
            α '' T ⊆ Ω ∧
            (∀ z ∈ T, α z ∈ D ↔ ((∃ a, i = .inl a) ∨ z ∉ Z₀)) ∧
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
            let O := fun γ : Γ => γ.val.1.toHomeomorph
            (∀ δ γ : Γ, ∀ y : Model 4, O δ (O γ y) = O (δ * γ) y) ∧
            (∀ δ, MeasurePreserving (O δ) volume volume) ∧
            (∀ δ, O δ '' Ω = Ω) ∧
            (∀ δ, MapsTo (O δ) D D) ∧
            (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z) ∧
            let D₁ := fun z : Model 4 => ∑ δ : Γ, d ((O δ).symm (α z))
            let density := fun z => D₁ z / D₁ 0
            (∀ δ, ContDiffOn ℝ ∞ (fun z => d ((O δ).symm (α z))) T) ∧
            0 < D₁ 0 ∧ density 0 = 1 ∧ ContDiffOn ℝ ∞ density T ∧ (∀ z ∈ T, 0 < density z) ∧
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
                    ((∃ a, i = .inl a) → W = U) ∧
                    ((∃ s, i = .inr s) → W = V) ∧
                    volume.restrict V = volume.restrict U ∧
                    volume.restrict W = volume.restrict U ∧
                    α '' W ⊆ D ∧ Set.MapsTo (q ∘ α) W (nativeEndRegion G e) ∧
                    (∀ z ∈ W, actualCompletedHeight disk (q (α z)).val ∈ Set.Ioo (5 / 2) (129 / 32) ∧
                      ∀ k : ℕ, 3 ≤ k →
                        actualCompletedHeight disk (q (α z)).val + ((k - 3 : ℕ) : ℝ) ∈
                          Set.Ioo ((k : ℝ) - 1) ((k : ℝ) + 2)) ∧
                    ∀ t₀ : ℕ → ℕ, (∀ n, 3 ≤ t₀ n) →
                    ∀ (N₀ dIdx : ℕ → ℕ) (aBase : ℕ),
                    (∀ n, aBase + 2 ≤ t₀ n ∧ t₀ n + 4 ≤ N₀ (dIdx n)) →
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
              ∀ B A₁ : ℕ → H, (∀ n, Phys (y n) (B n)) →
                (∀ n, ∀ p ∈ band, B n p =
                  originalActualAdjointTensorPullback S.bundle S.adjoint e (f n) (A₁ n) p) →
                let Aq := fun n j z => φ (ASDAdjoint.modelMatrix (F₀ n j z))
                (∀ n i, ContinuousOn (Aq n i) T) →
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
                let dir := fun (j : Fin 4) (f : E4 → Quaternion ℝ) z => fderiv ℝ f z (eᵢ j)
                (∀ n, ∀ p ∈ band, Ycost n p =
                  c₁ n • originalActualAdjointTensorPullback S.bundle S.adjoint e (f n) (Zcost n) p) →
                ∀ (J₀ : E4 ≃L[ℝ] F)
                  (g' : ℕ × ℕ → E4 → Quaternion ℝ) (qOrig : ℕ → ℝ → ℝ) (ε₀ : ℝ),
                let s' := fun z => (θ (Q z)).1
                let enc := fun p : ℝ × Y => J₀.symm (p.1, st p.2)
                let g₁ := fun n => g' (aBase, dIdx n)
                let Q₁ := fun n => qOrig (dIdx n)
                let ramp := fun n z => qOrig (dIdx n) (s' z + (t₀ n : ℝ) - 3)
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
                      G₁ n p * A' (A₁ n) k (π₀ n z) + Xend (Zcost n) (π₀ n z) k * G₁ n p = 0))) →
                    ∀ Good : H → ℝ → ℝ → ℝ →
                      (ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) → Prop,
                    universalMovingTest S e φ Good →
                    ∀ (Aend : ℕ → H) (b' : ℕ → ℝ) (err : ℕ × ℕ → ℝ)
                      (vrow : ℕ × ℕ → ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)),
                    (∀ n, A₁ n = Aend (dIdx n)) →
                    (∀ n, aBase ≤ dIdx n) →
                    (∀ m ≥ aBase, ∀ j : ℕ, aBase + 2 ≤ j → j + 4 ≤ N₀ m →
                      (aBase : ℝ) ≤ (j : ℝ) - 1 ∧ (j : ℝ) + 2 ≤ b' m ∧
                      Good (Aend m) (aBase : ℝ) (b' m) (err (aBase, m)) (vrow (aBase, m))) →
                  ∃ (Bc : Fin 4 → E4 → Quaternion ℝ)
                    (frame : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ),
                    (∀ j, ContDiffOn ℝ ∞ (Bc j) T ∧ ∀ z, (Bc j z).re = 0) ∧
                    (∀ z ∈ T, ∀ j k,
                      dir j (Bc k) z - dir k (Bc j) z + Bc j z * Bc k z - Bc k z * Bc j z = 0) ∧
                    (∀ n z, z ∈ W →
                      ContDiffAt ℝ 1 (J₀.symm ∘ χ n) z ∧
                      (fderiv ℝ (J₀.symm ∘ χ n) z).IsInvertible ∧ frame z 1 = 1) ∧
                    (∀ u, ContinuousOn (fun z => frame z u) W) ∧
                    (∀ n z, z ∈ W → (π₀ n z).1 = s' z + (t₀ n : ℝ) - 3) ∧
                    (let W₀ := fun n z => ε₀ • frame z (g' (aBase, dIdx n) (enc (π₀ n z)));
                    let V₀ := fun n z => (1 - ramp n z) • W₀ n z + ramp n z • (1 : Quaternion ℝ);
                    let test := fun n z => ‖V₀ n z‖⁻¹ • V₀ n z;
                    ∀ n, ∀ᵐ z ∂volume.restrict V,
                      DifferentiableAt ℝ (test n) z → ‖test n z‖ = 1 → ∀ l : Fin 4,
                      matrixRead (read i (Ycost n) (α z) (fun _ => t • L (eᵢ l))) =
                        ρ₀ (c₁ n • (-((fderiv ℝ (test n) z (eᵢ l) +
                          Bc l z * test n z - test n z * φ (matrixRead (F₀ n l z))) *
                            star (test n z))))) ∧
                    (∀ δ : ℝ, 0 < δ → ∃ H : Set Y₀, IsOpen H ∧ p ∈ H ∧
                      ∀ x : X₀, ι x ∈ H →
                        ∃ z ∈ Metric.closedBall (0 : E4) δ, z ∈ W ∧
                          ∀ n, π₀ n z = (x.1.val + s n, x.2)) ∧
                    (let v := fun n => vrow (aBase, dIdx n)
                    let b₀ := fun n => b' (dIdx n)
                    let a₀ := (aBase : ℝ)
                    let μV := volume.restrict V
                    let Z₁ := Lp ℍᵣ 2 μV
                    let Dend := fun n : ℕ =>
                      let m₀ := ((volume : Measure ℝ).restrict (Icc a₀ (b₀ n))).prod (endBaseVolume K ν e)
                      ∫ p in {p : ℝ × Y | |p.1 - (t₀ n : ℝ)| ≤ 2}, ‖(v n p).2‖ ^ 2 ∂m₀
                    ∃ Kcost : ℝ, 0 ≤ Kcost ∧
                    ∀ n, ∃ (w : Z₁) (Rend : Fin 4 → Z₁),
                    (⇑w =ᵐ[μV] fun x => frame x ((v n (π₀ n x)).1)) ∧
                    (∑ i, (eLpNorm (⇑(Rend i)) 2 (volume.restrict U)).toReal) = (∑ i, ‖Rend i‖) ∧
                    (∑ i, ‖Rend i‖) ≤ Kcost * Real.sqrt (Dend n) ∧
                    ∀ ψ : E4 → ℍᵣ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ V →
                    let u := fun i z => fderiv ℝ ψ z (eᵢ i) + Bc i z * ψ z - ψ z * Aq n i z
                    let g₀ := fun i j z => density z * (Glocal z)⁻¹ j i
                    (∀ i, MemLp (u i) 2 μV) ∧
                    (∀ i, (∫ x, ⟪Rend i x, ψ x⟫_ℝ ∂μV) + (∫ x, ⟪w x, u i x⟫_ℝ ∂μV) = 0) ∧
                    Integrable (fun z => ∑ i, ∑ j, g₀ i j z * ⟪Rend i z, u j z⟫_ℝ) μV ∧
                    (∫ z, ∑ i, ∑ j, g₀ i j z * ⟪Rend i z, u j z⟫_ℝ ∂μV) = 0) ∧
                    ∀ a : ℕ → S.Configuration, (∀ n, Phys (a n) (Aend n)) →
                    let len := fun n : ℕ => n + 1
                    let mass := fun (x : S.Configuration) (p : P) => ∑ j, ‖x.val j p‖ ^ 2
                    (∀ n, n + len n + 12 + len n ^ 6 ≤ N₀ n) →
                    (∀ n, (∫ p in {p : P | ((N₀ n - len n - 4 : ℕ) : ℝ) ≤ actualCompletedHeight disk p.val},
                      mass (a n) p ∂S.measure) ≤ (1/4 : ℝ)^n) →
                    (∀ n, n ≤ dIdx n) →
                    let j₀ := fun n => N₀ (dIdx n) - len (dIdx n) - 3
                    (∀ n, j₀ n ≤ t₀ n ∧ t₀ n < j₀ n + len (dIdx n)) →
                    let σ := fun n => (↑(dIdx n + 1 : ℕ) : ℝ)
                    Tendsto (fun n => σ n • (y n).val) atTop (𝓝 0) →
                    (∀ n, j₀ n ≤ t₀ n ∧ t₀ n < j₀ n + len (dIdx n) ∧ σ n = (len (dIdx n) : ℝ)) ∧
                    (∀ j, StrongReadAt 3 0 (fun n => Aq n j)) ∧
                    (∀ n j, ContinuousOn (Aq n j) U ∧ ∀ z ∈ U, (Aq n j z).re = 0) ∧
                    (∀ j, StrongReadAt 3 0 (fun n z => Aq n j z - Bc j z)) ∧
                    (∀ j, StrongReadAt 3 0 (fun n z => σ n • (Aq n j z - Bc j z))) := by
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
    KnotHolonomy.ProofExecution20261113.OriginalTheActualThirdRowAndTheWeakPairShareEveryWindow.the_actual_third_row_and_the_weak_pair_share_every_window S hG hflat hν e c hc
  refine ⟨θ, hm, hθ, hU, hcont, ?_⟩
  intro m X₀ Y₀ ι Fend p hp
  obtain ⟨hheight, hrange, windows⟩ := chooseSample p hp
  refine ⟨hheight, hrange, ?_⟩
  intro i hi L t R α haxis hR hvalid ht hα hball charts read coord c₀ Ω Wphys D d ord
    above hdeck mid hmid T hopen hzero hT ht₁ Y F st E eᵢ y Fraw sgn g A D₀ hraw
    P₀ Glocal hId hsmooth hpd hrows Z₀
  obtain ⟨Pscale, htL, heq, himage, hsource, hd, hpos, hW,
      q₀, q, hread, hEqOn, hq, hmap, hdmeas, hdnn, hDae,
      Γ, hfin, hgroup, hpres, hΩ, hstable, horbit,
      hterm, hden, hone, hdensity, hdensityPos, C, hC,
      split, he, hnull, ρ, hρ, hUT, hv, hw, hvw, hwu,
      hreg, hsing, hμv, hμw, hD, hmaps, htime, hslabs⟩ :=
    windows i hi L t R α haxis hR hvalid ht hα hball hdeck hmid T hopen hzero hT ht₁
      y Fraw sgn g A D₀ hraw hId hsmooth hpd hrows
  let _ : Fintype Γ := hfin
  refine ⟨Pscale, htL, heq, himage, hsource, hd, hpos, hW,
    q₀, q, hread, hEqOn, hq, hmap, hdmeas, hdnn, hDae,
    Γ, hfin, hgroup, hpres, hΩ, hstable, horbit,
    hterm, hden, hone, hdensity, hdensityPos, C, hC, ?_⟩
  refine ⟨split, ?_⟩
  intro Z
  refine ⟨he, hnull, ρ, hρ, ?_⟩
  intro U V W
  refine ⟨hUT, hv, hw, hvw, hwu, hreg, hsing, hμv, hμw, hD, hmaps, htime, ?_⟩
  intro t₀ ht₀ N₀ dIdx aBase hlate s Q Q₀ π₀ χ f hf hshift ρ₀ φ hρ₀ hφ F₀ hF band B A₁ hB hpull Aq hAq Zcost Ycost c₁
  let _ : ∀ q : P, NormedAddCommGroup (Bundle₀.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber Bundle₀ q
  let _ : ∀ q : P, InnerProductSpace ℂ (Bundle₀.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber Bundle₀ q
  let _ : ∀ q : P, NormedSpace ℝ (Bundle₀.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber Bundle₀ q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (Bundle₀.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower Bundle₀ q
  let _ : ∀ q : P, FiniteDimensional ℂ (Bundle₀.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional Bundle₀ q
  let _ : ∀ q : P, CompleteSpace (Bundle₀.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace Bundle₀ q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber Bundle₀ q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber Bundle₀ q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber Bundle₀ q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
  intro Cend v₀ b₀ toQ pos row Xend B' A' dir
    hcost J₀ g' qOrig ε₀ s' enc g₁ Q₁ ramp V₁ G₁ hresidual
    Good htest Aend b' err vrow hAend hindex htable
  obtain ⟨M, hM, hbound, hcolumns, hQQ, Bc, frame, C₀, hBc, hcurv,
      hframe, heval, hmul, hderiv, hunit, hthree, hnormalized, hmeasure, hlift, htests⟩ :=
    hslabs t₀ ht₀ f hf hshift ρ₀ φ hρ₀ hφ F₀ hF B A₁ hB hpull hAq
      Zcost Ycost c₁ hcost J₀ aBase dIdx g' qOrig ε₀ hresidual
  refine ⟨Bc, frame, hBc, hcurv, ?_, fun u => (heval u).continuousOn,
    ?_, ?_, hlift, ?_, ?_⟩
  · intro n z hz
    have hc₀ := hcolumns n z hz J₀
    exact ⟨hc₀.1, hc₀.2.1, hunit z hz⟩
  · intro n z _
    change s' z + ((t₀ n - 3 : ℕ) : ℝ) = s' z + (t₀ n : ℝ) - 3
    rw [Nat.cast_sub (ht₀ n), Nat.cast_ofNat, add_sub_assoc]
  · intro W₀ V₀ test n
    exact ae_restrict_of_ae_restrict_of_subset hvw (hnormalized n)
  · intro v bLate aLate
    have hselected := fun n => htable (dIdx n) (hindex n) (t₀ n) (hlate n).1 (hlate n).2
    refine htests Good htest aLate bLate (fun n => err (aBase, dIdx n)) v ?_ ?_
    · intro n
      rw [hAend n]
      exact (hselected n).2.2
    · exact fun n => ⟨(hselected n).1, (hselected n).2.1⟩
  intro a hPhys len mass hN htail hdIdx j₀ hband σ hy
  have hsub : U ⊆ Metric.closedBall 0 (1 / 4) := hUT.trans hT
  have hunitBall : U ⊆ Metric.closedBall (0 : X) 1 :=
    hsub.trans (Metric.closedBall_subset_closedBall (by norm_num))
  have hcenter : (0 : X) ∈ U := Metric.mem_ball_self hρ
  have hlocal : α '' U ⊆ Ω := (Set.image_mono hunitBall).trans hball
  have hend : ∀ z ∈ U, ∀ w : P, above i (α z) w →
      ∃ (side : Bool) (x : UnitS3 × Completion.PositiveTime),
        1 < x.2.val ∧ ASDGeometry.openEndMap (d := disk) side x = w.val := by
    intro z hz w hwz
    have hm₀ := hmid z (hunitBall hz) w hwz
    obtain ⟨x, hx⟩ := hm₀.1.1
    refine ⟨e, x, ?_, hx⟩
    have heqTime : actualCompletedHeight disk w.val = x.2.val := by
      rw [← hx]
      exact actualCompletedHeight_openEnd disk e x
    rw [← heqTime]
    exact hm₀.1.2
  refine OriginalTheLateScaleAndTheMeasuredColumnsGiveExactlyTheEscapeBranch.the_late_scale_and_the_measured_columns_give_exactly_the_escape_branch
    S hG hflat hν i R hR hvalid haxis L t ht α hα hdeck U hcenter hlocal
    Metric.isOpen_ball hend y A hrows ρ₀ φ hρ₀ hφ F₀ hF hsub hball e c hc
    a Aend hPhys N₀ hN htail dIdx t₀ hdIdx hband hy T hUT hAq C hC W hμw
    θ Q ?_ frame M hbound Bc (fun j => (hBc j).1) B' C₀ ?_
  · intro n
    obtain ⟨_, _, _, _, _, _, _, hmeas, _, _, hle, _⟩ := hmeasure n
    exact ⟨hmeas, hle⟩
  · intro n
    filter_upwards [hthree n] with z hz
    intro j
    refine ⟨(hz j).1, ?_⟩
    have hsecond := (hz j).2.1
    rw [hAend n] at hsecond
    exact hsecond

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
          let read := fun (i : P ⊕ Completion.Surface disk) (h : H) (z : E4) => Sum.elim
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
          ∀ T : Set (Model 4), IsOpen T → 0 ∈ T → T ⊆ Metric.closedBall 0 (1 / 4) →
          t < 1 →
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
          Glocal 0 = 1 → ContDiffOn ℝ ∞ Glocal T → (∀ z ∈ T, (Glocal z).PosDef) →
              SameOriginalChartRows S y i R A →
          let Z₀ := {z : Model 4 | ASDGeometry.normalProjection z = 0}
          ∃ Pscale : Model 4 ≃L[ℝ] Model 4,
            (∀ z, Pscale z = t • L z) ∧
            α = actualAffineCoordinateEquiv c₀ Pscale ∧
            α '' T ⊆ Ω ∧
            (∀ z ∈ T, α z ∈ D ↔ ((∃ a, i = .inl a) ∨ z ∉ Z₀)) ∧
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
            let O := fun γ : Γ => γ.val.1.toHomeomorph
            (∀ δ γ : Γ, ∀ y : Model 4, O δ (O γ y) = O (δ * γ) y) ∧
            (∀ δ, MeasurePreserving (O δ) volume volume) ∧
            (∀ δ, O δ '' Ω = Ω) ∧
            (∀ δ, MapsTo (O δ) D D) ∧
            (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z) ∧
            let D₁ := fun z : Model 4 => ∑ δ : Γ, d ((O δ).symm (α z))
            let density := fun z => D₁ z / D₁ 0
            (∀ δ, ContDiffOn ℝ ∞ (fun z => d ((O δ).symm (α z))) T) ∧
            0 < D₁ 0 ∧ density 0 = 1 ∧ ContDiffOn ℝ ∞ density T ∧ (∀ z ∈ T, 0 < density z) ∧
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
                    ((∃ a, i = .inl a) → W = U) ∧
                    ((∃ s, i = .inr s) → W = V) ∧
                    volume.restrict V = volume.restrict U ∧
                    volume.restrict W = volume.restrict U ∧
                    α '' W ⊆ D ∧ Set.MapsTo (q ∘ α) W (nativeEndRegion G e) ∧
                    (∀ z ∈ W, actualCompletedHeight disk (q (α z)).val ∈ Set.Ioo (5 / 2) (129 / 32) ∧
                      ∀ k : ℕ, 3 ≤ k →
                        actualCompletedHeight disk (q (α z)).val + ((k - 3 : ℕ) : ℝ) ∈
                          Set.Ioo ((k : ℝ) - 1) ((k : ℝ) + 2)) ∧
                    ∀ t₀ : ℕ → ℕ, (∀ n, 3 ≤ t₀ n) →
                    ∀ (N₀ dIdx : ℕ → ℕ) (aBase : ℕ),
                    (∀ n, aBase + 2 ≤ t₀ n ∧ t₀ n + 4 ≤ N₀ (dIdx n)) →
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
              ∀ B A₁ : ℕ → H, (∀ n, Phys (y n) (B n)) →
                (∀ n, ∀ p ∈ band, B n p =
                  originalActualAdjointTensorPullback S.bundle S.adjoint e (f n) (A₁ n) p) →
                let Aq := fun n j z => φ (ASDAdjoint.modelMatrix (F₀ n j z))
                (∀ n i, ContinuousOn (Aq n i) T) →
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
                let dir := fun (j : Fin 4) (f : E4 → Quaternion ℝ) z => fderiv ℝ f z (eᵢ j)
                (∀ n, ∀ p ∈ band, Ycost n p =
                  c₁ n • originalActualAdjointTensorPullback S.bundle S.adjoint e (f n) (Zcost n) p) →
                ∀ (J₀ : E4 ≃L[ℝ] F)
                  (g' : ℕ × ℕ → E4 → Quaternion ℝ) (qOrig : ℕ → ℝ → ℝ) (ε₀ : ℝ),
                let s' := fun z => (θ (Q z)).1
                let enc := fun p : ℝ × Y => J₀.symm (p.1, st p.2)
                let g₁ := fun n => g' (aBase, dIdx n)
                let Q₁ := fun n => qOrig (dIdx n)
                let ramp := fun n z => qOrig (dIdx n) (s' z + (t₀ n : ℝ) - 3)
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
                      G₁ n p * A' (A₁ n) k (π₀ n z) + Xend (Zcost n) (π₀ n z) k * G₁ n p = 0))) →
                    ∀ Good : H → ℝ → ℝ → ℝ →
                      (ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) → Prop,
                    universalMovingTest S e φ Good →
                    ∀ (Aend : ℕ → H) (b' : ℕ → ℝ) (err : ℕ × ℕ → ℝ)
                      (vrow : ℕ × ℕ → ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)),
                    (∀ n, A₁ n = Aend (dIdx n)) →
                    (∀ n, aBase ≤ dIdx n) →
                    (∀ m ≥ aBase, ∀ j : ℕ, aBase + 2 ≤ j → j + 4 ≤ N₀ m →
                      (aBase : ℝ) ≤ (j : ℝ) - 1 ∧ (j : ℝ) + 2 ≤ b' m ∧
                      Good (Aend m) (aBase : ℝ) (b' m) (err (aBase, m)) (vrow (aBase, m))) →
                  ∃ (Bc : Fin 4 → E4 → Quaternion ℝ)
                    (frame : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ),
                    (∀ j, ContDiffOn ℝ ∞ (Bc j) T ∧ ∀ z, (Bc j z).re = 0) ∧
                    (∀ z ∈ T, ∀ j k,
                      dir j (Bc k) z - dir k (Bc j) z + Bc j z * Bc k z - Bc k z * Bc j z = 0) ∧
                    (∀ n z, z ∈ W →
                      ContDiffAt ℝ 1 (J₀.symm ∘ χ n) z ∧
                      (fderiv ℝ (J₀.symm ∘ χ n) z).IsInvertible ∧ frame z 1 = 1) ∧
                    (∀ u, ContinuousOn (fun z => frame z u) W) ∧
                    (∀ n z, z ∈ W → (π₀ n z).1 = s' z + (t₀ n : ℝ) - 3) ∧
                    (let W₀ := fun n z => ε₀ • frame z (g' (aBase, dIdx n) (enc (π₀ n z)));
                    let V₀ := fun n z => (1 - ramp n z) • W₀ n z + ramp n z • (1 : Quaternion ℝ);
                    let test := fun n z => ‖V₀ n z‖⁻¹ • V₀ n z;
                    ∀ n, ∀ᵐ z ∂volume.restrict V,
                      DifferentiableAt ℝ (test n) z → ‖test n z‖ = 1 → ∀ l : Fin 4,
                      matrixRead (read i (Ycost n) (α z) (fun _ => t • L (eᵢ l))) =
                        ρ₀ (c₁ n • (-((fderiv ℝ (test n) z (eᵢ l) +
                          Bc l z * test n z - test n z * φ (matrixRead (F₀ n l z))) *
                            star (test n z))))) ∧
                    (∀ δ : ℝ, 0 < δ → ∃ H : Set Y₀, IsOpen H ∧ p ∈ H ∧
                      ∀ x : X₀, ι x ∈ H →
                        ∃ z ∈ Metric.closedBall (0 : E4) δ, z ∈ W ∧
                          ∀ n, π₀ n z = (x.1.val + s n, x.2)) ∧
                    (let v := fun n => vrow (aBase, dIdx n)
                    let b₀ := fun n => b' (dIdx n)
                    let a₀ := (aBase : ℝ)
                    let μV := volume.restrict V
                    let Z₁ := Lp ℍᵣ 2 μV
                    let Dend := fun n : ℕ =>
                      let m₀ := ((volume : Measure ℝ).restrict (Icc a₀ (b₀ n))).prod (endBaseVolume K ν e)
                      ∫ p in {p : ℝ × Y | |p.1 - (t₀ n : ℝ)| ≤ 2}, ‖(v n p).2‖ ^ 2 ∂m₀
                    ∃ Kcost : ℝ, 0 ≤ Kcost ∧
                    ∀ n, ∃ (w : Z₁) (Rend : Fin 4 → Z₁),
                    (⇑w =ᵐ[μV] fun x => frame x ((v n (π₀ n x)).1)) ∧
                    (∑ i, (eLpNorm (⇑(Rend i)) 2 (volume.restrict U)).toReal) = (∑ i, ‖Rend i‖) ∧
                    (∑ i, ‖Rend i‖) ≤ Kcost * Real.sqrt (Dend n) ∧
                    ∀ ψ : E4 → ℍᵣ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ V →
                    let u := fun i z => fderiv ℝ ψ z (eᵢ i) + Bc i z * ψ z - ψ z * Aq n i z
                    let g₀ := fun i j z => density z * (Glocal z)⁻¹ j i
                    (∀ i, MemLp (u i) 2 μV) ∧
                    (∀ i, (∫ x, ⟪Rend i x, ψ x⟫_ℝ ∂μV) + (∫ x, ⟪w x, u i x⟫_ℝ ∂μV) = 0) ∧
                    Integrable (fun z => ∑ i, ∑ j, g₀ i j z * ⟪Rend i z, u j z⟫_ℝ) μV ∧
                    (∫ z, ∑ i, ∑ j, g₀ i j z * ⟪Rend i z, u j z⟫_ℝ ∂μV) = 0) ∧
                    ∀ a : ℕ → S.Configuration, (∀ n, Phys (a n) (Aend n)) →
                    let len := fun n : ℕ => n + 1
                    let mass := fun (x : S.Configuration) (p : P) => ∑ j, ‖x.val j p‖ ^ 2
                    (∀ n, n + len n + 12 + len n ^ 6 ≤ N₀ n) →
                    (∀ n, (∫ p in {p : P | ((N₀ n - len n - 4 : ℕ) : ℝ) ≤ actualCompletedHeight disk p.val},
                      mass (a n) p ∂S.measure) ≤ (1/4 : ℝ)^n) →
                    (∀ n, n ≤ dIdx n) →
                    let j₀ := fun n => N₀ (dIdx n) - len (dIdx n) - 3
                    (∀ n, j₀ n ≤ t₀ n ∧ t₀ n < j₀ n + len (dIdx n)) →
                    let σ := fun n => (↑(dIdx n + 1 : ℕ) : ℝ)
                    Tendsto (fun n => σ n • (y n).val) atTop (𝓝 0) →
                    (∀ n, j₀ n ≤ t₀ n ∧ t₀ n < j₀ n + len (dIdx n) ∧ σ n = (len (dIdx n) : ℝ)) ∧
                    (∀ j, StrongReadAt 3 0 (fun n => Aq n j)) ∧
                    (∀ n j, ContinuousOn (Aq n j) U ∧ ∀ z ∈ U, (Aq n j z).re = 0) ∧
                    (∀ j, StrongReadAt 3 0 (fun n z => Aq n j z - Bc j z)) ∧
                    (∀ j, StrongReadAt 3 0 (fun n z => σ n • (Aq n j z - Bc j z))) := the_same_measured_window_retains_the_late_escape_alternative.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameMeasuredWindowRetainsTheLateEscapeAlternative
