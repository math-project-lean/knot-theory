import KnotHolonomy.ProofExecution20261113.OriginalTheMovingPhysicalSampleKeepsTheWholeMeasureAndTheSameMetric
import KnotHolonomy.ProofExecution20261113.OriginalTheCompactEndStripPicksTheActualTranslatedWindow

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheWholeRelativeStripLiftsInOneChartAroundEveryLimitPoint

universe u


private theorem relative_neighborhood_of_sequences
    {X Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    (ι : X → Y) (p : Y) (P : X → Prop)
    (h : ∀ x : ℕ → X, Tendsto (ι ∘ x) atTop (𝓝 p) → ∀ᶠ n in atTop, P (x n)) :
    ∃ H : Set Y, IsOpen H ∧ p ∈ H ∧ ∀ x, ι x ∈ H → P x := by
  let bad := ι '' {x | ¬ P x}
  have hp : p ∉ closure bad := by
    intro hp'
    obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.mp hp'
    have hy' : ∀ n, ∃ x, ¬ P x ∧ ι x = y n := hy
    choose x hx heq using hy'
    have he : ι ∘ x = y := funext heq
    obtain ⟨n, hn⟩ := (h x (he.symm ▸ hlim)).exists
    exact hx n hn
  refine ⟨(closure bad)ᶜ, isClosed_closure.isOpen_compl, hp, ?_⟩
  intro x hx
  by_contra hnot
  exact hx (subset_closure (show ι x ∈ bad from ⟨x, hnot, rfl⟩))

theorem the_whole_relative_strip_lifts_in_one_chart_around_every_limit_point :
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
      let u : X₀ → P := fun x =>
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
                    let a := fun n => (t₀ n : ℝ) - 1
                    let b := fun n => (t₀ n : ℝ) + 2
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
                ∃ M : E4 → Matrix (Fin 4) (Fin 4) ℝ,
                  (∀ k i, ContinuousOn (fun z => M z k i) W) ∧
                  (∀ z ∈ W, ∀ j, ∑ k, (M z k j) ^ 2 ≤ (2 : ℝ) ^ 2) ∧
                    (∀ n, ∀ z ∈ W,
                    ∀ J : E4 ≃L[ℝ] F,
                      let ψ := J.symm ∘ χ n
                      ContDiffAt ℝ 1 ψ z ∧ (fderiv ℝ ψ z).IsInvertible ∧
                      fderiv ℝ ψ z = J.symm.toContinuousLinearMap.comp (fderiv ℝ (χ n) z) ∧
                      ∀ i, fderiv ℝ ψ z (eᵢ i) =
                        ∑ k, M z k i • J.symm (E k (π₀ n z).2)) ∧
                  Set.EqOn Q Q₀ W ∧
                  ∃ (Bc : Fin 4 → E4 → Quaternion ℝ)
                    (frame : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ) (C₀ : Fin 4 → E4 → Quaternion ℝ),
                    (∀ j, ContDiffOn ℝ ∞ (Bc j) T ∧ ∀ z, (Bc j z).re = 0) ∧
                    (∀ z ∈ T, ∀ j k,
                      dir j (Bc k) z - dir k (Bc j) z + Bc j z * Bc k z - Bc k z * Bc j z = 0) ∧
                    ContDiffOn ℝ ∞ (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) W ∧
                    (∀ x, ContDiffOn ℝ 1 (fun z => frame z x) W) ∧
                    (∀ z ∈ W, ∀ x y, frame z (x * y) = frame z x * frame z y) ∧
                    (∀ z ∈ W, ∀ x j, fderiv ℝ (fun w => frame w x) z (eᵢ j) =
                      frame z x * C₀ j z - C₀ j z * frame z x) ∧
                    (∀ᵐ z ∂volume.restrict W, ∀ n j,
                      C₀ j z + (∑ k, M z k j • frame z (B' k (π₀ n z))) = Bc j z ∧
                      C₀ j z + (∑ k, M z k j • frame z (A' (A₁ n) k (π₀ n z))) =
                        φ (ASDAdjoint.modelMatrix (F₀ n j z))) ∧
                    (∀ n,
              let τ := fun p : ℝ × EndBase K e => (p.1 + s n, p.2)
              let ξ := τ ∘ θ
              let slabMeasure := ((volume : Measure ℝ).restrict (Icc (a n) (b n))).prod (endBaseVolume K ν e)
              let W' := Wphys ∩ (Uend ∩ ξ ⁻¹' (Icc (a n) (b n) ×ˢ univ))
              let endRead := ξ ∘ Q
              MapsTo Q W Wphys ∧ ContinuousOn Q W ∧
              MeasurableSet W' ∧ W' ⊆ Wphys ∧ Measurable ξ ∧ InjOn ξ W' ∧
              MapsTo Q W W' ∧ Measurable endRead ∧ ContinuousOn endRead W ∧
              MapsTo endRead W (Ioo (a n) (b n) ×ˢ univ) ∧
              Measure.map endRead (volume.restrict W) ≤ C • slabMeasure ∧
              Measure.map ξ (S.measure.restrict W') = slabMeasure.restrict (ξ '' W') ∧
              let χπ := fun z => ((endRead z).1, st (endRead z).2)
              ContDiffOn ℝ ∞ χπ W ∧
              (∀ x ∈ W, ∀ y ∈ W, χπ x = χπ y ↔ Q x = Q y) ∧
              (∀ z ∈ W, ∃ D' : E4 ≃L[ℝ] F, HasFDerivAt χπ (D' : E4 →L[ℝ] F) z) ∧
              (∀ z ∈ W, (M z)ᵀ * M z = t ^ 2 • Glocal z) ∧
            let κ := fun (δ : Γ) (z : Model 4) => α.symm (O δ (α z))
            (∀ δ, ContinuousOn (fun z => d ((O δ).symm (α z))) W) ∧
            (∀ δ, ContDiff ℝ 1 (κ δ)) ∧
            (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) ∧
            (∀ x ∈ W, ∀ y ∈ W, χπ x = χπ y ↔ ∃ δ, κ δ x = y) ∧
              α '' V ⊆ D ∧ MapsTo Q V W' ∧
              MapsTo endRead V (Ioo (a n) (b n) ×ˢ univ) ∧
              Measure.map endRead (volume.restrict V) ≤ C • slabMeasure) ∧
                    (∀ z ∈ W, frame z 1 = 1) ∧
                    (∀ δ : ℝ, 0 < δ → ∃ H : Set Y₀, IsOpen H ∧ p ∈ H ∧
                      ∀ x : X₀, ι x ∈ H →
                        ∃ z ∈ Metric.closedBall (0 : E4) δ, z ∈ W ∧
                          ∀ n, π₀ n z = (x.1.val + s n, x.2)) := by
  intro K disk ν omega S
  letI := S.completion.ambientT2
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro P Bundle₀ J
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro H Phys G I chartAt base ctr trivAt valid Amb X hG hflat hν e c hc j dEnd Uend
  obtain ⟨θ, hm, hθ, hU, hcont, chooseSample⟩ :=
    OriginalTheMovingPhysicalSampleKeepsTheWholeMeasureAndTheSameMetric.the_moving_physical_sample_keeps_the_whole_measure_and_the_same_metric
      S hG hflat hν e c hc
  refine ⟨θ, hm, hθ, hU, hcont, ?_⟩
  intro m X₀ Y₀ ι Fend u p hp
  obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.mp hp
  have hv' : ∀ k, ∃ x, ι x = v k := hv
  choose x₀ hx₀ using hv'
  have hseq : Tendsto (ι ∘ x₀) atTop (𝓝 p) := by
    rw [show ι ∘ x₀ = v from funext hx₀]
    exact hvlim
  obtain ⟨σ, hσ, p', hlimit, hheight, hrange, windows⟩ := chooseSample x₀
  have hpp : p' = p := tendsto_nhds_unique hlimit (hseq.comp hσ.tendsto_atTop)
  subst p'
  refine ⟨hheight, hrange, ?_⟩
  intro i hi L t R α haxis hR hvalid ht hα hball charts coord c₀ Ω Wphys D d ord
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
  have hsub : ∀ j : I, valid j ⊆ Sum.elim
      (fun a : P => (extChartAt (𝓡 4) a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (chartAt s)) j := by
    rintro (a | s) z hz
    · exact hz.1
    · exact hz
  obtain ⟨_, _, liftAt⟩ :=
    OriginalTheCompactEndStripPicksTheActualTranslatedWindow.the_compact_end_strip_picks_the_actual_translated_window
      S hG (lt_trans Nat.zero_lt_one hν) e c hc θ hθ p
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, lifts, _⟩ :=
    liftAt i hi L t R α haxis (hvalid.trans (hsub i)) ht hα hball
      q₀ q hread hEqOn T hopen hzero hsource ρ hρ
  letI : Fintype Γ := hfin
  refine ⟨Pscale, htL, heq, himage, hsource, hd, hpos, hW,
    q₀, q, hread, hEqOn, hq, hmap, hdmeas, hdnn, hDae,
    Γ, hfin, hgroup, hpres, hΩ, hstable, horbit,
    hterm, hden, hone, hdensity, hdensityPos, C, hC, ?_⟩
  refine ⟨split, ?_⟩
  intro Z
  refine ⟨he, hnull, ρ, hρ, ?_⟩
  intro U V W
  refine ⟨hUT, hv, hw, hvw, hwu, hreg, hsing, hμv, hμw, hD, hmaps, htime, ?_⟩
  intro t₀ ht₀ a b s Q Q₀ π₀ χ f hf hshift ρ₀ φ hρ₀ hφ F₀ hF band B A₁ hB hpull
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
  intro Cend v₀ b₀ toQ pos row Xend B' A' dir
  obtain ⟨M, hM, hbound, hcolumns, hQQ, Bc, frame, C₀, hBc, hcurv,
      hframe, heval, hmul, hderiv, hall, hmeasure, _⟩ :=
    hslabs t₀ ht₀ f hf hshift ρ₀ φ hρ₀ hφ F₀ hF B A₁ hB hpull
  refine ⟨M, hM, hbound, hcolumns, hQQ, Bc, frame, C₀, hBc, hcurv,
    hframe, heval, hmul, hderiv, hall, hmeasure, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx⟩ := (frame z).surjective 1
    have h := hmul z hz 1 x
    rw [one_mul, hx, mul_one] at h
    exact h.symm
  intro δ hδ
  apply relative_neighborhood_of_sequences ι p
  intro x hx
  obtain ⟨z, hz, hread'⟩ := lifts x hx
  have hu : ∀ᶠ k in atTop, z k ∈ U := hz (Metric.ball_mem_nhds _ hρ)
  have hb : ∀ᶠ k in atTop, z k ∈ Metric.closedBall (0 : E4) δ :=
    hz (Metric.closedBall_mem_nhds _ hδ)
  filter_upwards [hu, hb, hread'] with k hk hδk hpair
  refine ⟨z k, hδk, ⟨hk, hpair.1.2⟩, ?_⟩
  intro n
  change ((θ (q (α (z k)))).1 + s n, (θ (q (α (z k)))).2) = _
  rw [hpair.2.2]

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
      let u : X₀ → P := fun x =>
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
                    let a := fun n => (t₀ n : ℝ) - 1
                    let b := fun n => (t₀ n : ℝ) + 2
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
                ∃ M : E4 → Matrix (Fin 4) (Fin 4) ℝ,
                  (∀ k i, ContinuousOn (fun z => M z k i) W) ∧
                  (∀ z ∈ W, ∀ j, ∑ k, (M z k j) ^ 2 ≤ (2 : ℝ) ^ 2) ∧
                    (∀ n, ∀ z ∈ W,
                    ∀ J : E4 ≃L[ℝ] F,
                      let ψ := J.symm ∘ χ n
                      ContDiffAt ℝ 1 ψ z ∧ (fderiv ℝ ψ z).IsInvertible ∧
                      fderiv ℝ ψ z = J.symm.toContinuousLinearMap.comp (fderiv ℝ (χ n) z) ∧
                      ∀ i, fderiv ℝ ψ z (eᵢ i) =
                        ∑ k, M z k i • J.symm (E k (π₀ n z).2)) ∧
                  Set.EqOn Q Q₀ W ∧
                  ∃ (Bc : Fin 4 → E4 → Quaternion ℝ)
                    (frame : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ) (C₀ : Fin 4 → E4 → Quaternion ℝ),
                    (∀ j, ContDiffOn ℝ ∞ (Bc j) T ∧ ∀ z, (Bc j z).re = 0) ∧
                    (∀ z ∈ T, ∀ j k,
                      dir j (Bc k) z - dir k (Bc j) z + Bc j z * Bc k z - Bc k z * Bc j z = 0) ∧
                    ContDiffOn ℝ ∞ (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) W ∧
                    (∀ x, ContDiffOn ℝ 1 (fun z => frame z x) W) ∧
                    (∀ z ∈ W, ∀ x y, frame z (x * y) = frame z x * frame z y) ∧
                    (∀ z ∈ W, ∀ x j, fderiv ℝ (fun w => frame w x) z (eᵢ j) =
                      frame z x * C₀ j z - C₀ j z * frame z x) ∧
                    (∀ᵐ z ∂volume.restrict W, ∀ n j,
                      C₀ j z + (∑ k, M z k j • frame z (B' k (π₀ n z))) = Bc j z ∧
                      C₀ j z + (∑ k, M z k j • frame z (A' (A₁ n) k (π₀ n z))) =
                        φ (ASDAdjoint.modelMatrix (F₀ n j z))) ∧
                    (∀ n,
              let τ := fun p : ℝ × EndBase K e => (p.1 + s n, p.2)
              let ξ := τ ∘ θ
              let slabMeasure := ((volume : Measure ℝ).restrict (Icc (a n) (b n))).prod (endBaseVolume K ν e)
              let W' := Wphys ∩ (Uend ∩ ξ ⁻¹' (Icc (a n) (b n) ×ˢ univ))
              let endRead := ξ ∘ Q
              MapsTo Q W Wphys ∧ ContinuousOn Q W ∧
              MeasurableSet W' ∧ W' ⊆ Wphys ∧ Measurable ξ ∧ InjOn ξ W' ∧
              MapsTo Q W W' ∧ Measurable endRead ∧ ContinuousOn endRead W ∧
              MapsTo endRead W (Ioo (a n) (b n) ×ˢ univ) ∧
              Measure.map endRead (volume.restrict W) ≤ C • slabMeasure ∧
              Measure.map ξ (S.measure.restrict W') = slabMeasure.restrict (ξ '' W') ∧
              let χπ := fun z => ((endRead z).1, st (endRead z).2)
              ContDiffOn ℝ ∞ χπ W ∧
              (∀ x ∈ W, ∀ y ∈ W, χπ x = χπ y ↔ Q x = Q y) ∧
              (∀ z ∈ W, ∃ D' : E4 ≃L[ℝ] F, HasFDerivAt χπ (D' : E4 →L[ℝ] F) z) ∧
              (∀ z ∈ W, (M z)ᵀ * M z = t ^ 2 • Glocal z) ∧
            let κ := fun (δ : Γ) (z : Model 4) => α.symm (O δ (α z))
            (∀ δ, ContinuousOn (fun z => d ((O δ).symm (α z))) W) ∧
            (∀ δ, ContDiff ℝ 1 (κ δ)) ∧
            (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) ∧
            (∀ x ∈ W, ∀ y ∈ W, χπ x = χπ y ↔ ∃ δ, κ δ x = y) ∧
              α '' V ⊆ D ∧ MapsTo Q V W' ∧
              MapsTo endRead V (Ioo (a n) (b n) ×ˢ univ) ∧
              Measure.map endRead (volume.restrict V) ≤ C • slabMeasure) ∧
                    (∀ z ∈ W, frame z 1 = 1) ∧
                    (∀ δ : ℝ, 0 < δ → ∃ H : Set Y₀, IsOpen H ∧ p ∈ H ∧
                      ∀ x : X₀, ι x ∈ H →
                        ∃ z ∈ Metric.closedBall (0 : E4) δ, z ∈ W ∧
                          ∀ n, π₀ n z = (x.1.val + s n, x.2)) := the_whole_relative_strip_lifts_in_one_chart_around_every_limit_point.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheWholeRelativeStripLiftsInOneChartAroundEveryLimitPoint
