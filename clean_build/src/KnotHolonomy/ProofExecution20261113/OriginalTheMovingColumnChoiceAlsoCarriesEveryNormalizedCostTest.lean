import KnotHolonomy.ProofExecution20261113.OriginalTheMovingFourColumnsUseTheActualEndTranslationsAndTheSameMiddleBand
import KnotHolonomy.ProofExecution20261113.OriginalAllThreeTrueWindowRowsEnterTheNormalizedMovingEquation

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
open OriginalTheMovingFourColumnsUseTheActualEndTranslationsAndTheSameMiddleBand
open OriginalAllThreeTrueWindowRowsEnterTheNormalizedMovingEquation

namespace KnotHolonomy.ProofExecution20261113.OriginalTheMovingColumnChoiceAlsoCarriesEveryNormalizedCostTest

universe u

theorem the_moving_column_choice_also_carries_every_normalized_cost_test :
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
    let read := fun (i : P ⊕ Completion.Surface disk) (h : H) (z : E4) => Sum.elim
      (fun a : P => (continuousMultilinearCurryFin1 ℝ E4 ASDAdjoint.AdjointModel).symm
        (anchoredHomRead ASDAdjoint.AdjointModel a h z))
      (fun s => originalActualOffAxisCoverTensor Bundle₀ J (S.atlas.charts s) 1 h z) i
    ∀ hG : S.GeometryConditions, S.BoundaryIsFlat → 0 < ν →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
      let j := fun x : NativeEndCylinder K e => (c x).val
      let dEnd := endTimeProduct K e
      let U := nativeEndRegion S.completion e
      ∃ θ : NativeP S → ℝ × EndBase K e,
        Measurable θ ∧ (∀ x, θ (j x) = dEnd x) ∧
        IsOpen U ∧ ContinuousOn θ U ∧
        ∀ (i : (NativeP S) ⊕ Completion.Surface disk) (R : ℝ),
        let charts := fun s => S.atlas.charts s
        let X := fun a : (NativeP S) => extChartAt (𝓡 4) a
        let ctr := fun j : (NativeP S) ⊕ Completion.Surface disk => Sum.elim
          (fun a : (NativeP S) => X a a)
          (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) j
        let c₀ := ctr i
        let Ω := Metric.ball c₀ R
        let W : Set (NativeP S) := Sum.elim
          (fun a : (NativeP S) => (X a).source ∩ ((X a) ⁻¹' Ω))
          (fun s => {p : (NativeP S) | p.val ∈ (charts s).chart.chart.target ∧
            dist ((charts s).chart.chart.symm p.val) c₀ < R}) i
        let D := Sum.elim (fun a : (NativeP S) => (X a).target)
          (fun s => ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart) i
        let ρ := Sum.elim (fun a : (NativeP S) =>
          AdjointCoordinateDensity.density S.completion S.metricData.metric a)
          (fun s => actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s)) i
        (∀ s, i = .inr s → ASDGeometry.normalProjection c₀ = 0) →
        0 < R →
        ContinuousOn ρ (Metric.closedBall c₀ (R / 2)) →
        (∀ x ∈ Metric.closedBall c₀ (R / 2), 0 < ρ x) →
        MeasurableSet W →
        let Y := EndBase K e
        let F := ℝ × Model 3
        let σ := fun y : Y =>
          stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
        let E : Fin 4 → Y → F :=
          Fin.cons (fun _ => (1, 0)) (fun k y =>
            (0, mfderiv (𝓡 3) (𝓡 3) σ y
              (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
        let eᵢ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
        ∀ (x : ℕ → S.Configuration) (Fraw : ℕ → ASDClosedGraph.TwoForm S.bundle)
          (sgn : ℝ) (g : E4 → Matrix (Fin 4) (Fin 4) ℝ)
          (A : ℕ → Fin 4 → E4 → ASDAdjoint.AdjointModel)
          (D₀ : ℕ → Fin 4 → Fin 4 → E4 → ASDAdjoint.AdjointModel),
        SameFullPhysicalInput S x Fraw hG i R sgn g A D₀ →
        ∀ (L Pscale : E4 ≃L[ℝ] E4) (t : ℝ),
          0 < t → t < 1 → (∀ z, Pscale z = t • L z) →
          let α := actualAffineCoordinateEquiv c₀ Pscale
          let P₀ := Matrix.of (fun i j : Fin 4 => (L (eᵢ j)) i)
          let G := fun z => P₀ᵀ * (g (α z) * P₀)
          ∀ T : Set E4, IsOpen T → 0 ∈ T → G 0 = 1 →
          ContDiffOn ℝ ∞ G T → (∀ z ∈ T, (G z).PosDef) →
          let η := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (ρ x))
          ∀ q₀ q : E4 → NativeP S,
            (Sum.elim (fun a : (NativeP S) => q₀ = (X a).symm)
            (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart,
              q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z) i) →
            Set.EqOn q q₀ D → Measurable q → η.map q = S.measure.restrict W →
            ∃ C : ℝ≥0∞, C ≠ (⊤ : ℝ≥0∞) ∧ ∃ r : ℝ, 0 < r ∧
            Metric.closedBall 0 r ⊆ T ∧
            α '' Metric.closedBall 0 r ⊆ Metric.ball c₀ (R / 2) ∧
            ∀ t₀ : ℕ → ℕ, (∀ n, 3 ≤ t₀ n) →
            ∀ (a b : ℕ → ℝ) (V : Set E4) (f : ℕ → NativeP S → NativeP S),
              let s := fun n => ((t₀ n - 3 : ℕ) : ℝ)
              let Q := q ∘ α
              let Q₀ := q₀ ∘ α
              let π₀ := fun (n : ℕ) (z : E4) => ((θ (Q z)).1 + s n, (θ (Q z)).2)
              let χ := fun (n : ℕ) (z : E4) => ((π₀ n z).1, σ (π₀ n z).2)
              IsOpen V → V ⊆ Metric.ball 0 r → α '' V ⊆ D →
              MapsTo Q V U →
              (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) U) →
              (∀ n (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
                ∀ hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk),
                  (f n (ASDGeometry.endPoint S.completion e z hz)).val =
                    ASDGeometry.openEndMap (d := disk) e
                      (originalCylinderTimeShift (s n) (Nat.cast_nonneg _) z)) →
              (∀ z ∈ V, actualCompletedHeight disk (Q z).val ∈ Ioo (5 / 2) (129 / 32)) →
              (∀ n, ∀ z ∈ V, actualCompletedHeight disk (Q z).val + s n ∈ Ioo (a n) (b n)) →
              SameOriginalChartRows S x i R A →
              α '' T ⊆ Ω →
              let above := fun (y : E4) (p : P) =>
                Sum.elim (fun a : P => (X a).symm y = p)
                  (fun l => ∃ hy : y ∈ ASDAdjoint.OffAxisSource (G := S.completion) ν (charts l).chart,
                    ASDAdjoint.coverPoint ν (charts l).chart ⟨y, hy⟩ = p) i
              (∀ z ∈ T, ∀ q : P, above (α z) q →
                ∃ (side : Bool) (p : UnitS3 × Completion.PositiveTime),
                  1 < p.2.val ∧ ASDGeometry.openEndMap (d := disk) side p = q.val) →
              ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
                (∀ q : Quaternion ℝ,
                  ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
                  ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
                  ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
                (∀ A : Matrix2, φ A =
                  (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
              ∀ F₀ : ℕ → Fin 4 → E4 → ASDAdjoint.AdjointModel,
                (∀ n, ∀ᵐ z ∂(volume.restrict T), ∀ j,
                  F₀ n j z = t • ∑ k : Fin 4, (L (eᵢ j)).ofLp k • A n k (α z)) →
              let mid := {p : P | p ∈ U ∧ 5 / 2 < actualCompletedHeight disk p.val ∧
                actualCompletedHeight disk p.val < 129 / 32}
              ∀ (B A₁ Z Ycost : ℕ → H) (c₁ : ℕ → ℝ), (∀ n, Phys (x n) (B n)) →
                (∀ n, ∀ p ∈ mid, B n p =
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
                (∀ n, ∀ p ∈ mid, Ycost n p =
                  c₁ n • originalActualAdjointTensorPullback S.bundle S.adjoint e (f n) (Z n) p) →
                ∀ (J₀ : E4 ≃L[ℝ] F) (aBase : ℕ) (dIdx : ℕ → ℕ)
                  (g' : ℕ × ℕ → E4 → Quaternion ℝ) (qOrig : ℕ → ℝ → ℝ) (ε₀ : ℝ),
                let s' := fun z => (θ (Q z)).1
                let enc := fun p : ℝ × Y => J₀.symm (p.1, σ p.2)
                let g₁ := fun n => g' (aBase, dIdx n)
                let Q₁ := fun n => qOrig (dIdx n)
                let ramp := fun n z => qOrig (dIdx n) (s' z + (t₀ n : ℝ) - 3)
                let V₁ := fun n (p : F) =>
                  (1 - Q₁ n p.1) • (ε₀ • g₁ n (J₀.symm p)) + Q₁ n p.1 • (1 : Quaternion ℝ)
                let G₁ := fun n p => ‖V₁ n p‖⁻¹ • V₁ n p
                (Measure.QuasiMeasurePreserving Q (volume.restrict V) S.measure →
                  Set.EqOn Q Q₀ V → MapsTo Q V U →
                  (∀ n, ∀ z ∈ V, f n (Q₀ z) ∈ U ∧ θ (f n (Q₀ z)) = π₀ n z) →
                  (∀ n, ∀ᵐ z ∂volume.restrict V,
                    let p := χ n z
                    DifferentiableAt ℝ (G₁ n) p ∧
                    (∀ k, fderiv ℝ (G₁ n) p (E k (π₀ n z).2) + B' k (π₀ n z) * G₁ n p -
                      G₁ n p * A' (A₁ n) k (π₀ n z) + Xend (Z n) (π₀ n z) k * G₁ n p = 0))) →
                ∃ M : E4 → Matrix (Fin 4) (Fin 4) ℝ,
                  (∀ k i, ContinuousOn (fun z => M z k i) V) ∧
                  (∀ z ∈ V, ∀ j, ∑ k, (M z k j) ^ 2 ≤ (2 : ℝ) ^ 2) ∧
                  (∀ n, Measurable (π₀ n) ∧ ContinuousOn (π₀ n) V ∧
                    Measure.map (π₀ n) (volume.restrict V) ≤ C •
                      (((volume : Measure ℝ).restrict (Icc (a n) (b n))).prod (endBaseVolume K ν e)) ∧
                    ∀ z ∈ V,
                    ∀ J : E4 ≃L[ℝ] F,
                      let ψ := J.symm ∘ χ n
                      ContDiffAt ℝ 1 ψ z ∧ (fderiv ℝ ψ z).IsInvertible ∧
                      fderiv ℝ ψ z = J.symm.toContinuousLinearMap.comp (fderiv ℝ (χ n) z) ∧
                      ∀ i, fderiv ℝ ψ z (eᵢ i) =
                        ∑ k, M z k i • J.symm (E k (π₀ n z).2)) ∧
                  Set.EqOn Q Q₀ V ∧
                  ∃ (Bc : Fin 4 → E4 → Quaternion ℝ)
                    (frame : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ) (C₀ : Fin 4 → E4 → Quaternion ℝ),
                    (∀ j, ContDiffOn ℝ ∞ (Bc j) T ∧ ∀ z, (Bc j z).re = 0) ∧
                    (∀ z ∈ T, ∀ j k,
                      dir j (Bc k) z - dir k (Bc j) z + Bc j z * Bc k z - Bc k z * Bc j z = 0) ∧
                    ContDiffOn ℝ ∞ (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) V ∧
                    (∀ x, ContDiffOn ℝ 1 (fun z => frame z x) V) ∧
                    (∀ z ∈ V, ∀ x y, frame z (x * y) = frame z x * frame z y) ∧
                    (∀ z ∈ V, ∀ x j, fderiv ℝ (fun w => frame w x) z (eᵢ j) =
                      frame z x * C₀ j z - C₀ j z * frame z x) ∧
                    (∀ z ∈ V, frame z 1 = 1) ∧
                    (∀ n, ∀ᵐ z ∂volume.restrict V, ∀ j,
                      C₀ j z + (∑ k, M z k j • frame z (B' k (π₀ n z))) = Bc j z ∧
                      C₀ j z + (∑ k, M z k j • frame z (A' (A₁ n) k (π₀ n z))) =
                        φ (matrixRead (F₀ n j z)) ∧
                      ρ₀ (∑ k, M z k j • frame z (c₁ n • Xend (Z n) (π₀ n z) k)) =
                        matrixRead (read i (Ycost n) (α z) (fun _ => Pscale (eᵢ j)))) ∧
                    let W₀ := fun n z => ε₀ • frame z (g' (aBase, dIdx n) (enc (π₀ n z)))
                    let V₀ := fun n z => (1 - ramp n z) • W₀ n z + ramp n z • (1 : Quaternion ℝ)
                    let test := fun n z => ‖V₀ n z‖⁻¹ • V₀ n z
                    ∀ n, ∀ᵐ z ∂volume.restrict V,
                      DifferentiableAt ℝ (test n) z → ‖test n z‖ = 1 → ∀ l : Fin 4,
                      matrixRead (read i (Ycost n) (α z) (fun _ => t • L (eᵢ l))) =
                        ρ₀ (c₁ n • (-((fderiv ℝ (test n) z (eᵢ l) +
                          Bc l z * test n z - test n z * φ (matrixRead (F₀ n l z))) *
                            star (test n z)))) := by
  intro K disk ν omega S
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro P Bundle₀ J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro H Phys read hG hflat hν e c hc j dEnd U
  have hν' : 0 < (ν : ℝ) := by exact_mod_cast hν
  obtain ⟨θ, hm, hθ, hU, hcont, hcharts⟩ :=
    the_moving_four_columns_use_the_actual_end_translations_and_the_same_middle_band
      S hG hν' e c hc
  refine ⟨θ, hm, hθ, hU, hcont, ?_⟩
  intro i R charts X ctr c₀ Ω W D ρ haxis hR hρ hpos hW
    Y F σ E eᵢ x Fraw sgn g A D₀ hraw
    L Pscale t ht ht₁ hscale α P₀ G T hT hzero hId hsmooth hpd
    η q₀ q hread heq hq hqmap
  obtain ⟨C, hC, r, hr, hrT, hrα, hslabs⟩ :=
    hcharts i R haxis hR hρ hpos hW x Fraw sgn g A D₀ hraw
      L Pscale t ht ht₁ hscale T hT hzero hId hsmooth hpd q₀ q hread heq hq hqmap
  refine ⟨C, hC, r, hr, hrT, hrα, ?_⟩
  intro t₀ ht₀ a b V f s Q Q₀ π₀ χ hV hVr hD hQU hf hshift hmid htime
    hrows hα above hend ρ₀ φ hρ₀ hφ F₀ hF mid B A₁ Z Ycost c₁ hB hpull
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
  intro Cend v₀ b₀ toQ pos row Xend B' A' dir hcost
    J₀ aBase dIdx g' qOrig ε₀ s' enc g₁ Q₁ ramp V₁ G₁ hgauge
  obtain ⟨hmeasure, hQQ, hQ₀U, hband, M, hM, hbound, hdir, hmov⟩ :=
    hslabs t₀ a b V f hV hVr hD hQU hf hshift hmid htime
  refine ⟨M, hM, hbound, ?_, hQQ, ?_⟩
  · intro n
    obtain ⟨hmeas, hcontinuous, hmap, hpoint⟩ := hmov n
    refine ⟨hmeas, hcontinuous, hmap, ?_⟩
    intro z hz
    exact (hpoint z hz).2.2.2.1
  have hVT : V ⊆ T := fun _ hz => hrT (Metric.ball_subset_closedBall (hVr hz))
  have hcols : ∀ l j : Fin 4, (Pscale (eᵢ j)).ofLp l = t * (L (eᵢ j)).ofLp l := by
    intro l j
    exact congrArg (fun v : E4 => v.ofLp l) (hscale (eᵢ j))
  let I₀ := 𝓘(ℝ, Model 4)
  let dQ₀ := fun z => (mfderiv I₀ (𝓡 4) Q₀ z).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
  -- Both rows use these same four vectors before and after every end translation.
  let w : E4 → Fin 4 → E4 := fun z j => dQ₀ z (eᵢ j)
  let d := fun y => (mfderiv I₀ (𝓡 4) q₀ y).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
  let Iend := 𝓘(ℝ, F)
  let χend := fun p : NativeP S => ((θ p).1, σ (θ p).2)
  let dχend : NativeP S → Model 4 →L[ℝ] F :=
    fun p => mfderiv (𝓡 4) Iend χend p
  let Fₖ := fun p j => (dχend p).inverse (E j (θ p).2)
  have hw : ∀ z ∈ V, ∀ j,
      w z j = t • ∑ k : Fin 4, (L (eᵢ j)).ofLp k • d (α z) (eᵢ k) ∧
      w z j = ∑ k, M z k j • Fₖ (Q₀ z) k := by
    intro z hz j
    exact hdir z hz j
  have hpullAE : ∀ n, ∀ᵐ z ∂volume.restrict V,
      B n (Q₀ z) = originalActualAdjointTensorPullback S.bundle S.adjoint e
        (f n) (A₁ n) (Q₀ z) := by
    intro n
    filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
    exact hpull n (Q₀ z) (hband hz)
  have hcostAE : ∀ n, ∀ᵐ z ∂volume.restrict V,
      Ycost n (Q₀ z) = c₁ n • originalActualAdjointTensorPullback S.bundle S.adjoint e
        (f n) (Z n) (Q₀ z) := by
    intro n
    filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
    exact hcost n (Q₀ z) (hband hz)
  have hmapQ : MapsTo Q V U := by
    intro z hz
    have he : Q z = Q₀ z := hQQ hz
    rw [he]
    exact hQ₀U hz
  have htranslation : ∀ n, ∀ z ∈ V, f n (Q₀ z) ∈ U ∧ θ (f n (Q₀ z)) = π₀ n z := by
    intro n z hz
    have hp := (hmov n).2.2.2 z hz
    exact ⟨hp.1, hp.2.1⟩
  have hheight : ∀ n z, z ∈ V → (π₀ n z).1 = s' z + (t₀ n : ℝ) - 3 := by
    intro n z _
    change s' z + ((t₀ n - 3 : ℕ) : ℝ) = _
    rw [Nat.cast_sub (ht₀ n), Nat.cast_ofNat, ← add_sub_assoc]
  refine all_three_true_window_rows_enter_the_normalized_moving_equation
    S hG hflat hν x i R A hrows T L Pscale t hT hα hcols hend
    ρ₀ φ hρ₀ hφ F₀ hF e c hc θ hθ q₀ hread V hVT hV hD
    M hQ₀U w hw Q hmeasure hQQ B hB f π₀ A₁ Z Ycost c₁ ?_ hpullAE hcostAE
    V hV.measurableSet (Set.Subset.refl V) J₀ aBase dIdx t₀ s' g' qOrig ε₀ hheight
    (hgauge hmeasure hQQ hmapQ htranslation) ?_
  · intro n z hz
    have hp := (hmov n).2.2.2 z hz
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2⟩
  · intro n z hz
    have hd := ((hmov n).2.2.2 z hz).2.2.2.1 J₀
    exact ⟨hd.1, hd.2.2.1, hd.2.2.2⟩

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
    let read := fun (i : P ⊕ Completion.Surface disk) (h : H) (z : E4) => Sum.elim
      (fun a : P => (continuousMultilinearCurryFin1 ℝ E4 ASDAdjoint.AdjointModel).symm
        (anchoredHomRead ASDAdjoint.AdjointModel a h z))
      (fun s => originalActualOffAxisCoverTensor Bundle₀ J (S.atlas.charts s) 1 h z) i
    ∀ hG : S.GeometryConditions, S.BoundaryIsFlat → 0 < ν →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
      let j := fun x : NativeEndCylinder K e => (c x).val
      let dEnd := endTimeProduct K e
      let U := nativeEndRegion S.completion e
      ∃ θ : NativeP S → ℝ × EndBase K e,
        Measurable θ ∧ (∀ x, θ (j x) = dEnd x) ∧
        IsOpen U ∧ ContinuousOn θ U ∧
        ∀ (i : (NativeP S) ⊕ Completion.Surface disk) (R : ℝ),
        let charts := fun s => S.atlas.charts s
        let X := fun a : (NativeP S) => extChartAt (𝓡 4) a
        let ctr := fun j : (NativeP S) ⊕ Completion.Surface disk => Sum.elim
          (fun a : (NativeP S) => X a a)
          (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) j
        let c₀ := ctr i
        let Ω := Metric.ball c₀ R
        let W : Set (NativeP S) := Sum.elim
          (fun a : (NativeP S) => (X a).source ∩ ((X a) ⁻¹' Ω))
          (fun s => {p : (NativeP S) | p.val ∈ (charts s).chart.chart.target ∧
            dist ((charts s).chart.chart.symm p.val) c₀ < R}) i
        let D := Sum.elim (fun a : (NativeP S) => (X a).target)
          (fun s => ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart) i
        let ρ := Sum.elim (fun a : (NativeP S) =>
          AdjointCoordinateDensity.density S.completion S.metricData.metric a)
          (fun s => actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s)) i
        (∀ s, i = .inr s → ASDGeometry.normalProjection c₀ = 0) →
        0 < R →
        ContinuousOn ρ (Metric.closedBall c₀ (R / 2)) →
        (∀ x ∈ Metric.closedBall c₀ (R / 2), 0 < ρ x) →
        MeasurableSet W →
        let Y := EndBase K e
        let F := ℝ × Model 3
        let σ := fun y : Y =>
          stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
        let E : Fin 4 → Y → F :=
          Fin.cons (fun _ => (1, 0)) (fun k y =>
            (0, mfderiv (𝓡 3) (𝓡 3) σ y
              (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
        let eᵢ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
        ∀ (x : ℕ → S.Configuration) (Fraw : ℕ → ASDClosedGraph.TwoForm S.bundle)
          (sgn : ℝ) (g : E4 → Matrix (Fin 4) (Fin 4) ℝ)
          (A : ℕ → Fin 4 → E4 → ASDAdjoint.AdjointModel)
          (D₀ : ℕ → Fin 4 → Fin 4 → E4 → ASDAdjoint.AdjointModel),
        SameFullPhysicalInput S x Fraw hG i R sgn g A D₀ →
        ∀ (L Pscale : E4 ≃L[ℝ] E4) (t : ℝ),
          0 < t → t < 1 → (∀ z, Pscale z = t • L z) →
          let α := actualAffineCoordinateEquiv c₀ Pscale
          let P₀ := Matrix.of (fun i j : Fin 4 => (L (eᵢ j)) i)
          let G := fun z => P₀ᵀ * (g (α z) * P₀)
          ∀ T : Set E4, IsOpen T → 0 ∈ T → G 0 = 1 →
          ContDiffOn ℝ ∞ G T → (∀ z ∈ T, (G z).PosDef) →
          let η := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (ρ x))
          ∀ q₀ q : E4 → NativeP S,
            (Sum.elim (fun a : (NativeP S) => q₀ = (X a).symm)
            (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart,
              q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z) i) →
            Set.EqOn q q₀ D → Measurable q → η.map q = S.measure.restrict W →
            ∃ C : ℝ≥0∞, C ≠ (⊤ : ℝ≥0∞) ∧ ∃ r : ℝ, 0 < r ∧
            Metric.closedBall 0 r ⊆ T ∧
            α '' Metric.closedBall 0 r ⊆ Metric.ball c₀ (R / 2) ∧
            ∀ t₀ : ℕ → ℕ, (∀ n, 3 ≤ t₀ n) →
            ∀ (a b : ℕ → ℝ) (V : Set E4) (f : ℕ → NativeP S → NativeP S),
              let s := fun n => ((t₀ n - 3 : ℕ) : ℝ)
              let Q := q ∘ α
              let Q₀ := q₀ ∘ α
              let π₀ := fun (n : ℕ) (z : E4) => ((θ (Q z)).1 + s n, (θ (Q z)).2)
              let χ := fun (n : ℕ) (z : E4) => ((π₀ n z).1, σ (π₀ n z).2)
              IsOpen V → V ⊆ Metric.ball 0 r → α '' V ⊆ D →
              MapsTo Q V U →
              (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) U) →
              (∀ n (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
                ∀ hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk),
                  (f n (ASDGeometry.endPoint S.completion e z hz)).val =
                    ASDGeometry.openEndMap (d := disk) e
                      (originalCylinderTimeShift (s n) (Nat.cast_nonneg _) z)) →
              (∀ z ∈ V, actualCompletedHeight disk (Q z).val ∈ Ioo (5 / 2) (129 / 32)) →
              (∀ n, ∀ z ∈ V, actualCompletedHeight disk (Q z).val + s n ∈ Ioo (a n) (b n)) →
              SameOriginalChartRows S x i R A →
              α '' T ⊆ Ω →
              let above := fun (y : E4) (p : P) =>
                Sum.elim (fun a : P => (X a).symm y = p)
                  (fun l => ∃ hy : y ∈ ASDAdjoint.OffAxisSource (G := S.completion) ν (charts l).chart,
                    ASDAdjoint.coverPoint ν (charts l).chart ⟨y, hy⟩ = p) i
              (∀ z ∈ T, ∀ q : P, above (α z) q →
                ∃ (side : Bool) (p : UnitS3 × Completion.PositiveTime),
                  1 < p.2.val ∧ ASDGeometry.openEndMap (d := disk) side p = q.val) →
              ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
                (∀ q : Quaternion ℝ,
                  ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
                  ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
                  ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
                (∀ A : Matrix2, φ A =
                  (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
              ∀ F₀ : ℕ → Fin 4 → E4 → ASDAdjoint.AdjointModel,
                (∀ n, ∀ᵐ z ∂(volume.restrict T), ∀ j,
                  F₀ n j z = t • ∑ k : Fin 4, (L (eᵢ j)).ofLp k • A n k (α z)) →
              let mid := {p : P | p ∈ U ∧ 5 / 2 < actualCompletedHeight disk p.val ∧
                actualCompletedHeight disk p.val < 129 / 32}
              ∀ (B A₁ Z Ycost : ℕ → H) (c₁ : ℕ → ℝ), (∀ n, Phys (x n) (B n)) →
                (∀ n, ∀ p ∈ mid, B n p =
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
                (∀ n, ∀ p ∈ mid, Ycost n p =
                  c₁ n • originalActualAdjointTensorPullback S.bundle S.adjoint e (f n) (Z n) p) →
                ∀ (J₀ : E4 ≃L[ℝ] F) (aBase : ℕ) (dIdx : ℕ → ℕ)
                  (g' : ℕ × ℕ → E4 → Quaternion ℝ) (qOrig : ℕ → ℝ → ℝ) (ε₀ : ℝ),
                let s' := fun z => (θ (Q z)).1
                let enc := fun p : ℝ × Y => J₀.symm (p.1, σ p.2)
                let g₁ := fun n => g' (aBase, dIdx n)
                let Q₁ := fun n => qOrig (dIdx n)
                let ramp := fun n z => qOrig (dIdx n) (s' z + (t₀ n : ℝ) - 3)
                let V₁ := fun n (p : F) =>
                  (1 - Q₁ n p.1) • (ε₀ • g₁ n (J₀.symm p)) + Q₁ n p.1 • (1 : Quaternion ℝ)
                let G₁ := fun n p => ‖V₁ n p‖⁻¹ • V₁ n p
                (Measure.QuasiMeasurePreserving Q (volume.restrict V) S.measure →
                  Set.EqOn Q Q₀ V → MapsTo Q V U →
                  (∀ n, ∀ z ∈ V, f n (Q₀ z) ∈ U ∧ θ (f n (Q₀ z)) = π₀ n z) →
                  (∀ n, ∀ᵐ z ∂volume.restrict V,
                    let p := χ n z
                    DifferentiableAt ℝ (G₁ n) p ∧
                    (∀ k, fderiv ℝ (G₁ n) p (E k (π₀ n z).2) + B' k (π₀ n z) * G₁ n p -
                      G₁ n p * A' (A₁ n) k (π₀ n z) + Xend (Z n) (π₀ n z) k * G₁ n p = 0))) →
                ∃ M : E4 → Matrix (Fin 4) (Fin 4) ℝ,
                  (∀ k i, ContinuousOn (fun z => M z k i) V) ∧
                  (∀ z ∈ V, ∀ j, ∑ k, (M z k j) ^ 2 ≤ (2 : ℝ) ^ 2) ∧
                  (∀ n, Measurable (π₀ n) ∧ ContinuousOn (π₀ n) V ∧
                    Measure.map (π₀ n) (volume.restrict V) ≤ C •
                      (((volume : Measure ℝ).restrict (Icc (a n) (b n))).prod (endBaseVolume K ν e)) ∧
                    ∀ z ∈ V,
                    ∀ J : E4 ≃L[ℝ] F,
                      let ψ := J.symm ∘ χ n
                      ContDiffAt ℝ 1 ψ z ∧ (fderiv ℝ ψ z).IsInvertible ∧
                      fderiv ℝ ψ z = J.symm.toContinuousLinearMap.comp (fderiv ℝ (χ n) z) ∧
                      ∀ i, fderiv ℝ ψ z (eᵢ i) =
                        ∑ k, M z k i • J.symm (E k (π₀ n z).2)) ∧
                  Set.EqOn Q Q₀ V ∧
                  ∃ (Bc : Fin 4 → E4 → Quaternion ℝ)
                    (frame : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ) (C₀ : Fin 4 → E4 → Quaternion ℝ),
                    (∀ j, ContDiffOn ℝ ∞ (Bc j) T ∧ ∀ z, (Bc j z).re = 0) ∧
                    (∀ z ∈ T, ∀ j k,
                      dir j (Bc k) z - dir k (Bc j) z + Bc j z * Bc k z - Bc k z * Bc j z = 0) ∧
                    ContDiffOn ℝ ∞ (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) V ∧
                    (∀ x, ContDiffOn ℝ 1 (fun z => frame z x) V) ∧
                    (∀ z ∈ V, ∀ x y, frame z (x * y) = frame z x * frame z y) ∧
                    (∀ z ∈ V, ∀ x j, fderiv ℝ (fun w => frame w x) z (eᵢ j) =
                      frame z x * C₀ j z - C₀ j z * frame z x) ∧
                    (∀ z ∈ V, frame z 1 = 1) ∧
                    (∀ n, ∀ᵐ z ∂volume.restrict V, ∀ j,
                      C₀ j z + (∑ k, M z k j • frame z (B' k (π₀ n z))) = Bc j z ∧
                      C₀ j z + (∑ k, M z k j • frame z (A' (A₁ n) k (π₀ n z))) =
                        φ (matrixRead (F₀ n j z)) ∧
                      ρ₀ (∑ k, M z k j • frame z (c₁ n • Xend (Z n) (π₀ n z) k)) =
                        matrixRead (read i (Ycost n) (α z) (fun _ => Pscale (eᵢ j)))) ∧
                    let W₀ := fun n z => ε₀ • frame z (g' (aBase, dIdx n) (enc (π₀ n z)))
                    let V₀ := fun n z => (1 - ramp n z) • W₀ n z + ramp n z • (1 : Quaternion ℝ)
                    let test := fun n z => ‖V₀ n z‖⁻¹ • V₀ n z
                    ∀ n, ∀ᵐ z ∂volume.restrict V,
                      DifferentiableAt ℝ (test n) z → ‖test n z‖ = 1 → ∀ l : Fin 4,
                      matrixRead (read i (Ycost n) (α z) (fun _ => t • L (eᵢ l))) =
                        ρ₀ (c₁ n • (-((fderiv ℝ (test n) z (eᵢ l) +
                          Bc l z * test n z - test n z * φ (matrixRead (F₀ n l z))) *
                            star (test n z)))) := the_moving_column_choice_also_carries_every_normalized_cost_test.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheMovingColumnChoiceAlsoCarriesEveryNormalizedCostTest
