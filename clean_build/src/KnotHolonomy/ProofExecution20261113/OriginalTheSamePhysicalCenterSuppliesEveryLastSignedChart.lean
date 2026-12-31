import KnotHolonomy.ProofExecution20261113.OriginalTheActualLastSignChartUsesTheSingleBoundedTable
import KnotHolonomy.ProofExecution20261113.OriginalTheOneSignedPhysicalCenterCanBeConsumedOnTheFixedMiddleBand
import Pro002Resume.OriginalEndJointRankOneCoefficients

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
open KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open KnotHolonomy.ProofExecution20261113.OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open CovariantSobolev CobordismPerturbations
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalASDRegularSourcePRO002NativeEndJointNorm
open Pro002Resume.OriginalEndJointRankOneCoefficients
open scoped ENNReal
open KnotHolonomy.ProofExecution20261113.OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint (SameFullPhysicalInput)
local notation "E4" => KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets.E4
open KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck)
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)
open KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows (Gram firstPairs)
open KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (Ball)
open KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts (StrongReadAt)
open OriginalTheOneSignedPhysicalCenterCanBeConsumedOnTheFixedMiddleBand
local notation "Quat" => Quaternion ℝ

local notation "ℍᵣ" => Quaternion ℝ
open OriginalTheActualLastSignChartUsesTheSingleBoundedTable

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalCenterSuppliesEveryLastSignedChart

universe u

private theorem last_slab_bounds (k N t : ℕ) (a b : ℝ)
    (hN : k + (k + 1) + 12 + (k + 1)^6 ≤ N)
    (ht : N - (k + 1) - 3 ≤ t ∧ t < N - 3)
    (ha : a ≤ (k : ℝ)) (hb : (N : ℝ) - 1 < b) :
    a ≤ (t : ℝ) - 1 ∧ (t : ℝ) + 2 ≤ b := by
  have h₁ : k + 1 ≤ t := by omega
  have h₂ : t + 3 ≤ N := by omega
  have h₁' : (k : ℝ) + 1 ≤ t := by exact_mod_cast h₁
  have h₂' : (t : ℝ) + 3 ≤ N := by exact_mod_cast h₂
  constructor
  · linarith only [ha, h₁']
  · linarith only [hb, h₂']

theorem the_same_physical_center_supplies_every_last_signed_chart :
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
    ∀ Good : H → ℝ → ℝ → ℝ → (ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) → Prop,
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
                    (∫ z, ∑ i, ∑ j, g₁ i j z * ⟪R i z, u j z⟫_ℝ ∂τ) = 0)) →
    ∀ (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
        ∀ (a : ℕ → S.Configuration) (A₁ : ℕ → H), (∀ n, Phys (a n) (A₁ n)) →
        let len := fun n : ℕ => n + 1
        let mass := fun (x : S.Configuration) (p : P) => ∑ j, ‖x.val j p‖ ^ 2
        ∀ N : ℕ → ℕ,
          (∀ n, n + len n + 12 + len n ^ 6 ≤ N n) →
          (∀ n, (∫ p in {p : P | ((N n - len n - 4 : ℕ) : ℝ) ≤ actualCompletedHeight disk p.val},
            mass (a n) p ∂S.measure) ≤ (1/4 : ℝ)^n) →
        ∀ (d t₀ : ℕ → ℕ), (∀ n, n ≤ d n) →
          (∀ n, N (d n) - len (d n) - 3 ≤ t₀ n ∧ t₀ n < N (d n) - 3) →
      let Uend := nativeEndRegion S.completion e
      let μ₀ := S.measure
      let plus := ASDClosedGraph.selfDualPart Bundle₀ S.metricData.metric
      let m := ASDGeometry.openEndMap (d := disk) e
      let Ω := {q : Completion.Ambient disk | q ∈ Set.range m ∧
        5 / 2 < actualCompletedHeight disk q ∧ actualCompletedHeight disk q < 129 / 32}
      IsOpen Ω →
      let Ω₀ := {q : P | q.val ∈ Ω}
      ∀ (y : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm Bundle₀)
        (f : ℕ → Lp ActualReadVector 2 μ₀) (E₀ : ℝ),
        0 ≤ E₀ → E₀ < 4 * Real.pi^2 →
        (∀ n, sameNativeWeakCurvature S (y n) (F n)) →
        (∀ n, (fun q => f n q) =ᵐ[μ₀] readOriginalFullCurvature S (F n)) →
        (∀ n, ∀ Q ⊆ Ω₀, (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ₀) ≤ E₀) →
        (∀ n, ∀ᵐ q ∂μ₀, q ∈ Ω₀ → readOriginalFullCurvature S (plus (F n)) q = 0) →
        (∀ n, ∀ Q ⊆ Ω₀, (ν : ℝ) * (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ₀) ≤ E₀) →
      (∀ n, 3 ≤ t₀ n) →
      let _left := fun n => (t₀ n : ℝ) - 1
      let _right := fun n => (t₀ n : ℝ) + 2
      let shift := fun n => ((t₀ n - 3 : ℕ) : ℝ)
      ∀ fshift : ℕ → P → P,
      (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (fshift n) Uend) →
      (∀ n (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
        ∀ hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk),
          (fshift n (ASDGeometry.endPoint S.completion e z hz)).val =
            ASDGeometry.openEndMap (d := disk) e
              (originalCylinderTimeShift (shift n) (Nat.cast_nonneg _) z)) →
      let band := {p : P | p ∈ Uend ∧ 5 / 2 < actualCompletedHeight disk p.val ∧
        actualCompletedHeight disk p.val < 129 / 32}
      ∀ B : ℕ → H, (∀ n, Phys (y n) (B n)) →
        (∀ n, ∀ p ∈ band, B n p =
          originalActualAdjointTensorPullback S.bundle S.adjoint e (fshift n) (A₁ (d n)) p) →
          let σ := fun n => ((↑(d n + 1 : ℕ) : ℝ) ^ 2)
          Tendsto (fun n => (y n).val) atTop (𝓝 0) →
          Tendsto (fun n => σ n • (y n).val) atTop (𝓝 0) →
      ∀ (a₀ b₀ err : ℕ → ℝ) (v : ℕ → ℝ × Y → Quat × PiLp 2 (fun _ : Fin 4 => Quat))
        (Emax : ℝ),
        (∀ n, Good (A₁ (d n)) (a₀ n) (b₀ n) (err n) (v n)) →
        (∀ n, a₀ n ≤ (d n : ℝ) ∧ (N (d n) : ℝ) - 1 < b₀ n) →
        0 ≤ Emax → (∀ n, err n ≤ Emax) →
          let X₀ := ↥(Set.Icc (3 : ℝ) 4) × Y
          let Y₀ := ↥(Set.Icc (3 : ℝ) 4) × UnitS3
          let ι := fun x : X₀ => ((x.1, x.2.val) : Y₀)
          let st := fun y : Y =>
            stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
        ∀ (J₀ : E4 ≃L[ℝ] (ℝ × Model 3)) (raw : ℕ → E4 → Quat),
          let enc := fun u : ℝ × Y => J₀.symm (u.1, st u.2)
          (∀ n u, raw n (enc u) = (v n u).1) →
          ∀ p : Y₀, p ∈ closure (Set.range ι) →
          ∀ s : ℕ → ℕ, StrictMono s →
          ∃ r : ℕ → ℕ, StrictMono r ∧
          let s' := s ∘ r
        ∃ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
            (U : Set E4) (x₀ : E4) (R₀ ε : ℝ)
            (G : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quaternion ℝ)
            (D₁ : Fin 4 → ℕ → E4 → Quaternion ℝ)
            (_b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
            (_coord : (Fin 2 × Fin 2) ≃ Fin 4)
            (r' : ℕ → Fin 4 → E4 → Quaternion ℝ)
            (a : ℕ → Fin 4 → Fin 4 → E4 → Quaternion ℝ)
            (w₀ : ℕ → E4 → Quaternion ℝ),
          let normal := fun x : E4 => (WithLp.ofLp (split x)).2
          let Z := {x : E4 | normal x = 0}
          let C := fun i n z => B i z + D₁ i n z
          let A := fun n i => C i n
          let d₀ := fun (i : Fin 4) (v : E4 → Quaternion ℝ)
            (x : E4) =>
              fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
          let D := fun (C E : Fin 4 → E4 → Quaternion ℝ)
            (i : Fin 4) (v : E4 → Quaternion ℝ) x =>
              d₀ i v x + E i x * v x - v x * C i x
          let J := fun (z : Fin 4 → Fin 4 → E4 → Quaternion ℝ)
            (C : Fin 4 → E4 → Quaternion ℝ)
            (x : E4) (i j : Fin 4) =>
              z i j x - z j i x + C i x * C j x - C j x * C i x
          let E₀ := fun (W : Set E4) n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict W)).toReal
          let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
          let V := U \ Z
          let μ := volume.restrict V
          IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ball ∧ 0 < R₀ ∧
          Metric.closedBall x₀ R₀ ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
          |ε| = 1 ∧
          ContDiffOn ℝ ∞ G U ∧ (∀ x ∈ U, (G x).PosDef) ∧
          ContDiffOn ℝ ∞ ρ U ∧ (∀ i, ContDiffOn ℝ ∞ (B i) U) ∧
          G x₀ = 1 ∧ ρ x₀ = 1 ∧
          (∀ x ∈ U, ∀ i j, J (fun i j => d₀ i (B j)) B x i j = 0) ∧
          (∀ j, StrongReadAt 3 x₀ (C j)) ∧
          (∀ i, StrongReadAt 3 x₀ (fun n z => (((d (s' n) + 1 : ℕ) : ℝ) ^ 2) • D₁ i n z)) ∧
          (∀ n,
                (∀ i, MemLp (r' n i) 2 (volume.restrict U)) ∧
                (∀ O : Set E4, IsOpen O → IsCompact (closure O) → closure O ⊆ V →
                  ∀ i j, MemLp (a n i j) 2 (volume.restrict O) ∧
                    weakSixLocalDirection O (A n j) (a n i j) i) ∧
                (∀ᵐ x ∂μ, ∀ k : Fin 3,
                  J (a n) (A n) x (pairFirst (firstPairs k)) (pairSecond (firstPairs k)) +
                    ε • (∑ q : Fin 6, physicalHodgeCoefficient (G x) (firstPairs k) q •
                      J (a n) (A n) x (pairFirst q) (pairSecond q)) = 0) ∧
                (∀ i, ContinuousOn (A n i) V) ∧
                MemLp (w₀ n) 2 μ ∧
                (∀ φ : E4 → Quaternion ℝ,
                  ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
                  (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂μ) +
                    (∫ x, ⟪w₀ n x, D (A n) B i φ x⟫_ℝ ∂μ) = 0) ∧
                  (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' n i x, D (A n) B j φ x⟫_ℝ ∂μ) = 0)) ∧
            (∀ x ∈ U, 0 < ρ x) ∧
            (∀ n i, ContinuousOn (C i n) U) ∧
            (∀ n i z, z ∈ U → (B i z).re = 0 ∧ (C i n z).re = 0) ∧
          Tendsto (E₀ U) atTop (𝓝 0) ∧
          Tendsto (fun n => |(((d (s' n) + 1 : ℕ) : ℝ) ^ 2)| * E₀ U n) atTop (𝓝 0) ∧
          let j := fun n => t₀ (s' n)
          ∃ (W : Set E4) (π₀ : ℕ → E4 → ℝ × EndBase K e) (frame : E4 → Quat ≃ₗᵢ[ℝ] Quat),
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
            (∀ n, ∀ᵐ z ∂volume.restrict W, w₀ n z = frame z (raw (s' n) (χ n z))) := by
  intro K disk ν omega S
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro P Bundle₀ J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro H Phys G I chartAt base ctr trivAt valid Amb X hG hflat hν e ψ hψ Y Good hchoose
    c hc a A₁ hA len mass N hN hTail d t₀ hd ht₀range
    Uend μ₀ plus m Ω hΩ Ω₀ y F f E₀ hE hsmall hy hf hmass hself hweighted
    ht₀ _left _right shift fshift hsmooth hshift band B hB hpull σ hy0 hscale
    a₀ b₀ err v Emax hgood hle hmax herr X₀ Y₀ ι st J₀ raw enc hrawTable p hpcl s hs
  obtain ⟨_θ, _, _, _, _, chooseCenter⟩ := hchoose c hc
  obtain ⟨hheight, hrange, windows⟩ := chooseCenter p hpcl
  let Fend : Y₀ → Completion.Ambient disk := fun w =>
    m (w.2, ⟨w.1.val, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) w.1.property.1⟩)
  have hp : Fend p ∈ Ω :=
    ⟨hrange, lt_of_lt_of_le (by norm_num : (5 : ℝ) / 2 < 3) hheight.1,
      lt_of_le_of_lt hheight.2 (by norm_num : (4 : ℝ) < 129 / 32)⟩
  -- Choose the signed chart at the physical limit of this particular sequence.
  obtain ⟨i, hi, L, t, R, α, haxis, hR, hvalid, ht, hα, hball, hdeck, hmid,
      T, hopen, hzero, hT, ht₁, sgn, g, A, D₀, hraw, hId, hGlocal, hpd, hrows,
      ρ₀, F₀, hρ₀, hF₀, hAq, σ', hσ', hTB, R₀, hR₀, hbox, ε, hε, C, Yg,
      hstrong, hcont, hgauge, hasd⟩ :=
    the_one_signed_physical_center_can_be_consumed_on_the_fixed_middle_band
      S hG (Nat.zero_lt_one.trans hν) e ψ hψ hΩ y F f E₀ hE hsmall hy hf hmass hself
      hweighted (Fend p) hp s hs
  obtain ⟨density, hone, hdensity, hpositive, c₁, hc₁, split, _, _, ρ, hρ, hUT,
      _, hw, hvw, hwu, hμ, slabs⟩ :=
    windows i hi L t R α haxis hR hvalid ht hα hball hdeck hmid T hopen hzero hT ht₁
      y F sgn g A D₀ hraw hId hGlocal hpd hrows
  obtain ⟨Bc, frame, π₀, hBc, hflatB, hπ, hframe, hmap, hdom, honeFrame, hsample,
      ⟨M, hM, _, hdiff⟩, htest⟩ :=
    slabs t₀ ht₀ fshift hsmooth hshift ρ₀ hρ₀ F₀ hF₀ B (A₁ ∘ d) hB hpull hAq
  refine ⟨σ', hσ', ?_⟩
  intro s'
  have hs' : StrictMono s' := hs.comp hσ'
  let eᵢ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
  let P₀ := Matrix.of (fun i j : Fin 4 => (L (eᵢ j)) i)
  let Glocal := fun z => P₀ᵀ * (g (α z) * P₀)
  let U := Metric.ball (0 : E4) ρ
  let charts := fun s => S.atlas.charts s
  let Dsrc := Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
    (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) i
  let W := U ∩ α ⁻¹' Dsrc
  have hW : volume.restrict W = volume.restrict U := by
    apply le_antisymm (Measure.restrict_mono hwu le_rfl)
    exact hμ.ge.trans (Measure.restrict_mono hvw le_rfl)
  have himage : α '' U ⊆ Metric.ball (ctr i) R := by
    have hsub : U ⊆ Metric.closedBall (0 : E4) 1 :=
      (hUT.trans hT).trans (Metric.closedBall_subset_closedBall (by norm_num))
    exact (Set.image_mono hsub).trans hball
  refine the_actual_last_sign_chart_uses_the_single_bounded_table
    S hG hflat hν i R hR hvalid haxis L t ht α hα hdeck U T
    (Metric.mem_ball_self hρ) hUT hTB himage Metric.isOpen_ball e hmid y A hrows
    ρ₀ ψ hρ₀ hψ F₀ hF₀ (hUT.trans hT) hball c hc a A₁ hA N hN hTail d t₀ hd ht₀range
    hy0 hscale hAq c₁ hc₁ W hW π₀ (fun n => (hdom n).1) (fun n => (hdom n).2)
    frame M hM Bc (fun j => (hBc j).1) hdiff s' hs'
    split R₀ ε Glocal density Emax hR₀ hbox hε hGlocal hpd hdensity hpositive
    (fun j z _ => (hBc j).2 z) hId hone hflatB hasd hvw hwu hμ
    J₀ p raw v err hrawTable hmax herr hw (fun n z hz => hπ n z hz J₀)
    hframe hmap honeFrame hsample ?_
  intro n
  obtain ⟨ha, hb⟩ := last_slab_bounds (d n) (N (d n)) (t₀ n) (a₀ n) (b₀ n)
    (hN (d n)) (ht₀range n) (hle n).1 (hle n).2
  obtain ⟨W₁, b', R', _, _, hw₁, _, _, _, hnorm, _, _, hscaled, hpair⟩ :=
    htest n (a₀ n) (b₀ n) (err n) (v n) (hgood n) ha hb
  refine ⟨W₁, R', hw₁, hnorm, hscaled (d n) (N (d n)) (hle n).1 (hN (d n))
    (hle n).2 (ht₀range n).1 (ht₀range n).2, ?_⟩
  intro φ hφ hcφ hsφ
  have hh := hpair φ hφ hcφ hsφ
  exact ⟨hh.2.1, hh.2.2.2⟩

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
    ∀ Good : H → ℝ → ℝ → ℝ → (ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) → Prop,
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
                    (∫ z, ∑ i, ∑ j, g₁ i j z * ⟪R i z, u j z⟫_ℝ ∂τ) = 0)) →
    ∀ (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
        ∀ (a : ℕ → S.Configuration) (A₁ : ℕ → H), (∀ n, Phys (a n) (A₁ n)) →
        let len := fun n : ℕ => n + 1
        let mass := fun (x : S.Configuration) (p : P) => ∑ j, ‖x.val j p‖ ^ 2
        ∀ N : ℕ → ℕ,
          (∀ n, n + len n + 12 + len n ^ 6 ≤ N n) →
          (∀ n, (∫ p in {p : P | ((N n - len n - 4 : ℕ) : ℝ) ≤ actualCompletedHeight disk p.val},
            mass (a n) p ∂S.measure) ≤ (1/4 : ℝ)^n) →
        ∀ (d t₀ : ℕ → ℕ), (∀ n, n ≤ d n) →
          (∀ n, N (d n) - len (d n) - 3 ≤ t₀ n ∧ t₀ n < N (d n) - 3) →
      let Uend := nativeEndRegion S.completion e
      let μ₀ := S.measure
      let plus := ASDClosedGraph.selfDualPart Bundle₀ S.metricData.metric
      let m := ASDGeometry.openEndMap (d := disk) e
      let Ω := {q : Completion.Ambient disk | q ∈ Set.range m ∧
        5 / 2 < actualCompletedHeight disk q ∧ actualCompletedHeight disk q < 129 / 32}
      IsOpen Ω →
      let Ω₀ := {q : P | q.val ∈ Ω}
      ∀ (y : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm Bundle₀)
        (f : ℕ → Lp ActualReadVector 2 μ₀) (E₀ : ℝ),
        0 ≤ E₀ → E₀ < 4 * Real.pi^2 →
        (∀ n, sameNativeWeakCurvature S (y n) (F n)) →
        (∀ n, (fun q => f n q) =ᵐ[μ₀] readOriginalFullCurvature S (F n)) →
        (∀ n, ∀ Q ⊆ Ω₀, (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ₀) ≤ E₀) →
        (∀ n, ∀ᵐ q ∂μ₀, q ∈ Ω₀ → readOriginalFullCurvature S (plus (F n)) q = 0) →
        (∀ n, ∀ Q ⊆ Ω₀, (ν : ℝ) * (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ₀) ≤ E₀) →
      (∀ n, 3 ≤ t₀ n) →
      let _left := fun n => (t₀ n : ℝ) - 1
      let _right := fun n => (t₀ n : ℝ) + 2
      let shift := fun n => ((t₀ n - 3 : ℕ) : ℝ)
      ∀ fshift : ℕ → P → P,
      (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (fshift n) Uend) →
      (∀ n (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
        ∀ hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk),
          (fshift n (ASDGeometry.endPoint S.completion e z hz)).val =
            ASDGeometry.openEndMap (d := disk) e
              (originalCylinderTimeShift (shift n) (Nat.cast_nonneg _) z)) →
      let band := {p : P | p ∈ Uend ∧ 5 / 2 < actualCompletedHeight disk p.val ∧
        actualCompletedHeight disk p.val < 129 / 32}
      ∀ B : ℕ → H, (∀ n, Phys (y n) (B n)) →
        (∀ n, ∀ p ∈ band, B n p =
          originalActualAdjointTensorPullback S.bundle S.adjoint e (fshift n) (A₁ (d n)) p) →
          let σ := fun n => ((↑(d n + 1 : ℕ) : ℝ) ^ 2)
          Tendsto (fun n => (y n).val) atTop (𝓝 0) →
          Tendsto (fun n => σ n • (y n).val) atTop (𝓝 0) →
      ∀ (a₀ b₀ err : ℕ → ℝ) (v : ℕ → ℝ × Y → Quat × PiLp 2 (fun _ : Fin 4 => Quat))
        (Emax : ℝ),
        (∀ n, Good (A₁ (d n)) (a₀ n) (b₀ n) (err n) (v n)) →
        (∀ n, a₀ n ≤ (d n : ℝ) ∧ (N (d n) : ℝ) - 1 < b₀ n) →
        0 ≤ Emax → (∀ n, err n ≤ Emax) →
          let X₀ := ↥(Set.Icc (3 : ℝ) 4) × Y
          let Y₀ := ↥(Set.Icc (3 : ℝ) 4) × UnitS3
          let ι := fun x : X₀ => ((x.1, x.2.val) : Y₀)
          let st := fun y : Y =>
            stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
        ∀ (J₀ : E4 ≃L[ℝ] (ℝ × Model 3)) (raw : ℕ → E4 → Quat),
          let enc := fun u : ℝ × Y => J₀.symm (u.1, st u.2)
          (∀ n u, raw n (enc u) = (v n u).1) →
          ∀ p : Y₀, p ∈ closure (Set.range ι) →
          ∀ s : ℕ → ℕ, StrictMono s →
          ∃ r : ℕ → ℕ, StrictMono r ∧
          let s' := s ∘ r
        ∃ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
            (U : Set E4) (x₀ : E4) (R₀ ε : ℝ)
            (G : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quaternion ℝ)
            (D₁ : Fin 4 → ℕ → E4 → Quaternion ℝ)
            (_b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
            (_coord : (Fin 2 × Fin 2) ≃ Fin 4)
            (r' : ℕ → Fin 4 → E4 → Quaternion ℝ)
            (a : ℕ → Fin 4 → Fin 4 → E4 → Quaternion ℝ)
            (w₀ : ℕ → E4 → Quaternion ℝ),
          let normal := fun x : E4 => (WithLp.ofLp (split x)).2
          let Z := {x : E4 | normal x = 0}
          let C := fun i n z => B i z + D₁ i n z
          let A := fun n i => C i n
          let d₀ := fun (i : Fin 4) (v : E4 → Quaternion ℝ)
            (x : E4) =>
              fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
          let D := fun (C E : Fin 4 → E4 → Quaternion ℝ)
            (i : Fin 4) (v : E4 → Quaternion ℝ) x =>
              d₀ i v x + E i x * v x - v x * C i x
          let J := fun (z : Fin 4 → Fin 4 → E4 → Quaternion ℝ)
            (C : Fin 4 → E4 → Quaternion ℝ)
            (x : E4) (i j : Fin 4) =>
              z i j x - z j i x + C i x * C j x - C j x * C i x
          let E₀ := fun (W : Set E4) n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict W)).toReal
          let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
          let V := U \ Z
          let μ := volume.restrict V
          IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ball ∧ 0 < R₀ ∧
          Metric.closedBall x₀ R₀ ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
          |ε| = 1 ∧
          ContDiffOn ℝ ∞ G U ∧ (∀ x ∈ U, (G x).PosDef) ∧
          ContDiffOn ℝ ∞ ρ U ∧ (∀ i, ContDiffOn ℝ ∞ (B i) U) ∧
          G x₀ = 1 ∧ ρ x₀ = 1 ∧
          (∀ x ∈ U, ∀ i j, J (fun i j => d₀ i (B j)) B x i j = 0) ∧
          (∀ j, StrongReadAt 3 x₀ (C j)) ∧
          (∀ i, StrongReadAt 3 x₀ (fun n z => (((d (s' n) + 1 : ℕ) : ℝ) ^ 2) • D₁ i n z)) ∧
          (∀ n,
                (∀ i, MemLp (r' n i) 2 (volume.restrict U)) ∧
                (∀ O : Set E4, IsOpen O → IsCompact (closure O) → closure O ⊆ V →
                  ∀ i j, MemLp (a n i j) 2 (volume.restrict O) ∧
                    weakSixLocalDirection O (A n j) (a n i j) i) ∧
                (∀ᵐ x ∂μ, ∀ k : Fin 3,
                  J (a n) (A n) x (pairFirst (firstPairs k)) (pairSecond (firstPairs k)) +
                    ε • (∑ q : Fin 6, physicalHodgeCoefficient (G x) (firstPairs k) q •
                      J (a n) (A n) x (pairFirst q) (pairSecond q)) = 0) ∧
                (∀ i, ContinuousOn (A n i) V) ∧
                MemLp (w₀ n) 2 μ ∧
                (∀ φ : E4 → Quaternion ℝ,
                  ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
                  (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂μ) +
                    (∫ x, ⟪w₀ n x, D (A n) B i φ x⟫_ℝ ∂μ) = 0) ∧
                  (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' n i x, D (A n) B j φ x⟫_ℝ ∂μ) = 0)) ∧
            (∀ x ∈ U, 0 < ρ x) ∧
            (∀ n i, ContinuousOn (C i n) U) ∧
            (∀ n i z, z ∈ U → (B i z).re = 0 ∧ (C i n z).re = 0) ∧
          Tendsto (E₀ U) atTop (𝓝 0) ∧
          Tendsto (fun n => |(((d (s' n) + 1 : ℕ) : ℝ) ^ 2)| * E₀ U n) atTop (𝓝 0) ∧
          let j := fun n => t₀ (s' n)
          ∃ (W : Set E4) (π₀ : ℕ → E4 → ℝ × EndBase K e) (frame : E4 → Quat ≃ₗᵢ[ℝ] Quat),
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
            (∀ n, ∀ᵐ z ∂volume.restrict W, w₀ n z = frame z (raw (s' n) (χ n z))) := the_same_physical_center_supplies_every_last_signed_chart.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalCenterSuppliesEveryLastSignedChart
