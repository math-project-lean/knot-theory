import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalCenterSuppliesEveryLastSignedChart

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
open OriginalTheSamePhysicalCenterSuppliesEveryLastSignedChart

namespace KnotHolonomy.ProofExecution20261113.OriginalTheLastSignedChartIsAvailableForEverySlotOfOneFixedTable

universe u

private theorem last_slot_range (k N d : ℕ)
    (hN : k + (k + 1) + 12 + (k + 1)^6 ≤ N) (hd : d < k + 1) :
    N - (k + 1) - 3 ≤ N - (k + 1) - 3 + d ∧ N - (k + 1) - 3 + d < N - 3 := by
  omega

theorem the_last_signed_chart_is_available_for_every_slot_of_one_fixed_table :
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
    let E := Bundle₀
    let μ := S.measure
    let order₀ := S.order - 1
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let W := fun (e : Bool) (t l : ℕ) =>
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
    let Tan := TangentSpace (𝓡 4) (M := P)
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    ∀ (Rfull : ℕ → TF) (v : ℕ → Lp ActualReadVector 2 μ) (D : ℝ),
      let Xsub := originalNativeSobolevSubmodule S 1 order₀
      let encode := fun a : S.Configuration => (⟨a.val, by
        change a.val ∈ (Xsub : Set (ASDDomains.JetSpace μ 1 order₀))
        rw [show (Xsub : Set (ASDDomains.JetSpace μ 1 order₀)) = _ from
          originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 order₀]
        exact a.property⟩ : Xsub)
      (∀ (d : ℕ → ℕ), (∀ n, n ≤ d n) → ∀ (t : ℕ → ℕ),
          (∀ n, N (d n) - len (d n) - 3 ≤ t n ∧ t n < N (d n) - 3) →
          ∃ (f : ℕ → OpenPartialHomeomorph P P) (y : ℕ → S.Configuration) (B : ℕ → H),
            (∀ n, 2*n+5 ≤ t n ∧
              3 ≤ t n ∧ W e (t n) 1 ⊆ {p : P | ((N (d n) - len (d n) - 4 : ℕ) : ℝ) ≤ h p} ∧
              let τ := (((t n) - 3 : ℕ) : ℝ)
              let ha : 0 ≤ τ := Nat.cast_nonneg _
              (f n).source = U e ∧ (f n).target = {q | q ∈ U e ∧ 1 + τ < h q} ∧
              ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (f n).source ∧
              ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n).symm (f n).target ∧
              (∀ q ∈ U e, ∀ (u v : TangentSpace (𝓡 4) q),
                S.metricData.metric.tensor q u v =
                  S.metricData.metric.tensor ((f n) q)
                    (mfderiv (𝓡 4) (𝓡 4) ((f n) : P → P) q u)
                    (mfderiv (𝓡 4) (𝓡 4) ((f n) : P → P) q v)) ∧
              (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
                ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
                  ((f n) (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift τ ha z)) ∧
              (∀ q ∈ U e, h ((f n) q) = h q + τ) ∧
              (let push : P → P := by classical exact (U e).piecewise (f n) id
               MeasurePreserving push (μ.restrict (U e)) (μ.restrict (f n).target) ∧
               ∀ l : ℕ, l ≤ 1 →
                 MeasurePreserving push (μ.restrict (W e 3 l)) (μ.restrict (W e (t n) l))) ∧
              Phys (y n) (B n) ∧
              (∀ p ∈ mid e, (B n) p = originalActualAdjointTensorPullback E J e (f n) (A₁ (d n)) p) ∧
              (∀ j : Fin (order₀+1),
                (∀ᵐ q ∂μ.restrict (mid e), ‖(y n).val j q‖ = ‖(a (d n)).val j ((f n) q)‖) ∧
                (∀ᵐ q ∂μ, q ∉ W e 3 1 → (y n).val j q = 0)) ∧
              (∫ p in W e 3 0, mass (y n) p ∂μ) = (∫ p in W e (t n) 0, mass (a (d n)) p ∂μ) ∧
              ‖(y n).val‖ ^ 2 ≤ D * (∫ p in W e (t n) 1, mass (a (d n)) p ∂μ) ∧
              ‖(y n).val‖ ^ 2 ≤ D * (1/4 : ℝ)^(d n)) ∧
            Tendsto (fun n => encode (y n)) atTop (𝓝 0) ∧
            Tendsto (fun n => (len (d n) : ℝ) • encode (y n)) atTop (𝓝 0) ∧
            Tendsto (fun n => (len (d n) : ℝ)^2 • encode (y n)) atTop (𝓝 0) ∧
            (∀ c : ℕ → ℝ, (∀ n, |c n| ≤ (len (d n) : ℝ)^2) →
              Tendsto (fun n => c n • encode (y n)) atTop (𝓝 0)) ∧
            let Ω := (Set.range (Emap e) ∩ (actualCompletedHeight disk) ⁻¹' Set.Ioi 1) ∩
              (actualCompletedHeight disk) ⁻¹' Set.Ioo (5/2) (129/32)
            let E₀ : ℝ := (15/16) * (4 * Real.pi^2)
            IsOpen Ω ∧ mid e = (fun q : P => q.val) ⁻¹' Ω ∧
            (∀ p ∈ Set.range (Emap e), actualCompletedHeight disk p ∈ Set.Icc 3 4 → p ∈ Ω) ∧
            0 ≤ E₀ ∧ E₀ < 4 * Real.pi^2 ∧
            ∃ (F' : ℕ → TF) (u : ℕ → Lp ActualReadVector 2 μ),
              (∀ n, sameNativeWeakCurvature S (y n) (F' n)) ∧
              (∀ n, (fun q => u n q) =ᵐ[μ] readOriginalFullCurvature S (F' n)) ∧
              (∀ n, ∀ Q ⊆ mid e, (∫ q in Q, ‖u n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
              (∀ n, ∀ᵐ q ∂μ, q ∈ mid e → readOriginalFullCurvature S (plus (F' n)) q = 0) ∧
              (∀ n, ∀ Q ⊆ mid e, (ν : ℝ) * (∫ q in Q, ‖u n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
              (∀ n, ∀ᵐ p ∂μ.restrict (mid e), ∀ w : Fin 2 → Tan p,
                F' n p w = originalActualAdjointTensorPullback E J e (f n)
                  (fun q => (Rfull (d n) q).toContinuousMultilinearMap) p w) ∧
              (∀ n, ∀ᵐ p ∂μ.restrict (mid e), ‖u n p‖ = ‖v (d n) (f n p)‖) ∧
              (∀ n, ∀ Q ⊆ mid e, (∫ q in Q, ‖u n q‖ ^ 2 / 2 ∂μ) ≤
                (∫ q in W e (t n) 1, ‖v (d n) q‖ ^ 2 / 2 ∂μ))) →
    ∀ (J₀ : E4 ≃L[ℝ] (ℝ × Model 3)) (R : ℕ)
      (b err : ℕ × ℕ → ℝ) (vrow : ℕ × ℕ → ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)),
      (∀ u n : ℕ, R ≤ u → u ≤ n →
        (N n : ℝ) - 1 < b (u, n) ∧ Good (A₁ n) (u : ℝ) (b (u, n)) (err (u, n)) (vrow (u, n))) →
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let P₀ := ℝ × Y
    let enc := fun p : P₀ => J₀.symm (p.1, σ p.2)
    ∀ raw : (ℕ × ℕ) → E4 → Quat,
      (∀ i p, raw i (enc p) = (vrow i p).1) →
      ∀ Emax : ℝ, 0 ≤ Emax → (∀ u n : ℕ, R ≤ u → u ≤ n → err (u,n) ≤ Emax) →
      ∀ u : ℕ, R ≤ u → 3 ≤ u →
      let k := fun n : ℕ => n + u
      let L := fun n => k n + 1
      let idx := fun n => (u, k n)
      ∀ d : ℕ → ℕ, (∀ n, d n < L n) →
      let t₀ := fun n => N (k n) - L n - 3 + d n
      let X₀ := ↥(Set.Icc (3 : ℝ) 4) × Y
      let Y₀ := ↥(Set.Icc (3 : ℝ) 4) × UnitS3
      let ι := fun x : X₀ => ((x.1, x.2.val) : Y₀)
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
          (∀ i, StrongReadAt 3 x₀ (fun n z => (((k (s' n) + 1 : ℕ) : ℝ) ^ 2) • D₁ i n z)) ∧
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
          Tendsto (fun n => |(((k (s' n) + 1 : ℕ) : ℝ) ^ 2)| * E₀ U n) atTop (𝓝 0) ∧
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
            (∀ n, ∀ᵐ z ∂volume.restrict W, w₀ n z = frame z (raw (idx (s' n)) (χ n z))) := by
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
    c hc a A₁ hA len mass N hN hTail E μ order₀ h Emap W U mid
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
  intro TF Tan plus Rfull v D Xsub encode hmove
    J₀ R b err vrow hgood σ P₀ enc raw hraw Emax hmax herr u hu _hu₃ k L idx d hd
    t₀ X₀ Y₀ ι p hp s hs
  have hk : ∀ n, n ≤ k n := fun n => Nat.le_add_right n u
  have huk : ∀ n, u ≤ k n := fun n => Nat.le_add_left u n
  have ht : ∀ n, N (k n) - len (k n) - 3 ≤ t₀ n ∧ t₀ n < N (k n) - 3 :=
    fun n => last_slot_range (k n) (N (k n)) (d n) (hN (k n)) (hd n)
  obtain ⟨f, y, B, hdata, hlim, _, hscale, _, hopen, hmid, _, hE, hsmall,
      F, f₀, hy, hf, hmass, hself, hweighted, _⟩ := hmove k hk t₀ ht
  let Ω := {q : Completion.Ambient disk | q ∈ Set.range (Emap e) ∧
    5 / 2 < actualCompletedHeight disk q ∧ actualCompletedHeight disk q < 129 / 32}
  have hΩ : (Set.range (Emap e) ∩ (actualCompletedHeight disk) ⁻¹' Set.Ioi 1) ∩
      (actualCompletedHeight disk) ⁻¹' Set.Ioo (5/2) (129/32) = Ω := by
    apply Set.ext
    intro q
    constructor
    · exact fun hq => ⟨hq.1.1, hq.2⟩
    · exact fun hq => ⟨⟨hq.1, lt_trans (by norm_num : (1 : ℝ) < 5/2) hq.2.1⟩, hq.2⟩
  rw [hΩ] at hopen hmid
  have hsub : {q : P | q.val ∈ Ω} ⊆ mid e := hmid.ge
  have hy0 : Tendsto (fun n => (y n).val) atTop (𝓝 0) :=
    (continuous_subtype_val.tendsto (0 : Xsub)).comp hlim
  have hy₂ : Tendsto (fun n => ((k n + 1 : ℕ) : ℝ)^2 • (y n).val) atTop (𝓝 0) :=
    (continuous_subtype_val.tendsto (0 : Xsub)).comp hscale
  have hregion : nativeEndRegion S.completion e ⊆ U e := by
    rintro q ⟨z, hz, hq⟩
    refine ⟨⟨z, hq⟩, ?_⟩
    change (1 : ℝ) < actualCompletedHeight disk q.val
    rw [← hq, actualCompletedHeight_openEnd disk e z]
    exact hz
  have hrows := fun n => hgood u (k n) hu (huk n)
  refine the_same_physical_center_supplies_every_last_signed_chart
    S hG hflat hν e ψ hψ Good hchoose c hc a A₁ hA N hN hTail k t₀ hk ht
    hopen y F f₀ ((15/16) * (4 * Real.pi^2)) hE hsmall hy hf
    (fun n Q hQ => hmass n Q (hQ.trans hsub)) ?_
    (fun n Q hQ => hweighted n Q (hQ.trans hsub))
    (fun n => (hdata n).2.1) (fun n => ⇑(f n)) ?_ ?_ B ?_ ?_ hy0 hy₂
    (fun _ => (u : ℝ)) (b ∘ idx) (err ∘ idx) (vrow ∘ idx) Emax
    (fun n => (hrows n).2) (fun n => ⟨Nat.cast_le.mpr (huk n), (hrows n).1⟩)
    hmax (fun n => herr u (k n) hu (huk n)) J₀ (raw ∘ idx) (fun n => hraw (idx n))
    p hp s hs
  · intro n
    filter_upwards [hself n] with q hq
    exact fun hqΩ => hq (hsub hqΩ)
  · intro n
    obtain ⟨_, _, _, hsource, _, hsmooth, _⟩ := hdata n
    rw [hsource] at hsmooth
    exact hsmooth.mono hregion
  · intro n
    obtain ⟨_, _, _, _, _, _, _, _, hshift, _⟩ := hdata n
    exact hshift
  · intro n
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hB, _⟩ := hdata n
    exact hB
  · intro n
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hpull, _⟩ := hdata n
    exact fun q hq => hpull q ⟨hregion hq.1, hq.2⟩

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
    let E := Bundle₀
    let μ := S.measure
    let order₀ := S.order - 1
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let W := fun (e : Bool) (t l : ℕ) =>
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
    let Tan := TangentSpace (𝓡 4) (M := P)
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    ∀ (Rfull : ℕ → TF) (v : ℕ → Lp ActualReadVector 2 μ) (D : ℝ),
      let Xsub := originalNativeSobolevSubmodule S 1 order₀
      let encode := fun a : S.Configuration => (⟨a.val, by
        change a.val ∈ (Xsub : Set (ASDDomains.JetSpace μ 1 order₀))
        rw [show (Xsub : Set (ASDDomains.JetSpace μ 1 order₀)) = _ from
          originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 order₀]
        exact a.property⟩ : Xsub)
      (∀ (d : ℕ → ℕ), (∀ n, n ≤ d n) → ∀ (t : ℕ → ℕ),
          (∀ n, N (d n) - len (d n) - 3 ≤ t n ∧ t n < N (d n) - 3) →
          ∃ (f : ℕ → OpenPartialHomeomorph P P) (y : ℕ → S.Configuration) (B : ℕ → H),
            (∀ n, 2*n+5 ≤ t n ∧
              3 ≤ t n ∧ W e (t n) 1 ⊆ {p : P | ((N (d n) - len (d n) - 4 : ℕ) : ℝ) ≤ h p} ∧
              let τ := (((t n) - 3 : ℕ) : ℝ)
              let ha : 0 ≤ τ := Nat.cast_nonneg _
              (f n).source = U e ∧ (f n).target = {q | q ∈ U e ∧ 1 + τ < h q} ∧
              ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (f n).source ∧
              ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n).symm (f n).target ∧
              (∀ q ∈ U e, ∀ (u v : TangentSpace (𝓡 4) q),
                S.metricData.metric.tensor q u v =
                  S.metricData.metric.tensor ((f n) q)
                    (mfderiv (𝓡 4) (𝓡 4) ((f n) : P → P) q u)
                    (mfderiv (𝓡 4) (𝓡 4) ((f n) : P → P) q v)) ∧
              (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
                ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
                  ((f n) (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift τ ha z)) ∧
              (∀ q ∈ U e, h ((f n) q) = h q + τ) ∧
              (let push : P → P := by classical exact (U e).piecewise (f n) id
               MeasurePreserving push (μ.restrict (U e)) (μ.restrict (f n).target) ∧
               ∀ l : ℕ, l ≤ 1 →
                 MeasurePreserving push (μ.restrict (W e 3 l)) (μ.restrict (W e (t n) l))) ∧
              Phys (y n) (B n) ∧
              (∀ p ∈ mid e, (B n) p = originalActualAdjointTensorPullback E J e (f n) (A₁ (d n)) p) ∧
              (∀ j : Fin (order₀+1),
                (∀ᵐ q ∂μ.restrict (mid e), ‖(y n).val j q‖ = ‖(a (d n)).val j ((f n) q)‖) ∧
                (∀ᵐ q ∂μ, q ∉ W e 3 1 → (y n).val j q = 0)) ∧
              (∫ p in W e 3 0, mass (y n) p ∂μ) = (∫ p in W e (t n) 0, mass (a (d n)) p ∂μ) ∧
              ‖(y n).val‖ ^ 2 ≤ D * (∫ p in W e (t n) 1, mass (a (d n)) p ∂μ) ∧
              ‖(y n).val‖ ^ 2 ≤ D * (1/4 : ℝ)^(d n)) ∧
            Tendsto (fun n => encode (y n)) atTop (𝓝 0) ∧
            Tendsto (fun n => (len (d n) : ℝ) • encode (y n)) atTop (𝓝 0) ∧
            Tendsto (fun n => (len (d n) : ℝ)^2 • encode (y n)) atTop (𝓝 0) ∧
            (∀ c : ℕ → ℝ, (∀ n, |c n| ≤ (len (d n) : ℝ)^2) →
              Tendsto (fun n => c n • encode (y n)) atTop (𝓝 0)) ∧
            let Ω := (Set.range (Emap e) ∩ (actualCompletedHeight disk) ⁻¹' Set.Ioi 1) ∩
              (actualCompletedHeight disk) ⁻¹' Set.Ioo (5/2) (129/32)
            let E₀ : ℝ := (15/16) * (4 * Real.pi^2)
            IsOpen Ω ∧ mid e = (fun q : P => q.val) ⁻¹' Ω ∧
            (∀ p ∈ Set.range (Emap e), actualCompletedHeight disk p ∈ Set.Icc 3 4 → p ∈ Ω) ∧
            0 ≤ E₀ ∧ E₀ < 4 * Real.pi^2 ∧
            ∃ (F' : ℕ → TF) (u : ℕ → Lp ActualReadVector 2 μ),
              (∀ n, sameNativeWeakCurvature S (y n) (F' n)) ∧
              (∀ n, (fun q => u n q) =ᵐ[μ] readOriginalFullCurvature S (F' n)) ∧
              (∀ n, ∀ Q ⊆ mid e, (∫ q in Q, ‖u n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
              (∀ n, ∀ᵐ q ∂μ, q ∈ mid e → readOriginalFullCurvature S (plus (F' n)) q = 0) ∧
              (∀ n, ∀ Q ⊆ mid e, (ν : ℝ) * (∫ q in Q, ‖u n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
              (∀ n, ∀ᵐ p ∂μ.restrict (mid e), ∀ w : Fin 2 → Tan p,
                F' n p w = originalActualAdjointTensorPullback E J e (f n)
                  (fun q => (Rfull (d n) q).toContinuousMultilinearMap) p w) ∧
              (∀ n, ∀ᵐ p ∂μ.restrict (mid e), ‖u n p‖ = ‖v (d n) (f n p)‖) ∧
              (∀ n, ∀ Q ⊆ mid e, (∫ q in Q, ‖u n q‖ ^ 2 / 2 ∂μ) ≤
                (∫ q in W e (t n) 1, ‖v (d n) q‖ ^ 2 / 2 ∂μ))) →
    ∀ (J₀ : E4 ≃L[ℝ] (ℝ × Model 3)) (R : ℕ)
      (b err : ℕ × ℕ → ℝ) (vrow : ℕ × ℕ → ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)),
      (∀ u n : ℕ, R ≤ u → u ≤ n →
        (N n : ℝ) - 1 < b (u, n) ∧ Good (A₁ n) (u : ℝ) (b (u, n)) (err (u, n)) (vrow (u, n))) →
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let P₀ := ℝ × Y
    let enc := fun p : P₀ => J₀.symm (p.1, σ p.2)
    ∀ raw : (ℕ × ℕ) → E4 → Quat,
      (∀ i p, raw i (enc p) = (vrow i p).1) →
      ∀ Emax : ℝ, 0 ≤ Emax → (∀ u n : ℕ, R ≤ u → u ≤ n → err (u,n) ≤ Emax) →
      ∀ u : ℕ, R ≤ u → 3 ≤ u →
      let k := fun n : ℕ => n + u
      let L := fun n => k n + 1
      let idx := fun n => (u, k n)
      ∀ d : ℕ → ℕ, (∀ n, d n < L n) →
      let t₀ := fun n => N (k n) - L n - 3 + d n
      let X₀ := ↥(Set.Icc (3 : ℝ) 4) × Y
      let Y₀ := ↥(Set.Icc (3 : ℝ) 4) × UnitS3
      let ι := fun x : X₀ => ((x.1, x.2.val) : Y₀)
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
          (∀ i, StrongReadAt 3 x₀ (fun n z => (((k (s' n) + 1 : ℕ) : ℝ) ^ 2) • D₁ i n z)) ∧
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
          Tendsto (fun n => |(((k (s' n) + 1 : ℕ) : ℝ) ^ 2)| * E₀ U n) atTop (𝓝 0) ∧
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
            (∀ n, ∀ᵐ z ∂volume.restrict W, w₀ n z = frame z (raw (idx (s' n)) (χ n z))) := the_last_signed_chart_is_available_for_every_slot_of_one_fixed_table.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheLastSignedChartIsAvailableForEverySlotOfOneFixedTable
