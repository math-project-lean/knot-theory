import KnotHolonomy.ProofExecution20261113.OriginalTheOneSignedPhysicalCenterCanBeConsumedOnTheFixedMiddleBand
import KnotHolonomy.ProofExecution20261113.OriginalTheSameMovingTestSeesBothThePaidRowAndItsTerminalScale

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
open OriginalTheOneSignedPhysicalCenterCanBeConsumedOnTheFixedMiddleBand
open OriginalTheSameMovingTestSeesBothThePaidRowAndItsTerminalScale
local notation "Quat" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameSignedCenterReadsEveryPairedRowAndItsEntireCost

universe u

theorem the_same_signed_center_reads_every_paired_row_and_its_entire_cost :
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
    ∀ (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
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
      ∀ t₀ : ℕ → ℕ, (∀ n, 3 ≤ t₀ n) →
      let a := fun n => (t₀ n : ℝ) - 1
      let b := fun n => (t₀ n : ℝ) + 2
      let s := fun n => ((t₀ n - 3 : ℕ) : ℝ)
      ∀ fshift : ℕ → P → P,
      (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (fshift n) Uend) →
      (∀ n (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
        ∀ hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk),
          (fshift n (ASDGeometry.endPoint S.completion e z hz)).val =
            ASDGeometry.openEndMap (d := disk) e
              (originalCylinderTimeShift (s n) (Nat.cast_nonneg _) z)) →
      let band := {p : P | p ∈ Uend ∧ 5 / 2 < actualCompletedHeight disk p.val ∧
        actualCompletedHeight disk p.val < 129 / 32}
      ∀ B A₁ : ℕ → H, (∀ n, Phys (y n) (B n)) →
        (∀ n, ∀ p ∈ band, B n p =
          originalActualAdjointTensorPullback S.bundle S.adjoint e (fshift n) (A₁ n) p) →
      ∀ (a₀ b₀ err : ℕ → ℝ) (v : ℕ → ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)),
        (∀ n, Good (A₁ n) (a₀ n) (b₀ n) (err n) (v n)) →
        (∀ n, a₀ n ≤ a n ∧ b n ≤ b₀ n) →
      let X₀ := ↥(Set.Icc (3 : ℝ) 4) × EndBase K e
      ∀ (x₀ : ℕ → X₀) (J₀ : E4 ≃L[ℝ] (ℝ × Model 3)),
      let st := fun y : Y =>
        stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
      let enc := fun w : ℝ × Y => J₀.symm (w.1, st w.2)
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
            (∀ n, MapsTo (π₁ n) V (Ioo (a (s' n)) (b (s' n)) ×ˢ univ)) ∧
            let E := err ∘ s'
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
  intro H Phys G hG hflat hν e ψ hψ Y
  obtain ⟨Good, hsupply, hcost, hchoose⟩ :=
    the_same_moving_test_sees_both_the_paid_row_and_its_terminal_scale
      S hG hflat hν e ψ hψ
  refine ⟨Good, hsupply, hcost, ?_⟩
  intro c hc Uend μ₀ plus m Ω hΩ Ω₀ y F f E₀ hE hsmall hy hf hmass hself hweighted
    t₀ ht₀ a b s fshift hsmooth hshift band B A₁ hB hpull a₀ b₀ err v hgood hle
    X₀ x₀ J₀ st enc
  obtain ⟨_θ, _, _, _, _, chooseSample⟩ := hchoose c hc
  obtain ⟨σ, hσ, p, _, hheight, hrange, windows⟩ := chooseSample x₀
  let Y₀ := ↥(Set.Icc (3 : ℝ) 4) × UnitS3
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
      hweighted (Fend p) hp σ hσ
  obtain ⟨density, hone, hdensity, hpositive, c₁, hc₁, split, _, _, ρ, hρ, hUT,
      _, hw, hvw, hwu, hμ, slabs⟩ :=
    windows i hi L t R α haxis hR hvalid ht hα hball hdeck hmid T hopen hzero hT ht₁
      y F sgn g A D₀ hraw hId hGlocal hpd hrows
  obtain ⟨Bc, frame, π₀, hBc, hflatB, hπ, hframe, hmap, hsample, htest⟩ :=
    slabs t₀ ht₀ fshift hsmooth hshift ρ₀ hρ₀ F₀ hF₀ B A₁ hB hpull hAq
  let s' := σ ∘ σ'
  have hs' : StrictMono s' := hσ.comp hσ'
  obtain ⟨z, hz, heval⟩ := hsample σ' hσ'
  let eᵢ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
  let P₀ := Matrix.of (fun i j : Fin 4 => (L (eᵢ j)) i)
  let Glocal := fun z => P₀ᵀ * (g (α z) * P₀)
  let Aq := fun (n : ℕ) j z => ψ (ASDAdjoint.modelMatrix (F₀ (s' n) j z))
  let U := Metric.ball (0 : E4) ρ
  let charts := fun s => S.atlas.charts s
  let Dsrc := Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
    (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) i
  let W := U ∩ α ⁻¹' Dsrc
  let π₁ := fun n => π₀ (s' n)
  refine ⟨s', hs', split, ?_⟩
  intro normal Z
  refine ⟨U, T, Metric.isOpen_ball, Metric.mem_ball_self hρ, hUT, hTB, R₀, hR₀,
    hbox, ε, hε, Glocal, density, Bc, hGlocal, hpd, hdensity, hpositive,
    fun j => (hBc j).1, fun j z _ => (hBc j).2 z, hId, hone, ?_⟩
  intro d D
  refine ⟨hflatB, C, Aq, Yg, hstrong, hcont, hgauge, hasd, ?_⟩
  intro V μ
  refine ⟨hμ, W, π₁, frame, hw, hvw, hwu, fun n z hz => hπ (s' n) z hz J₀, hframe,
    ⟨z, hz, heval.mono (fun _ h => ⟨h.1, h.2.symm⟩)⟩, c₁, hc₁, fun n => hmap (s' n), ?_⟩
  intro E n
  obtain ⟨W₁, b', R', _, _, hW₁, hb', hdiff, hbound, hlocal⟩ :=
    htest (s' n) (a₀ (s' n)) (b₀ (s' n)) (err (s' n)) (v (s' n))
      (hgood (s' n)) (hle (s' n)).1 (hle (s' n)).2
  exact ⟨W₁, b', R', hW₁, hb', hdiff, hbound, hlocal⟩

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
    ∀ (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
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
      ∀ t₀ : ℕ → ℕ, (∀ n, 3 ≤ t₀ n) →
      let a := fun n => (t₀ n : ℝ) - 1
      let b := fun n => (t₀ n : ℝ) + 2
      let s := fun n => ((t₀ n - 3 : ℕ) : ℝ)
      ∀ fshift : ℕ → P → P,
      (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (fshift n) Uend) →
      (∀ n (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
        ∀ hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk),
          (fshift n (ASDGeometry.endPoint S.completion e z hz)).val =
            ASDGeometry.openEndMap (d := disk) e
              (originalCylinderTimeShift (s n) (Nat.cast_nonneg _) z)) →
      let band := {p : P | p ∈ Uend ∧ 5 / 2 < actualCompletedHeight disk p.val ∧
        actualCompletedHeight disk p.val < 129 / 32}
      ∀ B A₁ : ℕ → H, (∀ n, Phys (y n) (B n)) →
        (∀ n, ∀ p ∈ band, B n p =
          originalActualAdjointTensorPullback S.bundle S.adjoint e (fshift n) (A₁ n) p) →
      ∀ (a₀ b₀ err : ℕ → ℝ) (v : ℕ → ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)),
        (∀ n, Good (A₁ n) (a₀ n) (b₀ n) (err n) (v n)) →
        (∀ n, a₀ n ≤ a n ∧ b n ≤ b₀ n) →
      let X₀ := ↥(Set.Icc (3 : ℝ) 4) × EndBase K e
      ∀ (x₀ : ℕ → X₀) (J₀ : E4 ≃L[ℝ] (ℝ × Model 3)),
      let st := fun y : Y =>
        stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
      let enc := fun w : ℝ × Y => J₀.symm (w.1, st w.2)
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
            (∀ n, MapsTo (π₁ n) V (Ioo (a (s' n)) (b (s' n)) ×ˢ univ)) ∧
            let E := err ∘ s'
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
                ⟪R i x, D (Aq n) j φ x⟫_ℝ ∂μ) = 0 := the_same_signed_center_reads_every_paired_row_and_its_entire_cost.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameSignedCenterReadsEveryPairedRowAndItsEntireCost
