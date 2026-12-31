import KnotHolonomy.ProofExecution20261113.OriginalOneFailingDiagonalSuppliesTheSamePhysicalMiddleBandInputs
import KnotHolonomy.ProofExecution20261113.OriginalTheSameSignedCenterReadsEveryPairedRowAndItsEntireCost
import KnotHolonomy.ProofExecution20261113.OriginalOneActualStereographicReadingWorksOnEveryUnitBeyondOneFixedHeight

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
open OriginalOneFailingDiagonalSuppliesTheSamePhysicalMiddleBandInputs
open OriginalTheSameSignedCenterReadsEveryPairedRowAndItsEntireCost
open OriginalOneActualStereographicReadingWorksOnEveryUnitBeyondOneFixedHeight

namespace KnotHolonomy.ProofExecution20261113.OriginalOneBoundedRepresentativeRetainsEveryMovingTestForEachChosenTable

universe u

private theorem interiorInterval {a j N : ℕ} {b : ℝ}
    (ha : a + 1 ≤ j) (hj : j + 3 ≤ N) (hb : (N : ℝ) - 1 < b) :
    (a : ℝ) ≤ (j : ℝ) - 1 ∧ (j : ℝ) + 2 ≤ b := by
  have ha' : (a : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast ha
  have hj' : (j : ℝ) + 3 ≤ (N : ℝ) := by exact_mod_cast hj
  constructor
  · linarith only [ha']
  · linarith only [hj', hb]


private theorem boundsFromTests {P Q : Prop} (tests : Q) (bounds : Q → P) : P ∧ Q :=
  ⟨bounds tests, tests⟩

private theorem bounds_from_paired_windows :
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
    S.GeometryConditions → S.BoundaryIsFlat → 1 < ν →
    ∀ (e : Bool) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
      (∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    let Y := EndBase K e
    ∀ Good : H → ℝ → ℝ → ℝ → (ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) → Prop,
    (∀ (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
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
                ⟪R i x, D (Aq n) j φ x⟫_ℝ ∂μ) = 0) →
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
  intro H Phys G hG hflat hν e ψ _hψ Y Good hwindow c hc
  letI := G.ambientSecondCountable
  intro μ k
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
  intro TF plus hnormal hframes hmeasured hk
    a Rseq v Cbound hsrc hplus Z value further BN body htable
    P₁ V hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ path Zero hzero A hA
    J₀ N R b err vrow hrows herr st P₀ enc

  -- The reading and the representative are fixed for the whole table,
  -- independently of the sequence of bad units.
  obtain ⟨raw, g, hraw, hg, hdiagonal⟩ :=
    one_actual_stereographic_reading_works_on_every_unit_beyond_one_fixed_height
      G e J₀ (fun i p => (vrow i p).1)
  refine ⟨raw, g, hraw, hg, ?_⟩
  intro X read good
  refine boundsFromTests ?_ ?_
  · intro u n j hj hindex x idx₀ t a' b' s a₀' b₀' v₀
    obtain ⟨σ, hσ, hkeep, hthree, hopen, y, F, f, E₀, fshift, B, hE, hsmall,
        hy, hf, hmass, hself, hweighted, hsmooth, hpoint, hB, hpull⟩ :=
      one_failing_diagonal_supplies_the_same_physical_middle_band_inputs
        S (Nat.zero_lt_one.trans hν) hG hnormal hflat hframes hmeasured hk
        a Rseq v Cbound hsrc hplus Z value further BN body htable
        P₁ V hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ hzero e A hA n j hj
        (fun k => R ≤ u k ∧ u k ≤ n k ∧ u k + 1 ≤ j k ∧ j k + 3 ≤ N (n k)) hindex
    let idx := fun k => (u (σ k), n (σ k))
    let t₀ := j ∘ σ
    let A₁ := A ∘ n ∘ σ
    let a₀ := fun k => (u (σ k) : ℝ)
    have hrow (k : ℕ) :=
      hrows (u (σ k)) (n (σ k)) (hkeep k).1 (hkeep k).2.1
    have hgood (k : ℕ) :
        Good (A₁ k) (a₀ k) ((b ∘ idx) k) ((err ∘ idx) k) ((vrow ∘ idx) k) :=
      (hrow k).2
    have hinc (k : ℕ) :
        a₀ k ≤ (t₀ k : ℝ) - 1 ∧ (t₀ k : ℝ) + 2 ≤ (b ∘ idx) k :=
      interiorInterval (hkeep k).2.2.1 (hkeep k).2.2.2 (hrow k).1
    obtain ⟨τ, hτ, hcharts⟩ :=
      hwindow c hc hopen y F f E₀ hE hsmall hy hf hmass hself hweighted
        t₀ hthree fshift hsmooth hpoint B A₁ hB hpull
        a₀ (b ∘ idx) (err ∘ idx) (vrow ∘ idx) hgood hinc (x ∘ σ) J₀
    -- The chart, gauge and the two weak tests pass unchanged through
    -- composition of the index maps.
    exact ⟨σ ∘ τ, hσ.comp hτ, hcharts⟩
  · intro htests
    obtain ⟨a₀, ha₀, hbounds⟩ := hdiagonal (fun n => N n + 1) (by
      intro u n j hu hindex x _hbad
      have hun (k : ℕ) : u k ≤ n k := (hindex k).2.1
      have hj : Tendsto j atTop atTop :=
        tendsto_atTop_mono (f := u) (g := j) (fun k => Nat.le_of_succ_le (hindex k).2.2.1) hu
      have hkeep : ∀ᶠ k in atTop,
          R ≤ u k ∧ u k ≤ n k ∧ u k + 1 ≤ j k ∧ j k + 3 ≤ N (n k) := by
        filter_upwards [hu.eventually (eventually_ge_atTop R)] with k hk
        exact ⟨hk, hun k, (hindex k).2.2.1, Nat.le_of_succ_le_succ (hindex k).2.2.2⟩
      obtain ⟨τ, hτ, split, U, T, hU, hzeroU, hUT, hT, R₀, hR₀, hbox, ε, hε,
        H₀, ρ, B, hH, hpd, hρ, hpos, hB, him, hId, hone, hflatB, C, Aq, Yg,
        hstrong, hcont, hgauge, hasd, hμ, W, π₁, frame, hw, hvw, hwu, hπ, hframe,
        hsample, c₁, _, _, htest⟩ := htests u n j hj hkeep x
      refine ⟨τ, hτ, split, ?_⟩
      intro normal Z₀
      refine ⟨U, T, hU, hzeroU, hUT, hT, R₀, hR₀, hbox, ε, hε, H₀, ρ, B,
        hH, hpd, hρ, hpos, hB, him, hId, hone, ?_⟩
      intro d D
      refine ⟨hflatB, C, Aq, Yg, hstrong, hcont, hgauge, hasd, ?_⟩
      intro V₀ μ₀
      refine ⟨hμ, W, π₁, frame, hw, hvw, hwu, hπ, hframe, hsample, c₁,
        (fun k => err (u k, n k)) ∘ τ, (herr u n hu hun).comp hτ.tendsto_atTop, ?_⟩
      intro k
      obtain ⟨W₁, b', R', hW₁, hb', hdiff, hcostR, _, _, _, _, hweak⟩ := htest k
      refine ⟨W₁, b', R', hW₁, hb', hdiff, hcostR, ?_⟩
      intro φ hφ hcompact hsupport
      obtain ⟨_, hfirst, _, hsecond⟩ := hweak φ hφ hcompact hsupport
      exact ⟨hfirst, hsecond⟩)
    exact ⟨a₀, ha₀, fun a ha n hn j hj hj' =>
      hbounds a ha n hn j hj (Nat.succ_le_succ hj')⟩

theorem one_bounded_representative_retains_every_moving_test_for_each_chosen_table :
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
    S.GeometryConditions → S.BoundaryIsFlat → 1 < ν →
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
  intro H Phys G hG hflat hν e ψ hψ Y
  obtain ⟨Good, hsupply, hcost, hwindow⟩ :=
    the_same_signed_center_reads_every_paired_row_and_its_entire_cost S hG hflat hν e ψ hψ
  exact ⟨Good, hsupply, hcost,
    bounds_from_paired_windows S hG hflat hν e ψ hψ Good hwindow⟩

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
    S.GeometryConditions → S.BoundaryIsFlat → 1 < ν →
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
                ⟪R i x, D (Aq n) j φ x⟫_ℝ ∂μ) = 0 := one_bounded_representative_retains_every_moving_test_for_each_chosen_table.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneBoundedRepresentativeRetainsEveryMovingTestForEachChosenTable
