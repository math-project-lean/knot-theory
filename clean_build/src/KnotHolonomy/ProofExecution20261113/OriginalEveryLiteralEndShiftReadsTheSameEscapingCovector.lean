import KnotHolonomy.ProofExecution20261113.OriginalOneNormalizedReadingPerHighPointFixesTheWholeEscapingTable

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

set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)

open OriginalEveryPhysicalNullExceptionPullsBackToTheTrueAffineLiftInBothCharts
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open scoped Matrix Matrix.Norms.Elementwise
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalASDMeasuredRawHasItsActualDomainGaugeAdmission
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured weakArrow)
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization (StrongWithRowsAt)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts OriginalEveryAdmittedWeakGaugeActsOnTheTrueZeroTraceAndLeavesOnlyLocalOrTailJetLoss OriginalTheChosenPositiveWeakGaugeJetControlsItsActualActedMatrixInEveryTrueFrame OriginalTheTrueAffineConnectionKeepsItsReferenceLawAndAllActualDirectionalReadings OriginalTheActualEscapingSamplesAndTheirTrueFirstDerivativesReturnThePhysicalCauchySlots OriginalTheEntireGlobalContinuousGaugeHasAllActualLocalJetsAndNeedsOnlyItsTwoExteriorBounds OriginalEveryOpenAgreementWithAnActualGaugeDeterminesAllItsNativeWeakJetsOnThatSameOpenSet
set_option maxHeartbeats 1950000000
set_option maxRecDepth 195000

open KnotHolonomy.Family.KnotComplement
open OriginalASDActualEndPlateausLocalizeTheNativeConnection
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalASDWeakCurvatureTransformsUnderItsActualGauge
open KnotHolonomy.Dots.Development.GaugeGeometry
open CovariantSobolev
open OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness

open OriginalASDEndHigherGraphAndPhysicalDecay

open KnotHolonomy.Dots.Development
open SphereIntegration ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalASDRegularSourcePRO002NativeEndJointNorm
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndJointRankOneCoefficients
open OriginalTheActualPhysicalReadingsSupplyOneGlobalGaugeAndItsEscapingSlot
open OriginalTheVerySameEscapingIndicesSelectAllPhysicalResidualsAfterTheThreshold
local notation "F₄" => PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryLiteralEndShiftReadsTheSameEscapingCovector

universe u

private theorem commonEndValues {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (side : Bool) (a : ℝ) (ha : 0 ≤ a)
    (f F : ASDGeometry.Complement G → ASDGeometry.Complement G) :
    let m := ASDGeometry.openEndMap (d := disk) side
    let reads := fun g : ASDGeometry.Complement G → ASDGeometry.Complement G =>
      ∀ z : UnitS3 × Completion.PositiveTime, 1 < z.2.val →
        ∀ hz : m z ∉ Set.range (Completion.surfaceMap disk),
          (g (ASDGeometry.endPoint G side z hz)).val = m (originalCylinderTimeShift a ha z)
    reads f → reads F →
      Set.EqOn f F {p : ASDGeometry.Complement G | p.val ∈ Set.range m ∧ 1 < actualCompletedHeight disk p.val} := by
  intro m reads hf hF p hp
  obtain ⟨⟨z, hz⟩, hheight⟩ := hp
  have hoff : m z ∉ Set.range (Completion.surfaceMap disk) := by
    rw [hz]
    exact p.property
  have hpoint : ASDGeometry.endPoint G side z hoff = p := Subtype.ext hz
  have ht : actualCompletedHeight disk p.val = z.2.val :=
    (congrArg (actualCompletedHeight disk) hz).symm.trans
      (actualCompletedHeight_openEnd disk side z)
  have htime : 1 < z.2.val := ht ▸ hheight
  rw [← hpoint]
  exact Subtype.ext ((hf z htime hoff).trans (hF z htime hoff).symm)

private theorem commonEndGerm {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (f : OpenPartialHomeomorph
      (ASDGeometry.Complement G) (ASDGeometry.Complement G))
    (F : ASDGeometry.Complement G → ASDGeometry.Complement G)
    (U : Set (ASDGeometry.Complement G)) (hs : f.source = U)
    (he : Set.EqOn f F U) (p : ASDGeometry.Complement G) (hp : p ∈ U) :
    (⇑f) =ᶠ[𝓝 p] F := by
  have ho : IsOpen U := hs ▸ f.open_source
  filter_upwards [ho.mem_nhds hp] with q hq
  exact he hq

private theorem commonPullback {K : Representative} {disk : ImmersedDisk K}
    {G : Completion.Geometry disk} (E : ASDSectors.FramedSU2Bundle.{u} disk G)
    (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (side : Bool) (f F : ASDGeometry.Complement G → ASDGeometry.Complement G)
      (T : ASDAdjoint.CovariantTensor E 1) (p : ASDGeometry.Complement G),
      f =ᶠ[𝓝 p] F →
      originalActualAdjointTensorPullback E J side f T p =
        originalActualAdjointTensorPullback E J side F T p := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro side f F T p he
  apply ContinuousMultilinearMap.ext
  intro v
  have hd := he.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
  rewrite [original_actual_adjoint_tensor_pullback_full_value,
    original_actual_adjoint_tensor_pullback_full_value, hd, he.eq_of_nhds]
  rfl

theorem every_literal_end_shift_reads_the_same_escaping_covector :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let V := ASDAdjoint.AdjointModel
    let X := Model 4
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let H := ASDAdjoint.CovariantTensor E 1
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Tr := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let proj := fun i : I => Sum.elim (fun (a : P) (z : X) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : X) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : X) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let Frame := fun (i : I) (y : X) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let M := Completion.Ambient disk
    let k := S.order - 1
    let e := S4StereographicMetric.basis
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let Phys := fun (x : S.Configuration) (h : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric μ S.reference.val.val
        S.nativeAdjoint 1 k (fun _ => 1) x h
    let End := S.endGeometry
    letI := End.fiberBundle
    letI := End.vectorBundle
    letI := End.smoothBundle
    S.GeometryConditions → Measured S → 0 < ν → S.order = 4 →
    ∀ (x : ℕ → S.Configuration) (ψ : ℕ → ℕ) (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
      ∀ N : ℕ → ℕ,
      let L := fun n : ℕ => n+1
      (∀ n, n + L n + 12 + L n ^ 6 ≤ N n) →
      (∀ i : ℕ,
        let j₀ := N (ψ i) - L (ψ i) - 3
        let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
        let q := fun s : ℝ =>
          (∑ l ∈ Finset.range (L (ψ i)), θ (s - ((j₀ : ℝ) + (l : ℝ)) + 3)) / (L (ψ i) : ℝ)
        let h := fun p : P => actualCompletedHeight disk p.val
        let c := (N (ψ i) : ℝ) - 29 / 8
        ∀ p : P, c < h p →
          ∃ (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) (w : Quaternion ℝ) (Y : Matrix2),
            let v := (1 - q (h p)) • w + q (h p) • (1 : Quaternion ℝ)
            let y := ‖v‖⁻¹ • v
            (∀ s, F (g i p s) = op Y (F s)) ∧
            Y 0 0 = ⟨y.re, y.imI⟩ ∧ Y 0 1 = ⟨y.imJ, y.imK⟩ ∧
            Y 1 0 = -star (Y 0 1) ∧ Y 1 1 = star (Y 0 0)) →
      (∀ n, ∀ p₀ : M, ∃ (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V)
          (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X) (Z : Set M) (O : Set X) (Y : X → Matrix2),
        let b₀ := ctr i
        let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
        p₀ ∈ interior Z ∧ IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O ∧
        SameOriginalChartRows S x i R A ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball b₀ R ∧
        (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y)) ∧
        (∀ z ∈ O, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
          ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
            ∀ s, op (Y z) (F s) = F (g n p s)) →
      (∀ p₀ : M, ∃ (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X)
          (U : Set M) (O : Set X) (N : ℕ),
          let b₀ := ctr i
          let W := Metric.ball b₀ R
          let seq := fun n : ℕ => N + n
          p₀ ∈ U ∧ IsOpen U ∧ IsCompact (closure U) ∧ SameOriginalChartRows S x i R A ∧
          (∀ Z : Set M, IsCompact Z → Z ⊆ U →
            let Y₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
            IsCompact Y₀ ∧ (proj i ∘ α) '' Y₀ = Z ∧ Y₀ ⊆ O) ∧
          IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
          0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
          α '' Metric.closedBall (0 : X) 1 ⊆ W ∧
          ∃ (Y : ℕ → X → Matrix2) (c : Fin 4 → ℕ → X → Matrix2) (f : ℕ → Fin 4 → X → V),
            (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (1/4)), ∀ j,
              f n j z = t • ∑ l : Fin 4, (L₀ (e j)).ofLp l • A (ψ (seq n)) l (α z)) ∧
            (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y n)) ∧
            (∀ z ∈ O, ∀ j, StrongReadAt 3 z (c j)) ∧
            (∀ n, ∀ z ∈ O, ∀ j, fderiv ℝ (Y n) z (e j) + c j n z * Y n z =
              Y n z * matrixRead (f n j z)) ∧
            (∀ᵐ z ∂(volume : Measure X).restrict O,
              ∃ p : P, proj i (α z) = p.val ∧ ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F) ∧
            (∀ n, ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
              ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
                ∀ s, op (Y n z) (F s) = F (g (seq n) p s))) →
      StrictMono ψ →
      (∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : ℕ → S.Configuration,
        (∀ n, S.Equivalent (x (φ n)) (z n)) → ¬ CauchySeq z) →
      let h := fun p : P => actualCompletedHeight disk p.val
      ∀ d : ℕ → P → ℝ,
        (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t →
          (∫ p in {p : P | t ≤ h p}, d j p ∂μ) < η) →
        ∃ γ : ℕ → ASDWeightedGauge.ContinuousGauge E, (∀ n p, (γ n).map p = g n p) ∧
        ∃ (u : ℕ → S.Configuration) (B : ℕ → H) (w : ℕ → S.Gauge)
          (T : ℕ → ASDWeightedGauge.WeakJets E S.order),
          (∀ n, (w n).val.1 = γ n ∧
            ASDWeightedGauge.WeakJetRealization E End S.metricData.metric μ S.reference.val.val
              S.nativeEnd S.order (γ n) (w n).val.2 (T n) ∧
            weakArrow S (w n) (x (ψ n)) (u n) ∧ S.Equivalent (x (ψ n)) (u n) ∧ Phys (u n) (B n)) ∧
          (∀ (j : Fin (k+1)) (p₀ : M), ∃ U : Set M, IsOpen U ∧ p₀ ∈ U ∧
            ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
              eLpNorm (fun p => (u m).val j p - (u n).val j p) 2
                (μ.restrict ((Subtype.val : P → M) ⁻¹' U)) < ENNReal.ofReal ε) ∧
          ∃ (j : Fin (k+1)) (δ : ℝ), 0 < δ ∧
            ∃ (φ : ℕ → ℕ) (R : ℕ → ℝ), StrictMono φ ∧ StrictMono (ψ ∘ φ) ∧
              Tendsto R atTop atTop ∧
              (∀ n, ENNReal.ofReal δ ≤
                eLpNorm ((u (φ n)).val j) 2 (μ.restrict {p : P | R n ≤ h p}) ∧
                (∫ p in {p : P | R n ≤ h p}, d (ψ (φ n)) p ∂μ) < 1 / ((n : ℝ) + 1)) ∧
              ∀ (X₁ : ℕ → H)
                (ψ₁ : Matrix2 →L[ℝ] Quaternion ℝ)
                (_hψ₁ : ∀ A : Matrix2, ψ₁ A =
                  (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)),
                (∀ n, Phys (x n) (X₁ n)) →
              letI := G.ambientSecondCountable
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
              let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
              let F := fun (z : S.Configuration) (p : P) => ∑ j, ‖z.val j p‖ ^ 2
              let U := fun (t : ℕ) => {p : P | (t : ℝ) ≤ h p}
              let Uend := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
              let mid := fun e => {p : P | p ∈ Uend e ∧ 5/2 < h p ∧ h p < 129/32}
              ∀ (a₀ : ℕ) (b : ℕ → ℝ) (E₀ : ℝ), 0 ≤ E₀ →
              ∀ (v : ∀ e : Bool, ℕ → ℝ × EndBase Knot e → Quaternion ℝ × F₄),
              let m := fun (a n : ℕ) (e : Bool) =>
                ((volume : Measure ℝ).restrict (Icc (a : ℝ) (b n))).prod (endBaseVolume Knot ν e)
              (∀ (e : Bool) (n : ℕ), a₀ ≤ n →
                MemLp (fun p => (v e n p).2) 2 (m a₀ n e) ∧
                (∫ p, (1 + p.1 - (a₀ : ℝ)) * ‖(v e n p).2‖ ^ 2 ∂m a₀ n e) ≤ 25 * E₀) →
              (∀ n, (∫ p in U (N n - L n - 4), F (x n) p ∂μ) ≤ (1/4 : ℝ)^n) →
              ∃ (e : Bool) (x₀ : Completion.Ambient disk),
                x₀ ∈ Set.range (Emap e) ∧ actualCompletedHeight disk x₀ ∈ Set.Icc 3 4 ∧
                ∀ bLate : ℕ, ∃ (ι d I : ℕ → ℕ) (c' : ℕ → ℝ),
                let len := fun n => d n + 1
                let j₀ := fun n => N (d n) - len n - 3
                let Dend := fun n =>
                  ∫ p in {p : ℝ × EndBase Knot e | |p.1 - (I n : ℝ)| ≤ 2},
                    ‖(v e (d n) p).2‖ ^ 2 ∂m a₀ (d n) e
                d = ψ ∘ ι ∧ StrictMono ι ∧ StrictMono d ∧ (∀ n, 0 < c' n) ∧
                (∀ n, a₀ ≤ d n ∧ a₀ + 2 ≤ I n ∧ bLate ≤ I n ∧
                  I n + 4 ≤ N (d n) ∧ len n + 3 ≤ N (d n)) ∧
                Tendsto len atTop atTop ∧
                Tendsto Dend atTop (𝓝 0) ∧
                Tendsto (fun n => (c' n)^2 * Dend n) atTop (𝓝 0) ∧
                ∃ (f : ℕ → OpenPartialHomeomorph P P) (y' : ℕ → S.Configuration)
                  (B' : ℕ → H) (yShift : ℕ → S.Configuration) (Bshift : ℕ → H),
                (∀ n : ℕ,
                let a := ((I n - 3 : ℕ) : ℝ)
                let ha : 0 ≤ a := Nat.cast_nonneg _
                (f n).source = Uend e ∧
                ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (f n).source ∧
                (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
                  ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
                    (f n (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift a ha z)) ∧
                Phys (y' n) (B' n) ∧
                (∀ p ∈ mid e, B' n p =
                  c' n • originalActualAdjointTensorPullback E J e (f n) (B (ι n)) p) ∧
                (∀ F : P → P,
                  (∀ z : UnitS3 × Completion.PositiveTime, 1 < z.2.val →
                    ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
                      (F (ASDGeometry.endPoint G e z hz)).val =
                        Emap e (originalCylinderTimeShift a ha z)) →
                  ∀ p ∈ mid e, B' n p =
                    c' n • originalActualAdjointTensorPullback E J e F (B (ι n)) p)) ∧
                (∀ ρ : ℕ → ℕ, StrictMono ρ →
                  ∀ Z : Set (Completion.Ambient disk), x₀ ∈ interior Z →
                    ¬ (∀ j : Fin (k+1), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
                      N ≤ m → N ≤ n →
                      eLpNorm (fun p => (y' (ρ m)).val j p - (y' (ρ n)).val j p)
                        2 (μ.restrict ((fun p : P => p.val) ⁻¹' Z)) < ENNReal.ofReal ε)) ∧
                (∀ n, Phys (yShift n) (Bshift n) ∧ ∀ p ∈ mid e,
                  Bshift n p = originalActualAdjointTensorPullback E J e (f n) (X₁ (d n)) p) ∧
                ((∀ n, I n < j₀ n) ∨
                  ((∀ n, j₀ n ≤ I n ∧ I n < j₀ n + len n ∧ c' n = (len n : ℝ)) ∧
                    Tendsto (fun n => c' n • (yShift n).val) atTop (𝓝 0))) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ : MeasurableSpace P := borel P
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ V X I C χ ctr H op Tr proj obs Frame M k e valid₀ Phys End
  let _ := End.fiberBundle
  let _ := End.vectorBundle
  let _ := End.smoothBundle
  intro hg hmeas hν horder x ψ g N L hlarge hread hwindows hlifts hψ hbad h d hd
  obtain ⟨γ, hγ, u₀, B, w, T, hw, hlocal, i, δ₀, hδ₀, φ, R₀, hφ, hcomp, hR₀, hmass, hnext⟩ :=
    OriginalOneNormalizedReadingPerHighPointFixesTheWholeEscapingTable.one_normalized_reading_per_high_point_fixes_the_whole_escaping_table
      S hg hmeas hν horder x ψ g N hlarge hread hwindows hlifts hψ hbad d hd
  refine ⟨γ, hγ, u₀, B, w, T, hw, hlocal, i, δ₀, hδ₀, φ, R₀, hφ, hcomp, hR₀, hmass, ?_⟩
  intro X₁ ψ₁ hψ₁ hx Emap _F _U Uend mid a₀ b E₀ hE₀ v _m hv hsmall
  obtain ⟨side, x₀, hside, hheight, htable⟩ :=
    hnext X₁ ψ₁ hψ₁ hx a₀ b E₀ hE₀ v hv hsmall
  refine ⟨side, x₀, hside, hheight, ?_⟩
  intro bLate
  obtain ⟨ι, seq, center, c', hrow⟩ := htable bLate
  refine ⟨ι, seq, center, c', ?_⟩
  intro len j₀ Dend
  obtain ⟨hseq, hι, hmono, hpos, hbounds, hlen, hcost, hscaled,
    f, y', B', yShift, Bshift, hf, hfail, hshift, hsplit⟩ := hrow
  refine ⟨hseq, hι, hmono, hpos, hbounds, hlen, hcost, hscaled,
    f, y', B', yShift, Bshift, ?_, hfail, hshift, hsplit⟩
  intro n a ha
  obtain ⟨hsource, hsmooth, hliteral, hphys, hreadback⟩ := hf n
  refine ⟨hsource, hsmooth, hliteral, hphys, hreadback, ?_⟩
  intro F hF p hp
  have he : Set.EqOn (⇑(f n)) F (Uend side) :=
    commonEndValues G side a ha (f n) F hliteral hF
  have hgerm := commonEndGerm G (f n) F (Uend side) hsource he p hp.1
  rw [hreadback p hp, commonPullback E J side (f n) F (B (ι n)) p hgerm]

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let V := ASDAdjoint.AdjointModel
    let X := Model 4
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let H := ASDAdjoint.CovariantTensor E 1
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Tr := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let proj := fun i : I => Sum.elim (fun (a : P) (z : X) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : X) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : X) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let Frame := fun (i : I) (y : X) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let M := Completion.Ambient disk
    let k := S.order - 1
    let e := S4StereographicMetric.basis
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let Phys := fun (x : S.Configuration) (h : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric μ S.reference.val.val
        S.nativeAdjoint 1 k (fun _ => 1) x h
    let End := S.endGeometry
    letI := End.fiberBundle
    letI := End.vectorBundle
    letI := End.smoothBundle
    S.GeometryConditions → Measured S → 0 < ν → S.order = 4 →
    ∀ (x : ℕ → S.Configuration) (ψ : ℕ → ℕ) (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
      ∀ N : ℕ → ℕ,
      let L := fun n : ℕ => n+1
      (∀ n, n + L n + 12 + L n ^ 6 ≤ N n) →
      (∀ i : ℕ,
        let j₀ := N (ψ i) - L (ψ i) - 3
        let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
        let q := fun s : ℝ =>
          (∑ l ∈ Finset.range (L (ψ i)), θ (s - ((j₀ : ℝ) + (l : ℝ)) + 3)) / (L (ψ i) : ℝ)
        let h := fun p : P => actualCompletedHeight disk p.val
        let c := (N (ψ i) : ℝ) - 29 / 8
        ∀ p : P, c < h p →
          ∃ (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) (w : Quaternion ℝ) (Y : Matrix2),
            let v := (1 - q (h p)) • w + q (h p) • (1 : Quaternion ℝ)
            let y := ‖v‖⁻¹ • v
            (∀ s, F (g i p s) = op Y (F s)) ∧
            Y 0 0 = ⟨y.re, y.imI⟩ ∧ Y 0 1 = ⟨y.imJ, y.imK⟩ ∧
            Y 1 0 = -star (Y 0 1) ∧ Y 1 1 = star (Y 0 0)) →
      (∀ n, ∀ p₀ : M, ∃ (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V)
          (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X) (Z : Set M) (O : Set X) (Y : X → Matrix2),
        let b₀ := ctr i
        let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
        p₀ ∈ interior Z ∧ IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O ∧
        SameOriginalChartRows S x i R A ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball b₀ R ∧
        (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y)) ∧
        (∀ z ∈ O, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
          ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
            ∀ s, op (Y z) (F s) = F (g n p s)) →
      (∀ p₀ : M, ∃ (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X)
          (U : Set M) (O : Set X) (N : ℕ),
          let b₀ := ctr i
          let W := Metric.ball b₀ R
          let seq := fun n : ℕ => N + n
          p₀ ∈ U ∧ IsOpen U ∧ IsCompact (closure U) ∧ SameOriginalChartRows S x i R A ∧
          (∀ Z : Set M, IsCompact Z → Z ⊆ U →
            let Y₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
            IsCompact Y₀ ∧ (proj i ∘ α) '' Y₀ = Z ∧ Y₀ ⊆ O) ∧
          IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
          0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
          α '' Metric.closedBall (0 : X) 1 ⊆ W ∧
          ∃ (Y : ℕ → X → Matrix2) (c : Fin 4 → ℕ → X → Matrix2) (f : ℕ → Fin 4 → X → V),
            (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (1/4)), ∀ j,
              f n j z = t • ∑ l : Fin 4, (L₀ (e j)).ofLp l • A (ψ (seq n)) l (α z)) ∧
            (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y n)) ∧
            (∀ z ∈ O, ∀ j, StrongReadAt 3 z (c j)) ∧
            (∀ n, ∀ z ∈ O, ∀ j, fderiv ℝ (Y n) z (e j) + c j n z * Y n z =
              Y n z * matrixRead (f n j z)) ∧
            (∀ᵐ z ∂(volume : Measure X).restrict O,
              ∃ p : P, proj i (α z) = p.val ∧ ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F) ∧
            (∀ n, ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
              ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
                ∀ s, op (Y n z) (F s) = F (g (seq n) p s))) →
      StrictMono ψ →
      (∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : ℕ → S.Configuration,
        (∀ n, S.Equivalent (x (φ n)) (z n)) → ¬ CauchySeq z) →
      let h := fun p : P => actualCompletedHeight disk p.val
      ∀ d : ℕ → P → ℝ,
        (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t →
          (∫ p in {p : P | t ≤ h p}, d j p ∂μ) < η) →
        ∃ γ : ℕ → ASDWeightedGauge.ContinuousGauge E, (∀ n p, (γ n).map p = g n p) ∧
        ∃ (u : ℕ → S.Configuration) (B : ℕ → H) (w : ℕ → S.Gauge)
          (T : ℕ → ASDWeightedGauge.WeakJets E S.order),
          (∀ n, (w n).val.1 = γ n ∧
            ASDWeightedGauge.WeakJetRealization E End S.metricData.metric μ S.reference.val.val
              S.nativeEnd S.order (γ n) (w n).val.2 (T n) ∧
            weakArrow S (w n) (x (ψ n)) (u n) ∧ S.Equivalent (x (ψ n)) (u n) ∧ Phys (u n) (B n)) ∧
          (∀ (j : Fin (k+1)) (p₀ : M), ∃ U : Set M, IsOpen U ∧ p₀ ∈ U ∧
            ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
              eLpNorm (fun p => (u m).val j p - (u n).val j p) 2
                (μ.restrict ((Subtype.val : P → M) ⁻¹' U)) < ENNReal.ofReal ε) ∧
          ∃ (j : Fin (k+1)) (δ : ℝ), 0 < δ ∧
            ∃ (φ : ℕ → ℕ) (R : ℕ → ℝ), StrictMono φ ∧ StrictMono (ψ ∘ φ) ∧
              Tendsto R atTop atTop ∧
              (∀ n, ENNReal.ofReal δ ≤
                eLpNorm ((u (φ n)).val j) 2 (μ.restrict {p : P | R n ≤ h p}) ∧
                (∫ p in {p : P | R n ≤ h p}, d (ψ (φ n)) p ∂μ) < 1 / ((n : ℝ) + 1)) ∧
              ∀ (X₁ : ℕ → H)
                (ψ₁ : Matrix2 →L[ℝ] Quaternion ℝ)
                (_hψ₁ : ∀ A : Matrix2, ψ₁ A =
                  (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)),
                (∀ n, Phys (x n) (X₁ n)) →
              letI := G.ambientSecondCountable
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
              let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
              let F := fun (z : S.Configuration) (p : P) => ∑ j, ‖z.val j p‖ ^ 2
              let U := fun (t : ℕ) => {p : P | (t : ℝ) ≤ h p}
              let Uend := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
              let mid := fun e => {p : P | p ∈ Uend e ∧ 5/2 < h p ∧ h p < 129/32}
              ∀ (a₀ : ℕ) (b : ℕ → ℝ) (E₀ : ℝ), 0 ≤ E₀ →
              ∀ (v : ∀ e : Bool, ℕ → ℝ × EndBase Knot e → Quaternion ℝ × F₄),
              let m := fun (a n : ℕ) (e : Bool) =>
                ((volume : Measure ℝ).restrict (Icc (a : ℝ) (b n))).prod (endBaseVolume Knot ν e)
              (∀ (e : Bool) (n : ℕ), a₀ ≤ n →
                MemLp (fun p => (v e n p).2) 2 (m a₀ n e) ∧
                (∫ p, (1 + p.1 - (a₀ : ℝ)) * ‖(v e n p).2‖ ^ 2 ∂m a₀ n e) ≤ 25 * E₀) →
              (∀ n, (∫ p in U (N n - L n - 4), F (x n) p ∂μ) ≤ (1/4 : ℝ)^n) →
              ∃ (e : Bool) (x₀ : Completion.Ambient disk),
                x₀ ∈ Set.range (Emap e) ∧ actualCompletedHeight disk x₀ ∈ Set.Icc 3 4 ∧
                ∀ bLate : ℕ, ∃ (ι d I : ℕ → ℕ) (c' : ℕ → ℝ),
                let len := fun n => d n + 1
                let j₀ := fun n => N (d n) - len n - 3
                let Dend := fun n =>
                  ∫ p in {p : ℝ × EndBase Knot e | |p.1 - (I n : ℝ)| ≤ 2},
                    ‖(v e (d n) p).2‖ ^ 2 ∂m a₀ (d n) e
                d = ψ ∘ ι ∧ StrictMono ι ∧ StrictMono d ∧ (∀ n, 0 < c' n) ∧
                (∀ n, a₀ ≤ d n ∧ a₀ + 2 ≤ I n ∧ bLate ≤ I n ∧
                  I n + 4 ≤ N (d n) ∧ len n + 3 ≤ N (d n)) ∧
                Tendsto len atTop atTop ∧
                Tendsto Dend atTop (𝓝 0) ∧
                Tendsto (fun n => (c' n)^2 * Dend n) atTop (𝓝 0) ∧
                ∃ (f : ℕ → OpenPartialHomeomorph P P) (y' : ℕ → S.Configuration)
                  (B' : ℕ → H) (yShift : ℕ → S.Configuration) (Bshift : ℕ → H),
                (∀ n : ℕ,
                let a := ((I n - 3 : ℕ) : ℝ)
                let ha : 0 ≤ a := Nat.cast_nonneg _
                (f n).source = Uend e ∧
                ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (f n).source ∧
                (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
                  ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
                    (f n (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift a ha z)) ∧
                Phys (y' n) (B' n) ∧
                (∀ p ∈ mid e, B' n p =
                  c' n • originalActualAdjointTensorPullback E J e (f n) (B (ι n)) p) ∧
                (∀ F : P → P,
                  (∀ z : UnitS3 × Completion.PositiveTime, 1 < z.2.val →
                    ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
                      (F (ASDGeometry.endPoint G e z hz)).val =
                        Emap e (originalCylinderTimeShift a ha z)) →
                  ∀ p ∈ mid e, B' n p =
                    c' n • originalActualAdjointTensorPullback E J e F (B (ι n)) p)) ∧
                (∀ ρ : ℕ → ℕ, StrictMono ρ →
                  ∀ Z : Set (Completion.Ambient disk), x₀ ∈ interior Z →
                    ¬ (∀ j : Fin (k+1), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
                      N ≤ m → N ≤ n →
                      eLpNorm (fun p => (y' (ρ m)).val j p - (y' (ρ n)).val j p)
                        2 (μ.restrict ((fun p : P => p.val) ⁻¹' Z)) < ENNReal.ofReal ε)) ∧
                (∀ n, Phys (yShift n) (Bshift n) ∧ ∀ p ∈ mid e,
                  Bshift n p = originalActualAdjointTensorPullback E J e (f n) (X₁ (d n)) p) ∧
                ((∀ n, I n < j₀ n) ∨
                  ((∀ n, j₀ n ≤ I n ∧ I n < j₀ n + len n ∧ c' n = (len n : ℝ)) ∧
                    Tendsto (fun n => c' n • (yShift n).val) atTop (𝓝 0))) := every_literal_end_shift_reads_the_same_escaping_covector.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryLiteralEndShiftReadsTheSameEscapingCovector
