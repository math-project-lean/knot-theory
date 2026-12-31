import KnotHolonomy.ProofExecution20261113.OriginalOneGlobalGaugeAndOnePhysicalSequenceReachTheSameBadPoint
import KnotHolonomy.ProofExecution20261113.OriginalTheTwoActualCostTablesGiveTheVerySameLiftedWindowIntegrals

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
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualGlobalGaugeMeetsEscapeOnTheOriginalMeasuredCostTable

universe u

theorem the_actual_global_gauge_meets_escape_on_the_original_measured_cost_table :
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
      (∀ n, ∃ (K : Set M) (O₁ O₂ : Set P) (u₁ u₂ : S.Gauge),
        IsCompact K ∧ IsOpen O₁ ∧ IsOpen O₂ ∧
        (Subtype.val : P → M) ⁻¹' Kᶜ ⊆ O₁ ∪ O₂ ∧
        (∀ p ∈ O₁, g n p = u₁.val.1.map p) ∧
        (∀ p ∈ O₂, g n p = u₂.val.1.map p)) →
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
              ∀ (N : ℕ → ℕ) (X₁ : ℕ → H)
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
              let W := fun (e : Bool) (t l : ℕ) =>
                {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
              let F := fun (z : S.Configuration) (p : P) => ∑ j, ‖z.val j p‖ ^ 2
              let U := fun (t : ℕ) => {p : P | (t : ℝ) ≤ h p}
              let Uend := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
              let mid := fun e => {p : P | p ∈ Uend e ∧ 5/2 < h p ∧ h p < 129/32}
              ∀ a : ℕ,
              let ρ := fun n : ℕ => φ (a+n)
              let Φ := ψ ∘ ρ
              let y := u ∘ ρ
              let Y := B ∘ ρ
              let L := fun n : ℕ => n+1
              let t := fun n => N n - L n - 3
              let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
              let q := fun n (s : ℝ) =>
                (∑ i ∈ Finset.range (L n), θ (s - ((t n : ℝ) + (i : ℝ)) + 3)) / (L n : ℝ)
              (∀ n, n + L n + 12 + L n ^ 6 ≤ N n) →
              (∀ n, (∫ p in U (N n - L n - 4), F (x n) p ∂μ) ≤ (1/4 : ℝ)^n) →
              (∀ i, ∀ᵐ p ∂μ, q (Φ i) (h p) = 1 → deriv (q (Φ i)) (h p) = 0 →
                ∃ (e : Bool) (z : ℝ × EndBase Knot e) (w : Quaternion ℝ) (r : Fin 4 → Quaternion ℝ),
                  1 < z.1 ∧
                  let time : Completion.PositiveTime :=
                    ⟨max 1 z.1, zero_lt_one.trans_le (le_max_left 1 z.1)⟩
                  let hp := actual_boundary_cylinder_is_off_surface G e (z.2, time)
                  p = ASDGeometry.endPoint G e (z.2.val, time) hp ∧
                  let η := ψ₁.comp SU2HilbertTrace.toMatrix
                  let row (B : ASDAdjoint.CovariantTensor E 1) :=
                    actualEndRankOneCoefficients E e (ν : ℝ) 1 B (z.2, time)
                  let read (B : ASDAdjoint.CovariantTensor E 1) : F₄ :=
                    WithLp.toLp 2 (fun k : Fin 4 => η (row B k))
                  let x : Fin 4 → Quaternion ℝ := fun k => read (X₁ (Φ i)) k
                  let y : Fin 4 → Quaternion ℝ := fun k => read (Y i) k
                  let θ := q (Φ i) (h p)
                  let d := deriv (q (Φ i)) (h p)
                  let V := (1 - θ) • w + θ • (1 : Quaternion ℝ)
                  let D := fun k => (1 - θ) • r k - θ • x k +
                    (if k = 0 then d else 0) • (1 - w)
                  let P := ‖V‖⁻¹ • V
                  let b := fun k => -((‖V‖⁻¹ • (D k - ⟪P, D k⟫_ℝ • P)) * star P)
                  y = b) →
              ∀ (b : ℕ → ℝ) (E₀ : ℝ)
                (vrow : ∀ e : Bool, ℕ × ℕ → ℝ × EndBase Knot e → Quaternion ℝ × F₄),
              let m₀ := fun (n : ℕ) (e : Bool) =>
                ((volume : Measure ℝ).restrict (Icc (a : ℝ) (b n))).prod (endBaseVolume Knot ν e)
              (∀ n : ℕ, a ≤ n → ∀ e : Bool,
                MemLp (fun p => (vrow e (a,n) p).2) 2 (m₀ n e) ∧
                (∫ p, (1 + p.1 - (a : ℝ)) * ‖(vrow e (a,n) p).2‖ ^ 2 ∂m₀ n e) ≤ 25 * E₀) →
              StrictMono ρ ∧ StrictMono Φ ∧
              ∃ _ha : ∀ n, a ≤ Φ n,
              let Δ := fun (n : ℕ) (e : Bool) (j : ℕ) =>
                ∫ p in {p : ℝ × EndBase Knot e | |p.1 - (j : ℝ)| ≤ 2},
                  ‖(vrow e (a,Φ n) p).2‖ ^ 2 ∂m₀ (Φ n) e
              let u := fun (n : ℕ) (e : Bool) (j : ℕ) => ∫ p in W e j 0, F (y n) p ∂μ
              ∃ (e : Bool) (σ j : ℕ → ℕ) (c : ℕ → ℝ), StrictMono σ ∧ Tendsto j atTop atTop ∧
                (∀ n, 3 ≤ j n ∧ j n < N (Φ (σ n)) - 3 ∧ 0 < c n) ∧
                ((∀ n, j n < t (Φ (σ n))) ∨
                  (∀ n, t (Φ (σ n)) ≤ j n ∧ c n = (L (Φ (σ n)) : ℝ))) ∧
                Tendsto (fun n => (c n)^2 * u (σ n) e (j n)) atTop atTop ∧
                Tendsto (fun n => Δ (σ n) e (j n)) atTop (𝓝 0) ∧
                Tendsto (fun n => (c n)^2 * Δ (σ n) e (j n)) atTop (𝓝 0) ∧
              ∃ (f : ℕ → OpenPartialHomeomorph P P) (y' : ℕ → S.Configuration) (B : ℕ → H),
                (∀ n : ℕ,
                let a := ((j n - 3 : ℕ) : ℝ)
                let ha : 0 ≤ a := Nat.cast_nonneg _
                (f n).source = Uend e ∧ (f n).target = {q | q ∈ Uend e ∧ 1 + a < h q} ∧
                ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (f n).source ∧
                ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n).symm (f n).target ∧
                (∀ q ∈ Uend e, ∀ (u v : TangentSpace (𝓡 4) q),
                  S.metricData.metric.tensor q u v =
                    S.metricData.metric.tensor (f n q)
                      (mfderiv (𝓡 4) (𝓡 4) (f n : P → P) q u)
                      (mfderiv (𝓡 4) (𝓡 4) (f n : P → P) q v)) ∧
                (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
                  ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
                    (f n (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift a ha z)) ∧
                (∀ q ∈ Uend e, h (f n q) = h q + a) ∧
                (let push : P → P := by classical exact (Uend e).piecewise (f n) id
                 MeasurePreserving push (μ.restrict (Uend e)) (μ.restrict (f n).target) ∧
                 ∀ l : ℕ, l ≤ 1 →
                   MeasurePreserving push (μ.restrict (W e 3 l)) (μ.restrict (W e (j n) l))) ∧
                Phys (y' n) (B n) ∧
                (∀ p ∈ mid e, B n p =
                  c n • originalActualAdjointTensorPullback E J e (f n) (Y (σ n)) p) ∧
                (∀ j : Fin (k+1), ∀ᵐ q ∂μ.restrict (mid e),
                  ‖(y' n).val j q‖ = c n * ‖(y (σ n)).val j (f n q)‖) ∧
                (∫ p in W e 3 0, F (y' n) p ∂μ) =
                  (c n)^2 * (∫ p in W e (j n) 0, F (y (σ n)) p ∂μ) ∧
                (∀ p ∈ mid e, (j n : ℝ) - 1/2 < h (f n p) ∧
                  h (f n p) < (j n : ℝ) + 1 + 1/32) ∧
                (∀ b : ℕ, j n < b → ∀ p ∈ mid e, h (f n p) < (b : ℝ) + 1/8)) ∧
                ∃ (x₀ : Completion.Ambient disk) (τ : ℕ → ℕ),
                x₀ ∈ Set.range (Emap e) ∧ actualCompletedHeight disk x₀ ∈ Set.Icc 3 4 ∧
                StrictMono τ ∧
                ∀ ρ : ℕ → ℕ, StrictMono ρ →
                  ∀ Z : Set (Completion.Ambient disk), x₀ ∈ interior Z →
                    ¬ (∀ j : Fin (k+1), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
                      N ≤ m → N ≤ n →
                      eLpNorm (fun p => (y' (τ (ρ m))).val j p - (y' (τ (ρ n))).val j p)
                        2 (μ.restrict ((fun p : P => p.val) ⁻¹' Z)) < ENNReal.ofReal ε) := by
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
  intro hg hmeas hν horder x ψ g hends hwindows hlifts hψ hbad h d hd
  obtain ⟨γ, hγ, u₀, B, w, T, hw, hlocal, i, δ₀, hδ₀, φ, R₀, hφ, hcomp, hR₀, hmass, hnext⟩ :=
    OriginalOneGlobalGaugeAndOnePhysicalSequenceReachTheSameBadPoint.one_global_gauge_and_one_physical_sequence_reach_the_same_bad_point
      S hg hmeas hν horder x ψ g hends hwindows hlifts hψ hbad d hd
  refine ⟨γ, hγ, u₀, B, w, T, hw, hlocal, i, δ₀, hδ₀, φ, R₀, hφ, hcomp, hR₀, hmass, ?_⟩
  intro N X₁ ψ₁ hψ₁ hx _Emap _W _F _U _Uend _mid
    a _ρ Φ _y _Y _L _t _θ _q hlarge hsmall hread b E₀ vrow m₀ hrows
  let Z := fun e : Bool => ULift.{u} (EndBase Knot e)
  let f := fun (e : Bool) (p : ℝ × EndBase Knot e) => (p.1, (ULift.up p.2 : Z e))
  let ν₁ := fun (n : ℕ) (e : Bool) => (m₀ n e).map (f e)
  obtain ⟨r₁, hr⟩ :=
    OriginalTheTwoActualCostTablesGiveTheVerySameLiftedWindowIntegrals.the_two_actual_cost_tables_give_the_very_same_lifted_window_integrals.{u}
      Knot ν a b E₀ vrow hrows
  have hsupport : ∀ (n : ℕ) (_hn : a ≤ n) (e : Bool),
      ∀ᵐ p ∂ν₁ n e, p.1 ∈ Icc (a : ℝ) (b n) :=
    fun n hn e => (hr n hn e).1
  have hcost : ∀ (n : ℕ) (hn : a ≤ n) (e : Bool),
      (∫ p, (1 + p.1 - (a : ℝ)) * ‖r₁ n hn e p‖ ^ 2 ∂ν₁ n e) ≤ 25 * E₀ :=
    fun n hn e => (hr n hn e).2.1
  obtain ⟨hρ, hΦ, ha, side, σ, j, c, hσ, hj, hloc, hside, hu₁, hΔ, hcΔ, hrest⟩ :=
    hnext N X₁ ψ₁ hψ₁ hx a hlarge hsmall hread Z (fun n _ => ν₁ n) (fun n _ _ => b n)
      E₀ r₁ hsupport hcost
  refine ⟨hρ, hΦ, ha, side, σ, j, c, hσ, hj, hloc, hside, hu₁, ?_, ?_, hrest⟩
  · apply hΔ.congr'
    exact Eventually.of_forall fun n =>
      (hr (Φ (σ n)) (ha (σ n)) side).2.2.2 (j n)
  · apply hcΔ.congr'
    exact Eventually.of_forall fun n =>
      congrArg (fun z : ℝ => (c n)^2 * z)
        ((hr (Φ (σ n)) (ha (σ n)) side).2.2.2 (j n))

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
      (∀ n, ∃ (K : Set M) (O₁ O₂ : Set P) (u₁ u₂ : S.Gauge),
        IsCompact K ∧ IsOpen O₁ ∧ IsOpen O₂ ∧
        (Subtype.val : P → M) ⁻¹' Kᶜ ⊆ O₁ ∪ O₂ ∧
        (∀ p ∈ O₁, g n p = u₁.val.1.map p) ∧
        (∀ p ∈ O₂, g n p = u₂.val.1.map p)) →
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
              ∀ (N : ℕ → ℕ) (X₁ : ℕ → H)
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
              let W := fun (e : Bool) (t l : ℕ) =>
                {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
              let F := fun (z : S.Configuration) (p : P) => ∑ j, ‖z.val j p‖ ^ 2
              let U := fun (t : ℕ) => {p : P | (t : ℝ) ≤ h p}
              let Uend := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
              let mid := fun e => {p : P | p ∈ Uend e ∧ 5/2 < h p ∧ h p < 129/32}
              ∀ a : ℕ,
              let ρ := fun n : ℕ => φ (a+n)
              let Φ := ψ ∘ ρ
              let y := u ∘ ρ
              let Y := B ∘ ρ
              let L := fun n : ℕ => n+1
              let t := fun n => N n - L n - 3
              let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
              let q := fun n (s : ℝ) =>
                (∑ i ∈ Finset.range (L n), θ (s - ((t n : ℝ) + (i : ℝ)) + 3)) / (L n : ℝ)
              (∀ n, n + L n + 12 + L n ^ 6 ≤ N n) →
              (∀ n, (∫ p in U (N n - L n - 4), F (x n) p ∂μ) ≤ (1/4 : ℝ)^n) →
              (∀ i, ∀ᵐ p ∂μ, q (Φ i) (h p) = 1 → deriv (q (Φ i)) (h p) = 0 →
                ∃ (e : Bool) (z : ℝ × EndBase Knot e) (w : Quaternion ℝ) (r : Fin 4 → Quaternion ℝ),
                  1 < z.1 ∧
                  let time : Completion.PositiveTime :=
                    ⟨max 1 z.1, zero_lt_one.trans_le (le_max_left 1 z.1)⟩
                  let hp := actual_boundary_cylinder_is_off_surface G e (z.2, time)
                  p = ASDGeometry.endPoint G e (z.2.val, time) hp ∧
                  let η := ψ₁.comp SU2HilbertTrace.toMatrix
                  let row (B : ASDAdjoint.CovariantTensor E 1) :=
                    actualEndRankOneCoefficients E e (ν : ℝ) 1 B (z.2, time)
                  let read (B : ASDAdjoint.CovariantTensor E 1) : F₄ :=
                    WithLp.toLp 2 (fun k : Fin 4 => η (row B k))
                  let x : Fin 4 → Quaternion ℝ := fun k => read (X₁ (Φ i)) k
                  let y : Fin 4 → Quaternion ℝ := fun k => read (Y i) k
                  let θ := q (Φ i) (h p)
                  let d := deriv (q (Φ i)) (h p)
                  let V := (1 - θ) • w + θ • (1 : Quaternion ℝ)
                  let D := fun k => (1 - θ) • r k - θ • x k +
                    (if k = 0 then d else 0) • (1 - w)
                  let P := ‖V‖⁻¹ • V
                  let b := fun k => -((‖V‖⁻¹ • (D k - ⟪P, D k⟫_ℝ • P)) * star P)
                  y = b) →
              ∀ (b : ℕ → ℝ) (E₀ : ℝ)
                (vrow : ∀ e : Bool, ℕ × ℕ → ℝ × EndBase Knot e → Quaternion ℝ × F₄),
              let m₀ := fun (n : ℕ) (e : Bool) =>
                ((volume : Measure ℝ).restrict (Icc (a : ℝ) (b n))).prod (endBaseVolume Knot ν e)
              (∀ n : ℕ, a ≤ n → ∀ e : Bool,
                MemLp (fun p => (vrow e (a,n) p).2) 2 (m₀ n e) ∧
                (∫ p, (1 + p.1 - (a : ℝ)) * ‖(vrow e (a,n) p).2‖ ^ 2 ∂m₀ n e) ≤ 25 * E₀) →
              StrictMono ρ ∧ StrictMono Φ ∧
              ∃ _ha : ∀ n, a ≤ Φ n,
              let Δ := fun (n : ℕ) (e : Bool) (j : ℕ) =>
                ∫ p in {p : ℝ × EndBase Knot e | |p.1 - (j : ℝ)| ≤ 2},
                  ‖(vrow e (a,Φ n) p).2‖ ^ 2 ∂m₀ (Φ n) e
              let u := fun (n : ℕ) (e : Bool) (j : ℕ) => ∫ p in W e j 0, F (y n) p ∂μ
              ∃ (e : Bool) (σ j : ℕ → ℕ) (c : ℕ → ℝ), StrictMono σ ∧ Tendsto j atTop atTop ∧
                (∀ n, 3 ≤ j n ∧ j n < N (Φ (σ n)) - 3 ∧ 0 < c n) ∧
                ((∀ n, j n < t (Φ (σ n))) ∨
                  (∀ n, t (Φ (σ n)) ≤ j n ∧ c n = (L (Φ (σ n)) : ℝ))) ∧
                Tendsto (fun n => (c n)^2 * u (σ n) e (j n)) atTop atTop ∧
                Tendsto (fun n => Δ (σ n) e (j n)) atTop (𝓝 0) ∧
                Tendsto (fun n => (c n)^2 * Δ (σ n) e (j n)) atTop (𝓝 0) ∧
              ∃ (f : ℕ → OpenPartialHomeomorph P P) (y' : ℕ → S.Configuration) (B : ℕ → H),
                (∀ n : ℕ,
                let a := ((j n - 3 : ℕ) : ℝ)
                let ha : 0 ≤ a := Nat.cast_nonneg _
                (f n).source = Uend e ∧ (f n).target = {q | q ∈ Uend e ∧ 1 + a < h q} ∧
                ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (f n).source ∧
                ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n).symm (f n).target ∧
                (∀ q ∈ Uend e, ∀ (u v : TangentSpace (𝓡 4) q),
                  S.metricData.metric.tensor q u v =
                    S.metricData.metric.tensor (f n q)
                      (mfderiv (𝓡 4) (𝓡 4) (f n : P → P) q u)
                      (mfderiv (𝓡 4) (𝓡 4) (f n : P → P) q v)) ∧
                (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
                  ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
                    (f n (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift a ha z)) ∧
                (∀ q ∈ Uend e, h (f n q) = h q + a) ∧
                (let push : P → P := by classical exact (Uend e).piecewise (f n) id
                 MeasurePreserving push (μ.restrict (Uend e)) (μ.restrict (f n).target) ∧
                 ∀ l : ℕ, l ≤ 1 →
                   MeasurePreserving push (μ.restrict (W e 3 l)) (μ.restrict (W e (j n) l))) ∧
                Phys (y' n) (B n) ∧
                (∀ p ∈ mid e, B n p =
                  c n • originalActualAdjointTensorPullback E J e (f n) (Y (σ n)) p) ∧
                (∀ j : Fin (k+1), ∀ᵐ q ∂μ.restrict (mid e),
                  ‖(y' n).val j q‖ = c n * ‖(y (σ n)).val j (f n q)‖) ∧
                (∫ p in W e 3 0, F (y' n) p ∂μ) =
                  (c n)^2 * (∫ p in W e (j n) 0, F (y (σ n)) p ∂μ) ∧
                (∀ p ∈ mid e, (j n : ℝ) - 1/2 < h (f n p) ∧
                  h (f n p) < (j n : ℝ) + 1 + 1/32) ∧
                (∀ b : ℕ, j n < b → ∀ p ∈ mid e, h (f n p) < (b : ℝ) + 1/8)) ∧
                ∃ (x₀ : Completion.Ambient disk) (τ : ℕ → ℕ),
                x₀ ∈ Set.range (Emap e) ∧ actualCompletedHeight disk x₀ ∈ Set.Icc 3 4 ∧
                StrictMono τ ∧
                ∀ ρ : ℕ → ℕ, StrictMono ρ →
                  ∀ Z : Set (Completion.Ambient disk), x₀ ∈ interior Z →
                    ¬ (∀ j : Fin (k+1), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
                      N ≤ m → N ≤ n →
                      eLpNorm (fun p => (y' (τ (ρ m))).val j p - (y' (τ (ρ n))).val j p)
                        2 (μ.restrict ((fun p : P => p.val) ⁻¹' Z)) < ENNReal.ofReal ε) := the_actual_global_gauge_meets_escape_on_the_original_measured_cost_table.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualGlobalGaugeMeetsEscapeOnTheOriginalMeasuredCostTable
