import KnotHolonomy.ProofExecution20261113.OriginalTheActualLastStripHasTheStrongConnectionInItsVeryOwnFrame
import KnotHolonomy.ProofExecution20261113.OriginalTheFixedRepresentativeNeedsOnlyOneFurtherPhysicalRampAtEachLimitPoint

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

set_option maxHeartbeats 1070000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket curvatureRow matrixRead)
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open scoped Matrix Matrix.Norms.Elementwise
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck)
open OriginalTheSameChosenAffineChartHasTheActualDensityAndAllRegularReadings
open OriginalThatVeryFlatReferenceIsSmoothAcrossTheWholeNormalizedRegularAndBranchedBall
set_option linter.style.haveILetI false

open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalVanishingMovedMassSelectsThatSameSmoothReference
open OriginalTheActualScaledReferenceAndItsStrongConnectionShareThePhysicalRows

open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 CovariantSobolev ASDSectors CobordismPerturbations
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalASDRegularSourcePRO002NativeEndJointNorm
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndJointRankOneCoefficients
open OriginalTheActualUncutEndNormSpendsOnlyItsNativeTail

open MeasureTheory Filter
open scoped _root_.Topology ENNReal
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

open KnotHolonomy.ProofExecution20261113.OriginalTheMovedPhysicalConnectionAndThatVeryReferenceGiveBothStrongReads
open KnotHolonomy.ProofExecution20261113.OriginalEveryLastMovingSlabHasVanishingPhysicalColumnMass

open KnotHolonomy.ProofExecution20261113.OriginalTheActualLastStripHasTheStrongConnectionInItsVeryOwnFrame
open private reindexRead from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryLaterCoulombSubsequenceKeepsTheSameTwoStrongConnectionReads

universe u

theorem every_later_coulomb_subsequence_keeps_the_same_two_strong_connection_reads :
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
        (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      let P₀ := ASDGeometry.Complement G
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      letI : MeasurableSpace P₀ := borel P₀
      S.GeometryConditions → S.BoundaryIsFlat → 1 < ν →
      ∀ (i : P₀ ⊕ Completion.Surface disk) (R : ℝ),
        let charts := fun s => S.atlas.charts s
        let X := fun a : P₀ => extChartAt (𝓡 4) a
        let T := fun a : P₀ => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
        let ctr := fun j : P₀ ⊕ Completion.Surface disk => Sum.elim
          (fun a : P₀ => X a a)
          (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) j
        let valid := fun j : P₀ ⊕ Completion.Surface disk => Sum.elim
          (fun a : P₀ => (X a).target ∩ ((X a).symm ⁻¹' (T a).baseSet))
          (fun s => ASDGeometry.uniformizingSource G ν (charts s).chart) j
        let c := ctr i
        let Ω := Metric.ball c R
        let _W : Set P₀ := Sum.elim
          (fun a : P₀ => (X a).source ∩ ((X a) ⁻¹' Ω))
          (fun s => {p : P₀ | p.val ∈ (charts s).chart.chart.target ∧
            dist ((charts s).chart.chart.symm p.val) c < R}) i
        let D := Sum.elim (fun a : P₀ => (X a).target)
          (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) i
        let _d := Sum.elim (fun a : P₀ => AdjointCoordinateDensity.density G S.metricData.metric a)
          (fun s => actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s)) i

        let ord := fun j : P₀ ⊕ Completion.Surface disk => Sum.elim (fun _ => 1) (fun _ => ν) j
        let above := fun (j : P₀ ⊕ Completion.Surface disk) (z : Model 4) (q : P₀) =>
          Sum.elim (fun a : P₀ => (X a).symm z = q)
            (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
              ASDAdjoint.coverPoint ν (charts s).chart ⟨z, hz⟩ = q) j
        0 < R → Metric.closedBall c R ⊆ valid i →
        (∀ s, i = .inr s → ASDGeometry.normalProjection c = 0) →
        ∀ (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ), 0 < t →
        ∀ α : Model 4 ≃ₜ Model 4,
        (∀ z, α z = L (L.symm c + t • z)) →
        (∀ k z, α (integerDeck (ord i) k z) = c + integerDeck (ord i) k (α z - c)) →
        ∀ U : Set (Model 4), 0 ∈ U → α '' U ⊆ Ω →
        let _Z := {z : Model 4 | ASDGeometry.normalProjection z = 0}
        let e₄ := S4StereographicMetric.basis
        let V := ASDAdjoint.AdjointModel
        let H₁ := ASDAdjoint.CovariantTensor S.bundle 1
        let Phys := fun (x : S.Configuration) (h : H₁) =>
          ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x h
        let _read := fun (j : P₀ ⊕ Completion.Surface disk) (h : H₁) (z : Model 4) =>
          Sum.elim (fun a : P₀ =>
            (continuousMultilinearCurryFin1 ℝ (Model 4) V).symm (anchoredHomRead V a h z))
            (fun s => originalActualOffAxisCoverTensor S.bundle S.adjoint (charts s) 1 h z) j
        IsOpen U →
        ∀ e : Bool,
        let mid := {p : P₀ |
          (p.val ∈ Set.range (ASDGeometry.openEndMap (d := disk) e) ∧
            1 < actualCompletedHeight disk p.val) ∧
          5 / 2 < actualCompletedHeight disk p.val ∧
          actualCompletedHeight disk p.val < 129 / 32}
        (∀ z ∈ Metric.closedBall (0 : Model 4) 1, ∀ p, above i (α z) p → p ∈ mid) →
        ∀ (y : ℕ → S.Configuration) (A : ℕ → Fin 4 → Model 4 → V),
          SameOriginalChartRows S y i R A →
          ∀ (ρ₄ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
            (∀ q : Quaternion ℝ,
              ρ₄ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
              ρ₄ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
              ρ₄ q 1 0 = -star (ρ₄ q 0 1) ∧ ρ₄ q 1 1 = star (ρ₄ q 0 0)) →
            (∀ A : Matrix2, φ A =
              (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
        ∀ F₀ : ℕ → Fin 4 → Model 4 → V,
          (∀ n, ∀ᵐ z ∂(volume.restrict (Metric.closedBall 0 (1 / 4))), ∀ j,
            F₀ n j z = t • ∑ k : Fin 4, (L (e₄ j)).ofLp k • A n k (α z)) →
        U ⊆ Metric.closedBall 0 (1 / 4) →
        α '' Metric.closedBall 0 1 ⊆ Ω →
        ∀ (c₁ : NativeEndCylinder Knot e ≃ₜ ↥(nativeEndRegion G e)),
          ActualUncutEndRead S e c₁ →
        ∀ (a : ℕ → S.Configuration) (A₁ : ℕ → H₁), (∀ n, Phys (a n) (A₁ n)) →
        let len := fun n : ℕ => n + 1
        let F := fun (x : S.Configuration) (p : P₀) => ∑ j, ‖x.val j p‖ ^ 2
        ∀ N : ℕ → ℕ,
          (∀ n, n + len n + 12 + len n ^ 6 ≤ N n) →
          (∀ n, (∫ p in {p : P₀ | ((N n - len n - 4 : ℕ) : ℝ) ≤ actualCompletedHeight disk p.val},
            F (a n) p ∂S.measure) ≤ (1/4 : ℝ)^n) →
        ∀ (d t₀ : ℕ → ℕ), (∀ n, n ≤ d n) →
          (∀ n, N (d n) - len (d n) - 3 ≤ t₀ n ∧ t₀ n < N (d n) - 3) →
          let μ := fun n => ((volume : Measure ℝ).restrict
            (Icc ((t₀ n : ℝ) - 1) ((t₀ n : ℝ) + 2))).prod (endBaseVolume Knot ν e)
          let σ := fun n => ((↑(d n + 1 : ℕ) : ℝ) ^ 2)
          Tendsto (fun n => (y n).val) atTop (𝓝 0) →
          Tendsto (fun n => σ n • (y n).val) atTop (𝓝 0) →
          let Aq := fun n j z => φ (ASDAdjoint.modelMatrix (F₀ n j z))
          (∀ n j, ContinuousOn (Aq n j) U) →
        let Y := EndBase Knot e
        ∀ C : ℝ≥0∞, C ≠ ⊤ →
        ∀ W : Set (Model 4), volume.restrict W = volume.restrict U →
        ∀ π₀ : ℕ → Model 4 → ℝ × Y, (∀ n, Measurable (π₀ n)) →
          (∀ n, Measure.map (π₀ n) (volume.restrict W) ≤ C • μ n) →
        ∀ (frame : Model 4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
          (M : Model 4 → Matrix (Fin 4) (Fin 4) ℝ),
          (∀ z ∈ W, ∀ j, ∑ k, (M z k j) ^ 2 ≤ (2 : ℝ) ^ 2) →
        ∀ Bc : Fin 4 → Model 4 → Quaternion ℝ,
          (∀ j, ContDiffOn ℝ ∞ (Bc j) U) →
        let E := S.bundle
        letI : ∀ q : P₀, NormedAddCommGroup (E.Fiber q) :=
          fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
        letI : ∀ q : P₀, InnerProductSpace ℂ (E.Fiber q) :=
          fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
        letI : ∀ q : P₀, NormedSpace ℝ (E.Fiber q) :=
          fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
        letI : ∀ q : P₀, IsScalarTower ℝ ℂ (E.Fiber q) :=
          fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
        letI : ∀ q : P₀, FiniteDimensional ℂ (E.Fiber q) :=
          fun q => ASDAdjoint.fiberFiniteDimensional E q
        letI : ∀ q : P₀, CompleteSpace (E.Fiber q) :=
          fun q => ASDAdjoint.fiberCompleteSpace E q
        letI : ∀ q : P₀, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
          fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
        letI : ∀ q : P₀, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
          fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
        letI : ∀ q : P₀, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
          fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
        let η := φ.comp SU2HilbertTrace.toMatrix
        let r (t : ℝ) : Completion.PositiveTime :=
          ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
        let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
          actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
        let Xend (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
            PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
          WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
        (∀ᵐ z ∂volume.restrict W, ∀ n j, Aq n j z - Bc j z =
            ∑ k, M z k j • frame z (Xend (A₁ (d n)) (π₀ n z) k)) →
        ∀ s : ℕ → ℕ, StrictMono s →
          let D := fun j n z => Aq (s n) j z - Bc j z
          let C := fun j n z => Bc j z + D j n z
          (∀ n j, C j n = Aq (s n) j) ∧
          (∀ n j z, z ∈ U → (C j n z).re = 0) ∧
          (∀ j, StrongReadAt 3 0 (C j)) ∧
          (∀ j, StrongReadAt 3 0 (fun n z => σ (s n) • D j n z)) := by
  intro _Knot disk _ν _omega S G P₀
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P₀ := borel P₀
  intro hG hFlat hν i R _charts _X _T _ctr _valid _c _Ω _W₀ _D₀ _den _ord above hR hvalid hc
    L t ht α ha hd U hzero hU _Z _e₄ _V _H₁ _Phys _read hopen e _mid hmid y A hrows ρ₄ φ hρ₄ hφ F₀ hF₀
    hsub hball c₁ hc₁ a A₁ hA₁ _len _F N hN htail d t₀ hd₀ ht₀ _μ _σ hy hσ Aq hcont
    _Y C₀ hC W hW π₀ hπ hdom frame M hM Bc hBc _E
    _η _Ypos _row _Xend hdiff s hs _D C
  have hend : ∀ z ∈ U, ∀ q : P₀, above i (α z) q →
      ∃ (side : Bool) (p : UnitS3 × Completion.PositiveTime),
        1 < p.2.val ∧ ASDGeometry.openEndMap (d := disk) side p = q.val := by
    intro z hz q hq
    have hz₁ : z ∈ Metric.closedBall (0 : Model 4) 1 :=
      Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) / 4 ≤ 1) (hsub hz)
    have hm := hmid z hz₁ q hq
    obtain ⟨p, hp⟩ := hm.1.1
    have htime : actualCompletedHeight disk q.val = p.2.val :=
      (congrArg (actualCompletedHeight disk) hp.symm).trans
        (actualCompletedHeight_openEnd disk e p)
    exact ⟨e, p, hm.1.2.trans_eq htime, hp⟩
  obtain ⟨him, hread, hscaled⟩ :=
    the_actual_last_strip_has_the_strong_connection_in_its_very_own_frame
      S hG hFlat hν i R hR hvalid hc L t ht α ha hd U hzero hU hopen hend
      y A hrows ρ₄ φ hρ₄ hφ F₀ hF₀ hsub hball e c₁ hc₁ a A₁ hA₁ N hN htail d t₀ hd₀ ht₀
      hy hσ hcont C₀ hC W hW π₀ hπ hdom frame M hM Bc hBc hdiff
  have heq (n : ℕ) (j : Fin 4) : C j n = Aq (s n) j := by
    funext z
    change Bc j z + (Aq (s n) j z - Bc j z) = Aq (s n) j z
    rw [add_comm, sub_add_cancel]
  refine ⟨heq, ?_, ?_, ?_⟩
  · intro n j z hz
    rw [heq n j]
    exact him (s n) j z hz
  · intro j
    have heq' : C j = fun n => Aq (s n) j := funext fun n => heq n j
    rw [heq']
    exact reindexRead (hread j) s (Or.inr hs.tendsto_atTop)
  · intro j
    exact reindexRead (hscaled j) s (Or.inr hs.tendsto_atTop)

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
        (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      let P₀ := ASDGeometry.Complement G
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      letI : MeasurableSpace P₀ := borel P₀
      S.GeometryConditions → S.BoundaryIsFlat → 1 < ν →
      ∀ (i : P₀ ⊕ Completion.Surface disk) (R : ℝ),
        let charts := fun s => S.atlas.charts s
        let X := fun a : P₀ => extChartAt (𝓡 4) a
        let T := fun a : P₀ => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
        let ctr := fun j : P₀ ⊕ Completion.Surface disk => Sum.elim
          (fun a : P₀ => X a a)
          (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) j
        let valid := fun j : P₀ ⊕ Completion.Surface disk => Sum.elim
          (fun a : P₀ => (X a).target ∩ ((X a).symm ⁻¹' (T a).baseSet))
          (fun s => ASDGeometry.uniformizingSource G ν (charts s).chart) j
        let c := ctr i
        let Ω := Metric.ball c R
        let _W : Set P₀ := Sum.elim
          (fun a : P₀ => (X a).source ∩ ((X a) ⁻¹' Ω))
          (fun s => {p : P₀ | p.val ∈ (charts s).chart.chart.target ∧
            dist ((charts s).chart.chart.symm p.val) c < R}) i
        let D := Sum.elim (fun a : P₀ => (X a).target)
          (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) i
        let _d := Sum.elim (fun a : P₀ => AdjointCoordinateDensity.density G S.metricData.metric a)
          (fun s => actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s)) i

        let ord := fun j : P₀ ⊕ Completion.Surface disk => Sum.elim (fun _ => 1) (fun _ => ν) j
        let above := fun (j : P₀ ⊕ Completion.Surface disk) (z : Model 4) (q : P₀) =>
          Sum.elim (fun a : P₀ => (X a).symm z = q)
            (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
              ASDAdjoint.coverPoint ν (charts s).chart ⟨z, hz⟩ = q) j
        0 < R → Metric.closedBall c R ⊆ valid i →
        (∀ s, i = .inr s → ASDGeometry.normalProjection c = 0) →
        ∀ (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ), 0 < t →
        ∀ α : Model 4 ≃ₜ Model 4,
        (∀ z, α z = L (L.symm c + t • z)) →
        (∀ k z, α (integerDeck (ord i) k z) = c + integerDeck (ord i) k (α z - c)) →
        ∀ U : Set (Model 4), 0 ∈ U → α '' U ⊆ Ω →
        let _Z := {z : Model 4 | ASDGeometry.normalProjection z = 0}
        let e₄ := S4StereographicMetric.basis
        let V := ASDAdjoint.AdjointModel
        let H₁ := ASDAdjoint.CovariantTensor S.bundle 1
        let Phys := fun (x : S.Configuration) (h : H₁) =>
          ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x h
        let _read := fun (j : P₀ ⊕ Completion.Surface disk) (h : H₁) (z : Model 4) =>
          Sum.elim (fun a : P₀ =>
            (continuousMultilinearCurryFin1 ℝ (Model 4) V).symm (anchoredHomRead V a h z))
            (fun s => originalActualOffAxisCoverTensor S.bundle S.adjoint (charts s) 1 h z) j
        IsOpen U →
        ∀ e : Bool,
        let mid := {p : P₀ |
          (p.val ∈ Set.range (ASDGeometry.openEndMap (d := disk) e) ∧
            1 < actualCompletedHeight disk p.val) ∧
          5 / 2 < actualCompletedHeight disk p.val ∧
          actualCompletedHeight disk p.val < 129 / 32}
        (∀ z ∈ Metric.closedBall (0 : Model 4) 1, ∀ p, above i (α z) p → p ∈ mid) →
        ∀ (y : ℕ → S.Configuration) (A : ℕ → Fin 4 → Model 4 → V),
          SameOriginalChartRows S y i R A →
          ∀ (ρ₄ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
            (∀ q : Quaternion ℝ,
              ρ₄ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
              ρ₄ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
              ρ₄ q 1 0 = -star (ρ₄ q 0 1) ∧ ρ₄ q 1 1 = star (ρ₄ q 0 0)) →
            (∀ A : Matrix2, φ A =
              (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
        ∀ F₀ : ℕ → Fin 4 → Model 4 → V,
          (∀ n, ∀ᵐ z ∂(volume.restrict (Metric.closedBall 0 (1 / 4))), ∀ j,
            F₀ n j z = t • ∑ k : Fin 4, (L (e₄ j)).ofLp k • A n k (α z)) →
        U ⊆ Metric.closedBall 0 (1 / 4) →
        α '' Metric.closedBall 0 1 ⊆ Ω →
        ∀ (c₁ : NativeEndCylinder Knot e ≃ₜ ↥(nativeEndRegion G e)),
          ActualUncutEndRead S e c₁ →
        ∀ (a : ℕ → S.Configuration) (A₁ : ℕ → H₁), (∀ n, Phys (a n) (A₁ n)) →
        let len := fun n : ℕ => n + 1
        let F := fun (x : S.Configuration) (p : P₀) => ∑ j, ‖x.val j p‖ ^ 2
        ∀ N : ℕ → ℕ,
          (∀ n, n + len n + 12 + len n ^ 6 ≤ N n) →
          (∀ n, (∫ p in {p : P₀ | ((N n - len n - 4 : ℕ) : ℝ) ≤ actualCompletedHeight disk p.val},
            F (a n) p ∂S.measure) ≤ (1/4 : ℝ)^n) →
        ∀ (d t₀ : ℕ → ℕ), (∀ n, n ≤ d n) →
          (∀ n, N (d n) - len (d n) - 3 ≤ t₀ n ∧ t₀ n < N (d n) - 3) →
          let μ := fun n => ((volume : Measure ℝ).restrict
            (Icc ((t₀ n : ℝ) - 1) ((t₀ n : ℝ) + 2))).prod (endBaseVolume Knot ν e)
          let σ := fun n => ((↑(d n + 1 : ℕ) : ℝ) ^ 2)
          Tendsto (fun n => (y n).val) atTop (𝓝 0) →
          Tendsto (fun n => σ n • (y n).val) atTop (𝓝 0) →
          let Aq := fun n j z => φ (ASDAdjoint.modelMatrix (F₀ n j z))
          (∀ n j, ContinuousOn (Aq n j) U) →
        let Y := EndBase Knot e
        ∀ C : ℝ≥0∞, C ≠ ⊤ →
        ∀ W : Set (Model 4), volume.restrict W = volume.restrict U →
        ∀ π₀ : ℕ → Model 4 → ℝ × Y, (∀ n, Measurable (π₀ n)) →
          (∀ n, Measure.map (π₀ n) (volume.restrict W) ≤ C • μ n) →
        ∀ (frame : Model 4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
          (M : Model 4 → Matrix (Fin 4) (Fin 4) ℝ),
          (∀ z ∈ W, ∀ j, ∑ k, (M z k j) ^ 2 ≤ (2 : ℝ) ^ 2) →
        ∀ Bc : Fin 4 → Model 4 → Quaternion ℝ,
          (∀ j, ContDiffOn ℝ ∞ (Bc j) U) →
        let E := S.bundle
        letI : ∀ q : P₀, NormedAddCommGroup (E.Fiber q) :=
          fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
        letI : ∀ q : P₀, InnerProductSpace ℂ (E.Fiber q) :=
          fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
        letI : ∀ q : P₀, NormedSpace ℝ (E.Fiber q) :=
          fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
        letI : ∀ q : P₀, IsScalarTower ℝ ℂ (E.Fiber q) :=
          fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
        letI : ∀ q : P₀, FiniteDimensional ℂ (E.Fiber q) :=
          fun q => ASDAdjoint.fiberFiniteDimensional E q
        letI : ∀ q : P₀, CompleteSpace (E.Fiber q) :=
          fun q => ASDAdjoint.fiberCompleteSpace E q
        letI : ∀ q : P₀, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
          fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
        letI : ∀ q : P₀, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
          fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
        letI : ∀ q : P₀, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
          fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
        let η := φ.comp SU2HilbertTrace.toMatrix
        let r (t : ℝ) : Completion.PositiveTime :=
          ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
        let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
          actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
        let Xend (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
            PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
          WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
        (∀ᵐ z ∂volume.restrict W, ∀ n j, Aq n j z - Bc j z =
            ∑ k, M z k j • frame z (Xend (A₁ (d n)) (π₀ n z) k)) →
        ∀ s : ℕ → ℕ, StrictMono s →
          let D := fun j n z => Aq (s n) j z - Bc j z
          let C := fun j n z => Bc j z + D j n z
          (∀ n j, C j n = Aq (s n) j) ∧
          (∀ n j z, z ∈ U → (C j n z).re = 0) ∧
          (∀ j, StrongReadAt 3 0 (C j)) ∧
          (∀ j, StrongReadAt 3 0 (fun n z => σ (s n) • D j n z)) := every_later_coulomb_subsequence_keeps_the_same_two_strong_connection_reads.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryLaterCoulombSubsequenceKeepsTheSameTwoStrongConnectionReads
