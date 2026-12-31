import KnotHolonomy.ProofExecution20261113.OriginalTheMovedPhysicalConnectionAndThatVeryReferenceGiveBothStrongReads
import KnotHolonomy.ProofExecution20261113.OriginalEveryLastMovingSlabHasVanishingPhysicalColumnMass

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwoPhysicalColumnEquationsFixAllThreeLateStrongReads

universe u

private theorem subtractColumns
    (W : Set (Model 4))
    (frame : Model 4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
    (M : Model 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (B X : ℕ → Model 4 → Fin 4 → Quaternion ℝ)
    (C₀ Bc : Fin 4 → Model 4 → Quaternion ℝ)
    (Aq : ℕ → Fin 4 → Model 4 → Quaternion ℝ)
    (h : ∀ n, ∀ᵐ z ∂volume.restrict W, ∀ j,
      C₀ j z + (∑ k, M z k j • frame z (B n z k)) = Bc j z ∧
      C₀ j z + (∑ k, M z k j • frame z (B n z k + X n z k)) = Aq n j z) :
    ∀ᵐ z ∂volume.restrict W, ∀ n j, Aq n j z - Bc j z =
      ∑ k, M z k j • frame z (X n z k) := by
  refine ae_all_iff.mpr ?_
  intro n
  filter_upwards [h n] with z hz
  intro j
  rw [← (hz j).2, ← (hz j).1]
  simp only [map_add, smul_add, Finset.sum_add_distrib, ← add_assoc, add_sub_cancel_left]

private theorem removeScale {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : ℕ → E) (σ : ℕ → ℝ)
    (hscale : ∀ n, 1 ≤ σ n)
    (h : Tendsto (fun n => σ n • y n) atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 0) := by
  have hle (n : ℕ) : ‖y n‖ ≤ ‖σ n • y n‖ := by
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (hscale n))]
    exact le_mul_of_one_le_left (norm_nonneg _) (hscale n)
  exact squeeze_zero_norm hle (tendsto_zero_iff_norm_tendsto_zero.mp h)

theorem the_two_physical_column_equations_fix_all_three_late_strong_reads :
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
        let _D := Sum.elim (fun a : P₀ => (X a).target)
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
        (∀ z ∈ U, ∀ q : P₀, above i (α z) q →
          ∃ (side : Bool) (p : UnitS3 × Completion.PositiveTime),
            1 < p.2.val ∧ ASDGeometry.openEndMap (d := disk) side p = q.val) →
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
        ∀ (e : Bool) (c₁ : NativeEndCylinder Knot e ≃ₜ ↥(nativeEndRegion G e)),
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
          let σ := fun n => (↑(d n + 1 : ℕ) : ℝ)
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
        ∀ (B' : Fin 4 → ℝ × Y → Quaternion ℝ) (C₀ : Fin 4 → Model 4 → Quaternion ℝ),
          (∀ n, ∀ᵐ z ∂volume.restrict W, ∀ j,
            C₀ j z + (∑ k, M z k j • frame z (B' k (π₀ n z))) = Bc j z ∧
            C₀ j z + (∑ k, M z k j • frame z
              (B' k (π₀ n z) + Xend (A₁ (d n)) (π₀ n z) k)) = Aq n j z) →
          (∀ n j z, z ∈ U → (Aq n j z).re = 0) ∧
          (∀ j, StrongReadAt 3 0 (fun n => Aq n j)) ∧
          (∀ j, StrongReadAt 3 0 (fun n z => Aq n j z - Bc j z)) ∧
          (∀ j, StrongReadAt 3 0 (fun n z => σ n • (Aq n j z - Bc j z))) := by
  intro _Knot _disk ν _omega S G P₀
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P₀ := borel P₀
  intro hG hFlat hν i R _charts _X _T _ctr _valid _c _Ω _W₀ _D₀ _den _ord _above hR hvalid hc
    L t ht α ha hd U hzero hU _Z _e₄ _V _H₁ _Phys _read hopen hend y A hrows ρ₄ φ hρ₄ hφ F₀ hF₀
    hsub hball e c₁ hc₁ a A₁ hA₁ _len _F N hN htail d t₀ hd₀ ht₀ μ σ hσ Aq hcont
    _Y C hC W hW π₀ hπ hdom frame M hM Bc hBc _E
    _η _Ypos _row Xend B' C₀ heq
  have hν' : 0 < (ν : ℝ) := by
    exact_mod_cast (Nat.zero_lt_one.trans hν)
  have hmass := every_last_moving_slab_has_vanishing_physical_column_mass
    S hG hν' e φ hφ c₁ hc₁ a A₁ hA₁ N hN htail d t₀ hd₀ ht₀
  have hscale (n : ℕ) : 1 ≤ σ n := by
    change (1 : ℝ) ≤ ↑(d n + 1 : ℕ)
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le (d n)))
  have hy := removeScale (fun n => (y n).val) σ hscale hσ
  have hdiff := subtractColumns W frame M
    (fun n z k => B' k (π₀ n z))
    (fun n z k => Xend (A₁ (d n)) (π₀ n z) k) C₀ Bc Aq heq
  have reads (b : ℕ → ℝ) (hb : ∀ n, 1 ≤ b n)
      (hby : Tendsto (fun n => b n • (y n).val) atTop (𝓝 0)) :
      (∀ n j z, z ∈ U → (Aq n j z).re = 0) ∧
      (∀ j, StrongReadAt 3 0 (fun n => Aq n j)) ∧
      (∀ j, StrongReadAt 3 0 (fun n z => b n • (Aq n j z - Bc j z))) := by
    exact the_moved_physical_connection_and_that_very_reference_give_both_strong_reads
      S hG hFlat hν i R hR hvalid hc L t ht α ha hd U hzero hU hopen hend
      y A hrows ρ₄ φ hρ₄ hφ F₀ (fun n => ae_restrict_of_ae_restrict_of_subset hsub (hF₀ n))
      hsub hball b hy hby hcont μ C hC W hW π₀ hπ hdom
      (fun n => Xend (A₁ (d n))) (fun n => ENNReal.ofReal ((1/4 : ℝ)^(d n)))
      hmass.1 hmass.2.1 hmass.2.2 frame M hM Bc hBc hb hdiff
  have scaled := reads σ hscale hσ
  have plain := reads (fun _ => 1) (fun _ => le_rfl) (by simpa only [one_smul] using hy)
  refine ⟨scaled.1, scaled.2.1, ?_, scaled.2.2⟩
  intro j
  simpa only [one_smul] using plain.2.2 j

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
        let _D := Sum.elim (fun a : P₀ => (X a).target)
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
        (∀ z ∈ U, ∀ q : P₀, above i (α z) q →
          ∃ (side : Bool) (p : UnitS3 × Completion.PositiveTime),
            1 < p.2.val ∧ ASDGeometry.openEndMap (d := disk) side p = q.val) →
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
        ∀ (e : Bool) (c₁ : NativeEndCylinder Knot e ≃ₜ ↥(nativeEndRegion G e)),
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
          let σ := fun n => (↑(d n + 1 : ℕ) : ℝ)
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
        ∀ (B' : Fin 4 → ℝ × Y → Quaternion ℝ) (C₀ : Fin 4 → Model 4 → Quaternion ℝ),
          (∀ n, ∀ᵐ z ∂volume.restrict W, ∀ j,
            C₀ j z + (∑ k, M z k j • frame z (B' k (π₀ n z))) = Bc j z ∧
            C₀ j z + (∑ k, M z k j • frame z
              (B' k (π₀ n z) + Xend (A₁ (d n)) (π₀ n z) k)) = Aq n j z) →
          (∀ n j z, z ∈ U → (Aq n j z).re = 0) ∧
          (∀ j, StrongReadAt 3 0 (fun n => Aq n j)) ∧
          (∀ j, StrongReadAt 3 0 (fun n z => Aq n j z - Bc j z)) ∧
          (∀ j, StrongReadAt 3 0 (fun n z => σ n • (Aq n j z - Bc j z))) := the_two_physical_column_equations_fix_all_three_late_strong_reads.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheTwoPhysicalColumnEquationsFixAllThreeLateStrongReads
