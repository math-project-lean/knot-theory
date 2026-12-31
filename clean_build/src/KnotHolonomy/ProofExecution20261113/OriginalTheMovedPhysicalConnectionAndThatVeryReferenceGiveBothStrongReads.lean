import KnotHolonomy.ProofExecution20261113.OriginalVanishingMovedMassSelectsThatSameSmoothReference
import KnotHolonomy.ProofExecution20261113.OriginalTheActualScaledReferenceAndItsStrongConnectionShareThePhysicalRows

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheMovedPhysicalConnectionAndThatVeryReferenceGiveBothStrongReads

universe u

theorem the_moved_physical_connection_and_that_very_reference_give_both_strong_reads :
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
        let Z := {z : Model 4 | ASDGeometry.normalProjection z = 0}
        let e₄ := S4StereographicMetric.basis
        let V := ASDAdjoint.AdjointModel
        let H₁ := ASDAdjoint.CovariantTensor S.bundle 1
        let Phys := fun (x : S.Configuration) (h : H₁) =>
          ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x h
        let read := fun (j : P₀ ⊕ Completion.Surface disk) (h : H₁) (z : Model 4) =>
          Sum.elim (fun a : P₀ =>
            (continuousMultilinearCurryFin1 ℝ (Model 4) V).symm (anchoredHomRead V a h z))
            (fun s => originalActualOffAxisCoverTensor S.bundle S.adjoint (charts s) 1 h z) j
        IsOpen U →
        (∀ z ∈ U, ∀ q : P₀, above i (α z) q →
          ∃ (side : Bool) (p : UnitS3 × Completion.PositiveTime),
            1 < p.2.val ∧ ASDGeometry.openEndMap (d := disk) side p = q.val) →
        ∀ (x : ℕ → S.Configuration) (A : ℕ → Fin 4 → Model 4 → V),
          SameOriginalChartRows S x i R A →
          ∀ (ρ₄ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
            (∀ q : Quaternion ℝ,
              ρ₄ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
              ρ₄ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
              ρ₄ q 1 0 = -star (ρ₄ q 0 1) ∧ ρ₄ q 1 1 = star (ρ₄ q 0 0)) →
            (∀ A : Matrix2, φ A =
              (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
        ∀ F₀ : ℕ → Fin 4 → Model 4 → V,
          (∀ n, ∀ᵐ z ∂(volume.restrict U), ∀ j,
            F₀ n j z = t • ∑ k : Fin 4, (L (e₄ j)).ofLp k • A n k (α z)) →
        U ⊆ Metric.closedBall 0 (1 / 4) →
        α '' Metric.closedBall 0 1 ⊆ Ω →
        ∀ σ : ℕ → ℝ,
          Tendsto (fun n => (x n).val) atTop (𝓝 0) →
          Tendsto (fun n => σ n • (x n).val) atTop (𝓝 0) →
          let Aq := fun n j z => φ (ASDAdjoint.modelMatrix (F₀ n j z))
          (∀ n j, ContinuousOn (Aq n j) U) →
        ∀ {Y : Type} [MeasurableSpace Y] (μ : ℕ → Measure Y) (C : ℝ≥0∞),
          C ≠ ⊤ →
        ∀ W : Set (Model 4), volume.restrict W = volume.restrict U →
        ∀ π₀ : ℕ → Model 4 → Y, (∀ n, Measurable (π₀ n)) →
          (∀ n, Measure.map (π₀ n) (volume.restrict W) ≤ C • μ n) →
        ∀ (X₁ : ℕ → Y → PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) (η : ℕ → ℝ≥0∞),
          Tendsto η atTop (𝓝 0) →
          (∀ n, AEMeasurable (fun p => ‖X₁ n p‖) (μ n)) →
          (∀ n, (∫⁻ p, ENNReal.ofReal (‖X₁ n p‖ ^ 2) ∂μ n) ≤ η n) →
        ∀ (frame : Model 4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
          (M : Model 4 → Matrix (Fin 4) (Fin 4) ℝ),
          (∀ z ∈ W, ∀ j, ∑ k, (M z k j) ^ 2 ≤ (2 : ℝ) ^ 2) →
        ∀ Bc : Fin 4 → Model 4 → Quaternion ℝ,
          (∀ j, ContDiffOn ℝ ∞ (Bc j) U) →
          (∀ n, 1 ≤ σ n) →
          (∀ᵐ z ∂volume.restrict W, ∀ n j, Aq n j z - Bc j z =
            ∑ k, M z k j • frame z (X₁ n (π₀ n z) k)) →
          (∀ n j z, z ∈ U → (Aq n j z).re = 0) ∧
          (∀ j, StrongReadAt 3 0 (fun n => Aq n j)) ∧
          (∀ j, StrongReadAt 3 0 (fun n z => σ n • (Aq n j z - Bc j z))) := by
  intro Knot disk ν omega S G P₀
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P₀ := borel P₀
  intro hG hFlat hν i R charts X T ctr valid c Ω W₀ D d ord above hR hvalid hc
    L t ht α ha hd U hzero hU Z e₄ V H₁ Phys read hopen hend x A hrows ρ₄ φ hρ₄ hφ F₀ hF₀
    hsub hball σ hx hσ Aq hcont
    Y mY μ C hC W hW π₀ hπ hdom X₁ η hη hm hmass frame M hM Bc hBc hscale hdiff
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, r, _, hscaled⟩ :=
    the_actual_scaled_reference_and_its_strong_connection_share_the_physical_rows
      S hG hFlat hν i R hR hvalid hc L t ht α ha hd U hzero hU hopen hend
      x A hrows ρ₄ φ hρ₄ hφ F₀ hF₀ hsub hball σ hx hσ hcont
  let Q := fun k j => (P (e₄ j)).ofLp k
  let Rc := fun j z => ∑ k : Fin 4, Q k j • r k (α z)
  let B := fun j z => φ (matrixRead (Rc j z))
  have hread := hscaled.2.2.2.2
  have hboth (j : Fin 4) : ContinuousOn (B j) U ∧ ContinuousOn (Bc j) U :=
    ⟨(hscaled.1 j).2.1.continuousOn, (hBc j).continuousOn⟩
  have hsame := vanishing_moved_mass_selects_that_same_smooth_reference
    μ C hC U W hopen hzero hW π₀ hπ hdom X₁ η hη hm hmass frame M hM
    Aq B Bc σ hscale hboth hdiff hread.2.2.1 hread.2.2.2
  exact ⟨hscaled.2.2.2.1, hread.1, hsame.2⟩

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
        let Z := {z : Model 4 | ASDGeometry.normalProjection z = 0}
        let e₄ := S4StereographicMetric.basis
        let V := ASDAdjoint.AdjointModel
        let H₁ := ASDAdjoint.CovariantTensor S.bundle 1
        let Phys := fun (x : S.Configuration) (h : H₁) =>
          ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x h
        let read := fun (j : P₀ ⊕ Completion.Surface disk) (h : H₁) (z : Model 4) =>
          Sum.elim (fun a : P₀ =>
            (continuousMultilinearCurryFin1 ℝ (Model 4) V).symm (anchoredHomRead V a h z))
            (fun s => originalActualOffAxisCoverTensor S.bundle S.adjoint (charts s) 1 h z) j
        IsOpen U →
        (∀ z ∈ U, ∀ q : P₀, above i (α z) q →
          ∃ (side : Bool) (p : UnitS3 × Completion.PositiveTime),
            1 < p.2.val ∧ ASDGeometry.openEndMap (d := disk) side p = q.val) →
        ∀ (x : ℕ → S.Configuration) (A : ℕ → Fin 4 → Model 4 → V),
          SameOriginalChartRows S x i R A →
          ∀ (ρ₄ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
            (∀ q : Quaternion ℝ,
              ρ₄ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
              ρ₄ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
              ρ₄ q 1 0 = -star (ρ₄ q 0 1) ∧ ρ₄ q 1 1 = star (ρ₄ q 0 0)) →
            (∀ A : Matrix2, φ A =
              (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
        ∀ F₀ : ℕ → Fin 4 → Model 4 → V,
          (∀ n, ∀ᵐ z ∂(volume.restrict U), ∀ j,
            F₀ n j z = t • ∑ k : Fin 4, (L (e₄ j)).ofLp k • A n k (α z)) →
        U ⊆ Metric.closedBall 0 (1 / 4) →
        α '' Metric.closedBall 0 1 ⊆ Ω →
        ∀ σ : ℕ → ℝ,
          Tendsto (fun n => (x n).val) atTop (𝓝 0) →
          Tendsto (fun n => σ n • (x n).val) atTop (𝓝 0) →
          let Aq := fun n j z => φ (ASDAdjoint.modelMatrix (F₀ n j z))
          (∀ n j, ContinuousOn (Aq n j) U) →
        ∀ {Y : Type} [MeasurableSpace Y] (μ : ℕ → Measure Y) (C : ℝ≥0∞),
          C ≠ ⊤ →
        ∀ W : Set (Model 4), volume.restrict W = volume.restrict U →
        ∀ π₀ : ℕ → Model 4 → Y, (∀ n, Measurable (π₀ n)) →
          (∀ n, Measure.map (π₀ n) (volume.restrict W) ≤ C • μ n) →
        ∀ (X₁ : ℕ → Y → PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) (η : ℕ → ℝ≥0∞),
          Tendsto η atTop (𝓝 0) →
          (∀ n, AEMeasurable (fun p => ‖X₁ n p‖) (μ n)) →
          (∀ n, (∫⁻ p, ENNReal.ofReal (‖X₁ n p‖ ^ 2) ∂μ n) ≤ η n) →
        ∀ (frame : Model 4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
          (M : Model 4 → Matrix (Fin 4) (Fin 4) ℝ),
          (∀ z ∈ W, ∀ j, ∑ k, (M z k j) ^ 2 ≤ (2 : ℝ) ^ 2) →
        ∀ Bc : Fin 4 → Model 4 → Quaternion ℝ,
          (∀ j, ContDiffOn ℝ ∞ (Bc j) U) →
          (∀ n, 1 ≤ σ n) →
          (∀ᵐ z ∂volume.restrict W, ∀ n j, Aq n j z - Bc j z =
            ∑ k, M z k j • frame z (X₁ n (π₀ n z) k)) →
          (∀ n j z, z ∈ U → (Aq n j z).re = 0) ∧
          (∀ j, StrongReadAt 3 0 (fun n => Aq n j)) ∧
          (∀ j, StrongReadAt 3 0 (fun n z => σ n • (Aq n j z - Bc j z))) := the_moved_physical_connection_and_that_very_reference_give_both_strong_reads.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheMovedPhysicalConnectionAndThatVeryReferenceGiveBothStrongReads
