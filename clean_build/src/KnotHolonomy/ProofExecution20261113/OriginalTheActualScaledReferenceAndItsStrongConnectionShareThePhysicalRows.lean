import KnotHolonomy.ProofExecution20261113.OriginalOneSmallNativeGermGivesBothStrongReadsOfItsActualConnection
import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalRowsAndDensityUseOneScaledReferenceAndOneActualReading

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
open OriginalOneSmallNativeGermGivesBothStrongReadsOfItsActualConnection
open OriginalTheSamePhysicalRowsAndDensityUseOneScaledReferenceAndOneActualReading
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
  (the_actual_adjoint_matrix_read_has_its_skew_trace_projection)

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualScaledReferenceAndItsStrongConnectionShareThePhysicalRows

universe u

private theorem imaginary_entry (A : Matrix2) (ha : star A = -A)
    (φ : Matrix2 →L[ℝ] Quaternion ℝ)
    (hφ : ∀ M : Matrix2, φ M =
      (⟨(M 0 0).re, (M 0 0).im, (M 0 1).re, (M 0 1).im⟩ : Quaternion ℝ)) :
    (φ A).re = 0 := by
  rw [hφ]
  change (A 0 0).re = 0
  have h := congrArg (fun M : Matrix2 => (M 0 0).re) ha
  change (A 0 0).re = -(A 0 0).re at h
  linarith

theorem the_actual_scaled_reference_and_its_strong_connection_share_the_physical_rows :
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
        ∃ P : Model 4 ≃L[ℝ] Model 4,
          (∀ z, P z = t • L z) ∧
          α = actualAffineCoordinateEquiv c P ∧
          (∀ z, HasFDerivAt α P.toContinuousLinearMap z) ∧
          (∀ a j : Fin 4, (P (e₄ j)).ofLp a = t * (L (e₄ j)).ofLp a) ∧
          (∀ k z, P (integerDeck (ord i) k z) = integerDeck (ord i) k (P z)) ∧
          (∀ z ∈ U, α z ∈ valid i) ∧
          (∀ s, i = .inr s → ∀ z, α z ∈ Z ↔ z ∈ Z) ∧
          (∀ z ∈ U, α z ∈ D ↔ ((∃ a, i = .inl a) ∨ z ∉ Z)) ∧
          α '' (U \ Z) ⊆ D ∧
          (∀ z ∈ U \ Z, ∃ q : P₀, above i (α z) q) ∧
          ∃ r : Fin 4 → Model 4 → V, (∀ j, ContDiffOn ℝ ∞ (r j) Ω) ∧
          let Q := fun k j => (P (e₄ j)).ofLp k
          let Rc := fun j z => ∑ k : Fin 4, Q k j • r k (α z)
          let B := fun j z => φ (matrixRead (Rc j z))
          let der₄ := fun (j : Fin 4) (f : Model 4 → Quaternion ℝ) z => fderiv ℝ f z (e₄ j)
          (∀ j, ContDiffOn ℝ ∞ (Rc j) U ∧ ContDiffOn ℝ ∞ (B j) U ∧
            ∀ z, (B j z).re = 0 ∧ ρ₄ (B j z) = matrixRead (Rc j z)) ∧
          (∀ z ∈ U, ∀ j k,
            der₄ j (B k) z - der₄ k (B j) z + B j z * B k z - B k z * B j z = 0) ∧
          (∀ n, ∃ h : H₁, Phys (x n) h ∧
            (∀ y ∈ Ω, ∀ j, A n j y = r j y + read i h y (fun _ => e₄ j)) ∧
            ∀ᵐ z ∂(volume.restrict U), ∀ j,
              F₀ n j z = Rc j z + read i h (α z) (fun _ => P (e₄ j))) ∧
          (∀ n j z, z ∈ U → (Aq n j z).re = 0) ∧
          let D₁ := fun j n z => Aq n j z - B j z
          (∀ j, StrongReadAt 3 0 (fun n => Aq n j)) ∧
          (∀ j, StrongReadAt 3 0 (D₁ j)) ∧
          (∀ j, StrongReadAt 3 0 (fun n z => σ n • D₁ j n z)) ∧
          (∀ j, TendstoUniformlyOn (fun n z => σ n • D₁ j n z) (fun _ => 0)
            atTop (U ∩ Metric.ball 0 (1 / 4))) := by
  intro Knot disk ν omega S G P₀
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P₀ := borel P₀
  intro hG hFlat hν i R charts X T ctr valid c Ω W D d ord above hR hvalid hc
    L t ht α ha hd U hzero hU Z e₄ V H₁ Phys read hopen hend x A hrows ρ₄ φ hρ₄ hφ F₀ hF₀
    hsub hball σ hx hσ Aq hcont
  obtain ⟨P, hP, heq, hder, hentries, hcomm, hinside, haxis, hreg, himage, hpoint,
      r, hsmooth, hscaled⟩ :=
    the_same_physical_rows_and_density_use_one_scaled_reference_and_one_actual_reading
      S hG hFlat hν i R hR hvalid hc L t ht α ha hd U hzero hU hopen hend
      x A hrows ρ₄ φ hρ₄ hφ F₀ hF₀
  refine ⟨P, hP, heq, hder, hentries, hcomm, hinside, haxis, hreg, himage, hpoint,
    r, hsmooth, ?_⟩
  intro Q Rc B der₄
  have href : (∀ j, ContDiffOn ℝ ∞ (Rc j) U ∧ ContDiffOn ℝ ∞ (B j) U ∧
      ∀ z, (B j z).re = 0 ∧ ρ₄ (B j z) = matrixRead (Rc j z)) := hscaled.1
  have hphysical := hscaled.2.2.1
  have hD : ∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, y ∈ D :=
    hscaled.2.2.2.2.2.2.2.2.1
  have hsame : (fun z => c + P z) = ⇑α :=
    congrArg (fun β : Model 4 ≃ₜ Model 4 => ⇑β) heq.symm
  have hwindow : (fun z => c + P z) '' Metric.closedBall 0 1 ⊆ Ω := by
    rw [hsame]
    exact hball
  obtain ⟨M, _, hM, _, _, hrange⟩ :=
    the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  have hskew (v : V) : star (matrixRead v) = -matrixRead v := by
    have hmem : matrixRead v ∈ Set.range M := ⟨v, hM v⟩
    rw [hrange] at hmem
    exact hmem.1
  refine ⟨href, hscaled.2.1, hphysical, ?_, ?_⟩
  · intro n j z _
    exact imaginary_entry _ (hskew (F₀ n j z)) φ hφ
  · refine one_small_native_germ_gives_both_strong_reads_of_its_actual_connection
      S hG (Nat.zero_lt_of_lt hν) i R hR hvalid hD P hwindow x σ
      (tendsto_subtype_rng.mpr hx) (tendsto_subtype_rng.mpr hσ)
      U hopen hzero hsub (φ.comp M) B Aq (fun j => (href j).2.1) hcont ?_
    intro n
    obtain ⟨H, hH, _, hF⟩ := hphysical n
    refine ⟨H, hH, ?_⟩
    filter_upwards [hF] with z hz j
    change φ (matrixRead (F₀ n j z)) - φ (matrixRead (Rc j z)) =
      φ (M (read i H (c + P z) (fun _ => P (e₄ j))))
    rw [show c + P z = α z from congrFun hsame z, ← hM (F₀ n j z), ← hM (Rc j z), hz j,
      map_add, map_add, add_sub_cancel_left]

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
        ∃ P : Model 4 ≃L[ℝ] Model 4,
          (∀ z, P z = t • L z) ∧
          α = actualAffineCoordinateEquiv c P ∧
          (∀ z, HasFDerivAt α P.toContinuousLinearMap z) ∧
          (∀ a j : Fin 4, (P (e₄ j)).ofLp a = t * (L (e₄ j)).ofLp a) ∧
          (∀ k z, P (integerDeck (ord i) k z) = integerDeck (ord i) k (P z)) ∧
          (∀ z ∈ U, α z ∈ valid i) ∧
          (∀ s, i = .inr s → ∀ z, α z ∈ Z ↔ z ∈ Z) ∧
          (∀ z ∈ U, α z ∈ D ↔ ((∃ a, i = .inl a) ∨ z ∉ Z)) ∧
          α '' (U \ Z) ⊆ D ∧
          (∀ z ∈ U \ Z, ∃ q : P₀, above i (α z) q) ∧
          ∃ r : Fin 4 → Model 4 → V, (∀ j, ContDiffOn ℝ ∞ (r j) Ω) ∧
          let Q := fun k j => (P (e₄ j)).ofLp k
          let Rc := fun j z => ∑ k : Fin 4, Q k j • r k (α z)
          let B := fun j z => φ (matrixRead (Rc j z))
          let der₄ := fun (j : Fin 4) (f : Model 4 → Quaternion ℝ) z => fderiv ℝ f z (e₄ j)
          (∀ j, ContDiffOn ℝ ∞ (Rc j) U ∧ ContDiffOn ℝ ∞ (B j) U ∧
            ∀ z, (B j z).re = 0 ∧ ρ₄ (B j z) = matrixRead (Rc j z)) ∧
          (∀ z ∈ U, ∀ j k,
            der₄ j (B k) z - der₄ k (B j) z + B j z * B k z - B k z * B j z = 0) ∧
          (∀ n, ∃ h : H₁, Phys (x n) h ∧
            (∀ y ∈ Ω, ∀ j, A n j y = r j y + read i h y (fun _ => e₄ j)) ∧
            ∀ᵐ z ∂(volume.restrict U), ∀ j,
              F₀ n j z = Rc j z + read i h (α z) (fun _ => P (e₄ j))) ∧
          (∀ n j z, z ∈ U → (Aq n j z).re = 0) ∧
          let D₁ := fun j n z => Aq n j z - B j z
          (∀ j, StrongReadAt 3 0 (fun n => Aq n j)) ∧
          (∀ j, StrongReadAt 3 0 (D₁ j)) ∧
          (∀ j, StrongReadAt 3 0 (fun n z => σ n • D₁ j n z)) ∧
          (∀ j, TendstoUniformlyOn (fun n z => σ n • D₁ j n z) (fun _ => 0)
            atTop (U ∩ Metric.ball 0 (1 / 4))) := the_actual_scaled_reference_and_its_strong_connection_share_the_physical_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualScaledReferenceAndItsStrongConnectionShareThePhysicalRows
