import KnotHolonomy.ProofExecution20261113.OriginalTheSameChosenAffineChartHasTheActualDensityAndAllRegularReadings
import KnotHolonomy.ProofExecution20261113.OriginalThatVeryFlatReferenceIsSmoothAcrossTheWholeNormalizedRegularAndBranchedBall

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalRowsAndDensityUseOneScaledReferenceAndOneActualReading

universe u

private abbrev Space := Model 4
private abbrev FiberValue := ASDAdjoint.AdjointModel
private abbrev unitVector := S4StereographicMetric.basis

private theorem expandVector (v : Space) :
    (∑ k : Fin 4, v.ofLp k • unitVector k) = v := by
  have h := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h
  exact h

private theorem readVector (f : Space [×1]→L[ℝ] FiberValue) (v : Space) :
    f (fun _ => v) = ∑ k : Fin 4, v.ofLp k • f (fun _ => unitVector k) := by
  let curry := continuousMultilinearCurryFin1 ℝ Space FiberValue
  let g := curry f
  have eval (x : Space) : f (fun _ => x) = g x := by
    calc
      f (fun _ => x) = curry.symm (curry f) (fun _ => x) := by
        rw [LinearIsometryEquiv.symm_apply_apply]
      _ = g x := rfl
  calc
    f (fun _ => v) = g v := eval v
    _ = g (∑ k : Fin 4, v.ofLp k • unitVector k) := congrArg g (expandVector v).symm
    _ = ∑ k : Fin 4, v.ofLp k • g (unitVector k) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun _ _ => map_smul g _ _
    _ = _ := by
      exact Finset.sum_congr rfl fun k _ => congrArg (v.ofLp k • ·) (eval _).symm

private theorem splitRow
    (v w : Space) (t : ℝ) (hvw : ∀ k : Fin 4, v.ofLp k = t * w.ofLp k)
    (a r : Fin 4 → FiberValue) (f : Space [×1]→L[ℝ] FiberValue)
    (ha : ∀ k, a k = r k + f (fun _ => unitVector k)) :
    t • (∑ k : Fin 4, w.ofLp k • a k) =
      (∑ k : Fin 4, v.ofLp k • r k) + f (fun _ => v) := by
  calc
    _ = ∑ k : Fin 4, v.ofLp k • a k := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [hvw, mul_smul]
    _ = ∑ k : Fin 4,
        (v.ofLp k • r k + v.ofLp k • f (fun _ => unitVector k)) := by
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [ha, smul_add]
    _ = _ := by rw [Finset.sum_add_distrib, readVector f v]

private theorem scaledRows
    (U Ω : Set Space) (hopen : IsOpen U) (α : Space ≃ₜ Space) (hU : α '' U ⊆ Ω)
    (P L : Space ≃L[ℝ] Space) (t : ℝ)
    (hentries : ∀ a j : Fin 4,
      (P (unitVector j)).ofLp a = t * (L (unitVector j)).ofLp a)
    (A r F : Fin 4 → Space → FiberValue)
    (f : Space → Space [×1]→L[ℝ] FiberValue)
    (ha : ∀ y ∈ Ω, ∀ k, A k y = r k y + f y (fun _ => unitVector k))
    (hF : ∀ᵐ z ∂(volume.restrict U), ∀ j,
      F j z = t • ∑ k : Fin 4, (L (unitVector j)).ofLp k • A k (α z)) :
    ∀ᵐ z ∂(volume.restrict U), ∀ j,
      F j z = (∑ k : Fin 4, (P (unitVector j)).ofLp k • r k (α z)) +
        f (α z) (fun _ => P (unitVector j)) := by
  filter_upwards [hF, ae_restrict_mem hopen.measurableSet] with z hz hzin
  intro j
  have hy : α z ∈ Ω := hU ⟨z, hzin, rfl⟩
  exact (hz j).trans (splitRow (P (unitVector j)) (L (unitVector j)) t
    (fun k => hentries k j) (fun k => A k (α z)) (fun k => r k (α z))
    (f (α z)) (ha (α z) hy))

theorem the_same_physical_rows_and_density_use_one_scaled_reference_and_one_actual_reading :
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
        let W : Set P₀ := Sum.elim
          (fun a : P₀ => (X a).source ∩ ((X a) ⁻¹' Ω))
          (fun s => {p : P₀ | p.val ∈ (charts s).chart.chart.target ∧
            dist ((charts s).chart.chart.symm p.val) c < R}) i
        let D := Sum.elim (fun a : P₀ => (X a).target)
          (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) i
        let d := Sum.elim (fun a : P₀ => AdjointCoordinateDensity.density G S.metricData.metric a)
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
        AEMeasurable d (volume.restrict Ω) ∧
        (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, 0 ≤ d y) ∧
        ContinuousOn d (Metric.closedBall c (R / 2)) ∧
        (∀ y ∈ Metric.closedBall c (R / 2), 0 < d y) ∧
        MeasurableSet W ∧ (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, y ∈ D) ∧
        ∃ q₀ q : Model 4 → P₀,
          (Sum.elim (fun a : P₀ => q₀ = (X a).symm)
            (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
              q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z) i) ∧
          Set.EqOn q q₀ D ∧ Measurable q ∧
          Measure.map q ((volume.restrict Ω).withDensity (fun z => ENNReal.ofReal (d z))) =
            S.measure.restrict W ∧
          (∀ z ∈ U \ Z, above i (α z) (q (α z)) ∧
            ∀ q', above i (α z) q' → q (α z) = q') ∧
          ∃ (Γ : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
              (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (hfin : Fintype Γ),
            letI : Fintype Γ := hfin
            let O := fun γ : Γ => γ.val.1.toHomeomorph
            (∀ δ γ : Γ, ∀ y : Model 4, O δ (O γ y) = O (δ * γ) y) ∧
            (∀ δ, MeasurePreserving (O δ) volume volume) ∧
            (∀ δ, O δ '' Ω = Ω) ∧
            (∀ δ, MapsTo (O δ) D D) ∧
            (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z) ∧
            let D₁ := fun z : Model 4 => ∑ δ : Γ, d ((O δ).symm (α z))
            let ρ := fun z => D₁ z / D₁ 0
            (∀ δ, ContDiffOn ℝ ∞ (fun z => d ((O δ).symm (α z))) U) ∧
            0 < D₁ 0 ∧ ρ 0 = 1 ∧ ContDiffOn ℝ ∞ ρ U ∧ (∀ z ∈ U, 0 < ρ z) ∧
            ∀ V ⊆ U \ Z, ∀ χ : Model 4 → ℝ × Model 3,
            let κ := fun (δ : Γ) (z : Model 4) => α.symm (O δ (α z))
            (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ q (α x) = q (α y)) →
            (∀ δ, ContDiff ℝ 1 (κ δ)) ∧
            (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) ∧
            (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) := by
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
  obtain ⟨P, hP, heq, hder, hentries, hcomm, hinside, haxis, hreg, himage, hpoint, hdensity⟩ :=
    the_same_chosen_affine_chart_has_the_actual_density_and_all_regular_readings
      S hG hν i R hR hvalid hc L t ht α ha hd U hzero hU
  obtain ⟨_, _, r, hsmooth, _, hphys, href⟩ :=
    that_very_flat_reference_is_smooth_across_the_whole_normalized_regular_and_branched_ball
      S hG hFlat (Nat.zero_lt_of_lt hν) x i R A hrows
  refine ⟨P, hP, heq, hder, hentries, hcomm, hinside, haxis, hreg, himage, hpoint,
    r, hsmooth, ?_⟩
  intro Q Rc B der₄
  have hsame : (fun z => c + P z) = ⇑α := by
    exact congrArg (fun β : Model 4 ≃ₜ Model 4 => ⇑β) heq.symm
  have hwindow : (fun z => c + P z) '' U ⊆ Ω := by
    rw [hsame]
    exact hU
  have hend' : ∀ z ∈ U, ∀ q : P₀, above i (c + P z) q →
      ∃ (side : Bool) (p : UnitS3 × Completion.PositiveTime),
        1 < p.2.val ∧ ASDGeometry.openEndMap (d := disk) side p = q.val := by
    intro z hz q hq
    rw [show c + P z = α z from congrFun hsame z] at hq
    exact hend z hz q hq
  have hread := href U hopen P hwindow hend' ρ₄ φ hρ₄ hφ
  refine ⟨?_, ?_, ?_, hdensity⟩
  · subst α
    exact hread.1
  · subst α
    exact hread.2
  · intro n
    obtain ⟨h, hh, ha₀⟩ := hphys n
    refine ⟨h, hh, ha₀, ?_⟩
    exact scaledRows U Ω hopen α hU P L t hentries (A n) r (F₀ n) (read i h) ha₀ (hF₀ n)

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
        let W : Set P₀ := Sum.elim
          (fun a : P₀ => (X a).source ∩ ((X a) ⁻¹' Ω))
          (fun s => {p : P₀ | p.val ∈ (charts s).chart.chart.target ∧
            dist ((charts s).chart.chart.symm p.val) c < R}) i
        let D := Sum.elim (fun a : P₀ => (X a).target)
          (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) i
        let d := Sum.elim (fun a : P₀ => AdjointCoordinateDensity.density G S.metricData.metric a)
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
        AEMeasurable d (volume.restrict Ω) ∧
        (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, 0 ≤ d y) ∧
        ContinuousOn d (Metric.closedBall c (R / 2)) ∧
        (∀ y ∈ Metric.closedBall c (R / 2), 0 < d y) ∧
        MeasurableSet W ∧ (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, y ∈ D) ∧
        ∃ q₀ q : Model 4 → P₀,
          (Sum.elim (fun a : P₀ => q₀ = (X a).symm)
            (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
              q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z) i) ∧
          Set.EqOn q q₀ D ∧ Measurable q ∧
          Measure.map q ((volume.restrict Ω).withDensity (fun z => ENNReal.ofReal (d z))) =
            S.measure.restrict W ∧
          (∀ z ∈ U \ Z, above i (α z) (q (α z)) ∧
            ∀ q', above i (α z) q' → q (α z) = q') ∧
          ∃ (Γ : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
              (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (hfin : Fintype Γ),
            letI : Fintype Γ := hfin
            let O := fun γ : Γ => γ.val.1.toHomeomorph
            (∀ δ γ : Γ, ∀ y : Model 4, O δ (O γ y) = O (δ * γ) y) ∧
            (∀ δ, MeasurePreserving (O δ) volume volume) ∧
            (∀ δ, O δ '' Ω = Ω) ∧
            (∀ δ, MapsTo (O δ) D D) ∧
            (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z) ∧
            let D₁ := fun z : Model 4 => ∑ δ : Γ, d ((O δ).symm (α z))
            let ρ := fun z => D₁ z / D₁ 0
            (∀ δ, ContDiffOn ℝ ∞ (fun z => d ((O δ).symm (α z))) U) ∧
            0 < D₁ 0 ∧ ρ 0 = 1 ∧ ContDiffOn ℝ ∞ ρ U ∧ (∀ z ∈ U, 0 < ρ z) ∧
            ∀ V ⊆ U \ Z, ∀ χ : Model 4 → ℝ × Model 3,
            let κ := fun (δ : Γ) (z : Model 4) => α.symm (O δ (α z))
            (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ q (α x) = q (α y)) →
            (∀ δ, ContDiff ℝ 1 (κ δ)) ∧
            (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) ∧
            (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) := the_same_physical_rows_and_density_use_one_scaled_reference_and_one_actual_reading.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalRowsAndDensityUseOneScaledReferenceAndOneActualReading
