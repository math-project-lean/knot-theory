import KnotHolonomy.ProofExecution20261113.OriginalFinitePhysicalChartsHaveTheSameWeakAndUniformGaugeComparisons
import KnotHolonomy.ProofExecution20261113.OriginalActualChartPairsReadOneComparisonAndOneClassicalProductOnAllLifts

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (V Ball ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace traceNormal metricDelta)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd matrixRead)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalWeakCurvatureKeepsItsActualWeightedEnergy (actualWeakBallCurvatureEnergy)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)

open OriginalMovedRescalingCombinesItsActualMetricAndForcing (nativeChristoffel)

open KnotHolonomy.ProofExecution20261113.OriginalGoodBallCoulombHasItsSameHolderFields
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (fieldColor derivativeColor)
open OriginalPhysicalCoulombHasItsSameLocalW16 (lebesgueWeakJet)
open OriginalCoulombGaugeSuppliesItsActualLocalW16 (Graph6)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeObservedEnergyDensity)
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 1400000
set_option maxHeartbeats 36000000
open OriginalOrdinaryAndCenteredCoverGaugesReadOneActualPhysicalSequence
open OriginalNormalizedPhysicalGaugesFitEveryPrescribedOpenNeighborhood
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy hiding V
open B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open scoped Matrix Matrix.Norms.Elementwise MatrixOrder
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 7500000
set_option backward.isDefEq.respectTransparency false
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.Dots.Development.ManifoldConnections
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows.MeasureSupport
open KnotHolonomy.Dots.Development.SingularAnalysis
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 38000000
open OriginalOrdinaryAndAxisGaugesFitAllTheActualPrescribedNeighborhoods OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint OriginalCountableCoreCoverHasItsCompactNormalizedOverlapFibers OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives OriginalChosenPhysicalWindowsAdmitOneFurtherLimitOnEveryCountableSubcover
open scoped BoundedContinuousFunction
open scoped Classical Pointwise
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
private abbrev relativeOperatorSpace : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] relativeOperatorSpace
open OriginalWeakCurvatureYieldsOneCountableCoverWithItsActualGaugesAndAllLiftedSubcores OriginalCountablePhysicalCentersSupplyAllActualCompactTransitionsAndTheirSimultaneousCocycle
set_option maxRecDepth 26000
set_option maxHeartbeats 54000000
open OriginalOnePhysicalCoverControlsTheActualLocalSamplesAndEveryBufferedTransition OriginalCompactChartFamiliesShareFinitelyManyGenuineBufferedLifts OriginalFiniteTransitionsCompareTheActualGaugePairsInTheirOwnFrames
open OriginalFinitePhysicalChartsHaveTheSameWeakAndUniformGaugeComparisons
open OriginalActualChartPairsReadOneComparisonAndOneClassicalProductOnAllLifts
set_option maxHeartbeats 68000000
set_option maxRecDepth 32000
def KnotHolonomy.ProofExecution20261113.OriginalCompactPhysicalPairsAdmitOneClassicalComparisonInEitherPermittedTargetLift.SameClassicalCoreComparisons.{u, v}
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    {J₀ : Type v} (ζ : J₀ → ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
    (α : J₀ → E4 ≃ₜ E4) (U₁ : J₀ → ℕ → E4 → SU2)
    (ψ : ℕ → ℕ) (Ubase : J₀ → Set (Completion.Ambient disk)) : Prop :=
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let readFrame := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
      let B₂ := Metric.ball (0 : E4) (1 / 8 : ℝ)
      let obs := fun i (γ : ASDAdjoint.Section E) z => readFrame (ζ i) γ (α i z)
      let orient := fun i j => ∀ a : P, ζ i = .inl a → ∃ b : P, ζ j = .inl b
      let q₀ := fun i => proj (ζ i) ∘ α i
      let Z := fun i j => B₂ ∩ q₀ i ⁻¹' (closure (Ubase i) ∩ closure (Ubase j))
      let U := fun i => U₁ i ∘ ψ
      let e := S4StereographicMetric.basis
      let Reads := fun i j m n (z : E4) (g : SU2) =>
        ∀ y ∈ B₂, q₀ j y = q₀ i z →
        ∀ (σ : V ≃ₗᵢ[ℝ] V) (T₂ : Matrix2 →L[ℝ] Matrix2) (Φ : SU2 → SU2),
          (∀ γ, obs i γ z = σ (obs j γ y)) →
          (∀ v, T₂ (matrixRead v) = matrixRead (σ v)) →
          (∀ u : SU2, T₂ (u : Matrix2) = (Φ u : Matrix2)) →
          (∀ M N, T₂ (M * N) = T₂ M * T₂ N) →
          (g : Matrix2) = T₂ (star (U j m y : Matrix2) * (U j n y : Matrix2))
      ∀ (S₀ : Finset J₀) (ε : ℝ), 0 < ε →
        ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        ∀ i ∈ S₀, ∀ j ∈ S₀, orient i j →
          ∃ (G₀ : E4 → SU2) (H : E4 → Matrix2),
            (∀ z ∈ Z i j, ContDiffAt ℝ 1 H z ∧ ‖H z - 1‖ < ε ∧
              ∀ k, ‖fderiv ℝ H z (e k)‖ < ε) ∧
            ∀ᵐ z ∂(volume : Measure E4).restrict (Z i j),
              (∀ g, Reads i j m n z g ↔ g = G₀ z) ∧
              H z = (U i m z : Matrix2) * (G₀ z : Matrix2) * star (U i n z : Matrix2)

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactPhysicalPairsAdmitOneClassicalComparisonInEitherPermittedTargetLift

universe u v

private theorem inverse_matrix_in_source_frame (g : SU2) :
    ((g⁻¹ : SU2) : Matrix2) = star (g : Matrix2) := by
  have hl : ((g⁻¹ : SU2) : Matrix2) * (g : Matrix2) = 1 := by
    change ((g⁻¹ * g : SU2) : Matrix2) = 1
    exact congrArg (fun u : SU2 => (u : Matrix2)) (inv_mul_cancel g)
  have hr : (g : Matrix2) * star (g : Matrix2) = 1 :=
    Unitary.mul_star_self_of_mem g.property.1
  exact left_inv_eq_right_inv hl hr

private theorem pair_interiors_cover_the_core
    {I₁ J₀ : Type v} (src dst : I₁ → J₀) (K : I₁ → Set E4)
    (E₀ : Finset I₁) (i j : J₀) (Z : Set E4)
    (h : ∀ z ∈ Z, ∃ e ∈ E₀, src e = i ∧ dst e = j ∧ z ∈ interior (K e)) :
    Z ⊆ ⋃ e : {e : I₁ // e ∈ E₀ ∧ src e = i ∧ dst e = j}, interior (K e.val) := by
  intro z hz
  obtain ⟨e, he, hs, ht, hzK⟩ := h z hz
  exact Set.mem_iUnion.mpr ⟨⟨e, he, hs, ht⟩, hzK⟩

private theorem read_the_four_derivatives_on_the_core
    {ι : Type v} (K : ι → Set E4)
    (w : ∀ i, ↥(K i) → Matrix2) (a : ∀ i, Fin 4 → ↥(K i) → Matrix2)
    (Z : Set E4) (ε : ℝ) (H : E4 → Matrix2)
    (hcover : Z ⊆ ⋃ i, interior (K i))
    (hH : ContDiffOn ℝ 1 H (⋃ i, interior (K i)))
    (hread : ∀ i x, ∀ hx : x ∈ interior (K i),
      H x = w i ⟨x, interior_subset hx⟩ ∧
      ∀ k, fderiv ℝ H x (S4StereographicMetric.basis k) =
        a i k ⟨x, interior_subset hx⟩)
    (hbound : ∀ i, ∀ x : ↥(K i), x.val ∈ interior (K i) →
      ‖w i x - 1‖ < ε ∧ ∀ k, ‖a i k x‖ < ε) :
    ∀ z ∈ Z, ContDiffAt ℝ 1 H z ∧ ‖H z - 1‖ < ε ∧
      ∀ k, ‖fderiv ℝ H z (S4StereographicMetric.basis k)‖ < ε := by
  have hopen : IsOpen (⋃ i, interior (K i)) :=
    isOpen_iUnion (fun _ => isOpen_interior)
  intro z hz
  have hmem := hcover hz
  have hreg : ContDiffAt ℝ 1 H z :=
    hH.contDiffAt (hopen.mem_nhds hmem)
  obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp hmem
  obtain ⟨hvalue, hfirst⟩ := hread i z hzi
  obtain ⟨hsmall, hsmallFirst⟩ :=
    hbound i ⟨z, interior_subset hzi⟩ hzi
  refine ⟨hreg, ?_, ?_⟩
  · rw [hvalue]
    exact hsmall
  · intro k
    rw [hfirst k]
    exact hsmallFirst k

private theorem unique_reading_restricts_to_the_core
    (Z W : Set E4) (hsub : Z ⊆ W)
    (Reads : E4 → SU2 → Prop) (G₀ : E4 → SU2) (H : E4 → Matrix2)
    (left right : E4 → SU2)
    (h : ∀ᵐ z ∂(volume : Measure E4).restrict W,
      (∀ g, Reads z g ↔ g = G₀ z) ∧
      H z = (left z : Matrix2) * (G₀ z : Matrix2) * (((right z)⁻¹ : SU2) : Matrix2)) :
    ∀ᵐ z ∂(volume : Measure E4).restrict Z,
      (∀ g, Reads z g ↔ g = G₀ z) ∧
      H z = (left z : Matrix2) * (G₀ z : Matrix2) * star (right z : Matrix2) := by
  have hcore := ae_restrict_of_ae_restrict_of_subset hsub h
  filter_upwards [hcore] with z hz
  refine ⟨hz.1, ?_⟩
  rw [← inverse_matrix_in_source_frame]
  exact hz.2

theorem on_the_same_subsequence_all_finite_cores_have_one_classical_comparison_reading_every_actual_target_lift :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    {J₀ : Type v} (ζ : J₀ → ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
    (A : J₀ → ℕ → Fin 4 → E4 → V)
    (M : J₀ → E4 ≃L[ℝ] E4) (t : J₀ → ℝ) (α : J₀ → E4 ≃ₜ E4)
    (a₁ : J₀ → ℕ → Fin 4 → E4 → V) (U₁ : J₀ → ℕ → E4 → SU2)
    (φ : ℕ → ℕ) (Ubase : J₀ → Set (Completion.Ambient disk)),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let ord := fun i : I => Sum.elim (fun _ => 1) (fun _ => ν) i
    let ell := fun i : I => Sum.elim (fun _ => 0) (fun s => (C s).ell) i
    0 < ν → S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (R : J₀ → ℝ),
    (∀ j,
      let i := ζ j
      SameOriginalChartRows S x i (R j) (A j) ∧
      0 < t j ∧ (∀ z, α j z = M j ((M j).symm (ctr i) + t j • z)) ∧
      α j '' ClosedBall ⊆ Metric.ball (ctr i) (R j) ∧
      (∀ (k : ℤ) z, α j (integerDeck (ord i) k z) =
        ctr i + integerDeck (ord i) k (α j z - ctr i)) ∧
      ∀ n (k : ℤ), (fun z => U₁ j n (integerDeck (ord i) k z)) =ᵐ[μ]
        fun z => integerLift (ord i) (ell i) k * U₁ j n z * (integerLift (ord i) (ell i) k)⁻¹) →
    SameCompactFrameComparisons S ζ A M t α a₁ U₁ φ Ubase →
    ∀ s : ℕ → ℕ, StrictMono s →
      ∃ r : ℕ → ℕ, StrictMono r ∧ StrictMono (φ ∘ s ∘ r) ∧
        SameClassicalCoreComparisons S ζ α U₁ (φ ∘ s ∘ r) Ubase := by
  intro Knot disk ν omega S J₀ ζ A M t α a₁ U₁ φ Ubase G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro P
  letI : MeasurableSpace P := borel _
  intro I C χ ctr ord ell hν hG x R hcharts hcompact s hs

  -- Keep all edges until after the simultaneous selection and the choice
  -- of the finite family. In particular neither r nor L depends on i,j.
  refine Exists.elim hcompact (fun Λ atlas => ?_)
  let I₁ := ↥Λ
  let src := fun i : I₁ => i.val.1.1
  let dst := fun i : I₁ => i.val.1.2
  let F := fun i : I₁ => i.val.2.1.1
  let τ := fun i : I₁ => i.val.2.1.2.1
  let b₀ := fun i : I₁ => i.val.2.1.2.2
  let O := fun i : I₁ => Metric.ball i.val.2.2.1 (2 * i.val.2.2.2)
  let K := fun i : I₁ => Metric.closedBall i.val.2.2.1 i.val.2.2.2
  letI : Countable ↥Λ := atlas.1.to_subtype
  have hOriented := atlas.2.1
  have finiteAndFrames := atlas.2.2.2.2
  have hObs := finiteAndFrames.2.1
  have hGeom := finiteAndFrames.2.2.1
  have frameRows := finiteAndFrames.2.2.2
  refine Exists.elim frameRows.2.2.2 (fun hKO fields => ?_)
  refine Exists.elim fields (fun u₀ dstFields => ?_)
  refine Exists.elim dstFields (fun v₀ srcLimits => ?_)
  refine Exists.elim srcLimits (fun p dstLimits => ?_)
  refine Exists.elim dstLimits (fun q values => ?_)
  refine Exists.elim values.2.2.2.2 (fun T₁ lifts => ?_)
  refine Exists.elim lifts (fun Ψ gauged => ?_)
  have hTransport := gauged.1
  refine Exists.elim (gauged.2.2 s hs) (fun r limits => ?_)
  refine Exists.elim limits (fun L selected => ?_)
  have hProducts := selected.2.2.2.1
  have hFinite := selected.2.2.2.2.1
  refine ⟨r, selected.1, selected.2.1, ?_⟩
  unfold SameClassicalCoreComparisons
  intro G'
  let := G'.ambientT2
  let := G'.ambientCharts
  let := G'.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P'
  letI : MeasurableSpace P' := borel _
  intro I' C' χ' T proj readFrame B₂ obs orient q₀ Z U e Reads
  intro S₀ ε hε
  obtain ⟨E₀, hends, hcover, hlate⟩ := hFinite S₀
  obtain ⟨N, hN⟩ := hlate ε hε
  refine ⟨N, ?_⟩
  intro m hm n hn i hi j hj hij

  -- The index remembers both ends, as well as the membership needed
  -- to apply the common cutoff. An empty core needs no distinguished edge.
  let ι := {d : I₁ // d ∈ E₀ ∧ src d = i ∧ dst d = j}
  let O' := fun d : ι => O d.val
  let K' := fun d : ι => K d.val
  let F' := fun d : ι => F d.val
  let τ' := fun d : ι => τ d.val
  let T' := fun d : ι => T₁ d.val
  let Ψ' := fun d : ι => Ψ d.val
  let W := ⋃ d : ι, interior (K' d)
  have hsub : Z i j ⊆ W := by
    apply pair_interiors_cover_the_core src dst K E₀ i j (Z i j)
    intro z hz
    obtain ⟨d, hd, hdsrc, hddst, hzd, _, _⟩ :=
      hcover i hi j hj hij z hz.1 hz.2
    exact ⟨d, hd, hdsrc, hddst, hzd⟩

  -- Use the original pair product and its original weak rows. The two
  -- representatives below are literally the restrictions coming from L.
  let A' := fun d : I₁ => a₁ (src d) ∘ φ
  let B' := fun d : I₁ => a₁ (dst d) ∘ φ
  let coeff := fun (d : I₁) (k l : Fin 4) (z : E4) =>
    (fderiv ℝ (fun y => F d y) z (e k)).ofLp l
  let y := fun (d : I₁) (l : ℕ) (k : Fin 4) (z : E4) =>
    τ d z (∑ c : Fin 4, coeff d k c z • B' d l c (F d z)) + b₀ d k z
  let h := fun (d : I₁) (l : ℕ) =>
    overlapGaugeValue (U₁ (src d) (φ l))
      (fun z => Ψ d z (U₁ (dst d) (φ l) (F d z)))
  let D := fun (d : I₁) (l : ℕ) =>
    overlapRelativeRow (h d l) (A' d l) (y d l)
  let h₂ := fun d => h d ∘ s ∘ r
  let D₂ := fun d => D d ∘ s ∘ r
  let f := fun (d : ι) (z : E4) =>
    h₂ d.val m z * star (h₂ d.val n z)
  let deriv := fun (d : ι) (k : Fin 4) (z : E4) =>
    D₂ d.val m k z * star (h₂ d.val n z) +
      h₂ d.val m z * star (D₂ d.val n k z)
  let w := fun (d : ι) (z : ↥(K' d)) =>
    (L d.val).rep m z * star ((L d.val).rep n z)
  let a := fun (d : ι) (k : Fin 4) (z : ↥(K' d)) =>
    (L d.val).firstRep m k z * star ((L d.val).rep n z) +
      (L d.val).rep m z * star ((L d.val).firstRep n k z)
  let left := U i m
  let right := U i n
  let quotient := fun y => star (U j m y : Matrix2) * (U j n y : Matrix2)

  have hquotient (d : ι) (z : E4) (hz : z ∈ O' d) :
      f d z = (left z : Matrix2) * T' d z (quotient (F' d z)) *
        (((right z)⁻¹ : SU2) : Matrix2) := by
    have hp : f d z =
        (U (src d.val) m z : Matrix2) *
          T' d z (star (U (dst d.val) m (F' d z) : Matrix2) *
            (U (dst d.val) n (F' d z) : Matrix2)) *
          star (U (src d.val) n z : Matrix2) :=
      (hProducts d.val m n).1 z hz
    rw [d.property.2.1, d.property.2.2] at hp
    rw [inverse_matrix_in_source_frame]
    exact hp
  have hpoint (d : ι) (z : E4) (hz : z ∈ O' d) :
      q₀ i z = q₀ j (F' d z) := by
    have hsource : z ∈ (F' d).source :=
      ((hGeom d.val).2.2.2.1 (subset_closure hz)).2
    have hp : q₀ (src d.val) z = q₀ (dst d.val) (F' d z) :=
      (hOriented d.val).2.2 z hsource
    rw [d.property.2.1, d.property.2.2] at hp
    exact hp
  have hframe (d : ι) (z : E4) (hz : z ∈ O' d) :
      ∀ γ, obs i γ z = τ' d z (obs j γ (F' d z)) := by
    intro γ
    have hp : obs (src d.val) γ z =
        τ' d z (obs (dst d.val) γ (F' d z)) :=
      hObs d.val z hz γ
    rw [d.property.2.1, d.property.2.2] at hp
    exact hp

  -- The target gauge has already been composed with the whole chosen
  -- subsequence. Its deck law is inherited at the corresponding indices.
  obtain ⟨hrows, ht, hα, himage, hnorm, hdeck⟩ := hcharts j
  have hglue :=
    all_buffered_changes_between_the_same_actual_frames_read_one_unitary_quotient_and_one_differentiable_product
      S hν hG x (ζ j) (R j) (A j) (M j) (t j) (α j) (U j)
      hrows ht hα himage hnorm
      (fun l k => hdeck (φ (s (r l))) k)
      O' K' F' (q₀ i) (obs i) τ' T' Ψ' m n
      left (fun z => (right z)⁻¹) f deriv w a
      (fun d => by
        obtain ⟨hF, hI, hO, hsource, htarget, _⟩ := hGeom d.val
        have hT := hTransport d.val
        exact ⟨hF, hI, hO, hsource, htarget, hframe d,
          hT.2.1, hT.2.2, hquotient d⟩)
      hpoint
      (fun d => hKO d.val)
      (fun d => (hProducts d.val m n).2)
  obtain ⟨G₀, H, hH, hread, _, hae, _⟩ := hglue
  refine ⟨G₀, H, ?_, ?_⟩
  · apply read_the_four_derivatives_on_the_core K' w a (Z i j) ε H hsub hH hread
    intro d z hz
    exact hN m hm n hn d.val d.property.1 z hz
  · exact unique_reading_restricts_to_the_core (Z i j) W hsub
      (Reads i j m n) G₀ H left right hae

end KnotHolonomy.ProofExecution20261113.OriginalCompactPhysicalPairsAdmitOneClassicalComparisonInEitherPermittedTargetLift
