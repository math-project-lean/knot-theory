import KnotHolonomy.ProofExecution20261113.OriginalTheSameSinglePhysicalCenterHasItsChosenSignAndAllTheActualJets

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ σ MetricField)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open Set Filter Function MeasureTheory Manifold Bundle
open Module hiding Flat
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy hiding V
open B2853PhysicalInteriorBudget
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open scoped Matrix Matrix.Norms.Elementwise MatrixOrder
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint (SameFullPhysicalInput)
open OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection (atCover)
open scoped Classical BoundedContinuousFunction
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (C)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets Flat)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (Slots)
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates (FullRead Colors)
set_option maxHeartbeats 1510000000
set_option linter.style.haveILetI false
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet weakJet)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (nativePairRead)
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open KnotHolonomy.ProofExecution20261113.OriginalTheSameSinglePhysicalCenterHasItsChosenSignAndAllTheActualJets

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSingleChosenCenterControlsTheWholeInnerMetricAndAllItsRows

universe u

open private cover_gram_is_metric_gram from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients

private theorem physical_metric_on_valid_set
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm S.bundle)
    (hG : S.GeometryConditions)
    (i : ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
    (R sgn : ℝ) (g : MetricField) (A : ℕ → Fin 4 → E4 → V)
    (D₀ : ℕ → Fin 4 → Fin 4 → E4 → V) :
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let V := ASDAdjoint.AdjointModel
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let U := Sum.elim
      (fun a : ASDGeometry.Complement G =>
        let χ := extChartAt (𝓡 4) a
        let T := trivializationAt V (ASDAdjoint.Fiber E) a
        χ.target ∩ (χ.symm ⁻¹' T.baseSet))
      (fun s => ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart) i
    SameFullPhysicalInput S x F hG i R sgn g A D₀ →
    ContDiffOn ℝ ∞ g U ∧ (∀ z ∈ U, (g z).PosDef) := by
  intro G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro U hInput
  cases i with
  | inl a =>
    obtain ⟨r, sign, gram, ref, u, du, Fref, _, _, _, _, hp, hs, _, _, _, _,
      _, _, hg, _, _⟩ := hInput
    rw [hg]
    refine ⟨?_, fun z _ => hp z⟩
    apply contDiffOn_pi.mpr
    intro j
    apply contDiffOn_pi.mpr
    intro k
    exact (hs j k).mono (fun _ hz => hz.1)
  | inr s =>
    obtain ⟨r, _, _, _, _, sign, rows, derivatives, _, _, _, _, hg, _, _⟩ := hInput
    let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s)
    rw [hg]
    refine ⟨?_, fun z _ => CFCMetricReadout.metricGram_posDef gc z⟩
    apply contDiffOn_pi.mpr
    intro j
    apply contDiffOn_pi.mpr
    intro t
    let e := S4StereographicMetric.basis
    have he : (fun z => CovariantSobolev.metricGram gc z j t) = (fun z => gc.tensor z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (e j))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (e t))) := by
      funext z
      exact (congrArg (fun B : Matrix (Fin 4) (Fin 4) ℝ => B j t)
        (cover_gram_is_metric_gram gc z)).symm
    change ContDiffOn ℝ ∞ (fun z => CovariantSobolev.metricGram gc z j t) U
    rw [he]
    exact (original_cover_metric_pairing_smooth gc (e j) (e t)).contDiffOn

private theorem normalized_pullback
    (g : MetricField) (U : Set E4) (c : E4) (L : E4 ≃L[ℝ] E4) (t : ℝ)
    (α : E4 ≃ₜ E4) (B : Matrix (Fin 4) (Fin 4) ℝ)
    (hg : ContDiffOn ℝ ∞ g U) (hp : ∀ z ∈ U, (g z).PosDef)
    (ha : ∀ z, α z = L (L.symm c + t • z))
    (hU : α '' ClosedBall ⊆ U)
    (hzero : Bᵀ * (g (α 0) * B) = 1) :
    let Q := Metric.closedBall (0 : E4) (1 / 4 : ℝ)
    let H := fun z => Bᵀ * (g (α z) * B)
    ContDiffOn ℝ ∞ H Q ∧ (∀ z ∈ Q, (H z).PosDef) := by
  intro Q H
  have hB : B.det ≠ 0 := by
    have hd := congrArg Matrix.det hzero
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at hd
    intro h
    rw [h, mul_zero, mul_zero] at hd
    exact (zero_ne_one : (0 : ℝ) ≠ 1) hd
  have hQ : Q ⊆ ClosedBall := Metric.closedBall_subset_closedBall (by norm_num)
  have hm : MapsTo α Q U := fun z hz => hU ⟨z, hQ hz, rfl⟩
  have hα : ContDiff ℝ ∞ (fun z => α z) := by
    have he : (fun z => α z) = (fun z => L (L.symm c + t • z)) := funext ha
    rw [he]
    have hscale : ContDiff ℝ ∞ (fun z : E4 => t • z) :=
      (t • ContinuousLinearMap.id ℝ E4).contDiff
    have hlin : ContDiff ℝ ∞ (fun z : E4 => L.symm c + t • z) :=
      contDiff_const.add hscale
    exact L.contDiff.comp hlin
  constructor
  · apply contDiffOn_pi.mpr
    intro j
    apply contDiffOn_pi.mpr
    intro k
    change ContDiffOn ℝ ∞ (fun z => (Bᵀ * (g (α z) * B)) j k) Q
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine ContDiffOn.sum (fun a _ => contDiffOn_const.mul ?_)
    refine ContDiffOn.sum (fun b _ => ?_)
    have hab : ContDiffOn ℝ ∞ (fun z => g z a b) U :=
      contDiffOn_pi.mp (contDiffOn_pi.mp hg a) b
    exact (hab.comp hα.contDiffOn hm).mul contDiffOn_const
  · intro z hz
    simpa only [H, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      (hp (α z) (hm hz)).conjTranspose_mul_mul_same (B := B)
        (Matrix.mulVec_injective_of_det_ne_zero hB)

theorem the_single_chosen_center_controls_the_whole_inner_metric_and_all_its_rows :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let V := ASDAdjoint.AdjointModel
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    let P := ASDGeometry.Complement G
    let μ₀ := S.measure
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    ∀ (hG : S.GeometryConditions), 0 < ν →
    ∀ Ω : Set (Completion.Ambient disk), IsOpen Ω →
      let Ω₀ := {q : P | q.val ∈ Ω}
      ∀ (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm E)
        (f : ℕ → Lp ActualReadVector 2 μ₀) (E₀ : ℝ),
        0 ≤ E₀ → E₀ < 4 * Real.pi^2 →
        (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
        (∀ n, (fun q => f n q) =ᵐ[μ₀] readOriginalFullCurvature S (F n)) →
        (∀ n, ∀ Q ⊆ Ω₀, (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ₀) ≤ E₀) →
        (∀ n, ∀ᵐ q ∂μ₀, q ∈ Ω₀ → readOriginalFullCurvature S (plus (F n)) q = 0) →
        (∀ n, ∀ Q ⊆ Ω₀, (ν : ℝ) * (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ₀) ≤ E₀) →
      let b₀ := stdOrthonormalBasis ℝ V
      let hdim : Module.finrank ℝ V = 3 := by
        change Module.finrank ℝ ASDAdjoint.AdjointModel = 3
        rw [AdjointModelIdentification.modelIdentification.val.toLinearEquiv.finrank_eq]
        rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℂ)).finrank_eq]
        simp [Module.finrank_prod, Complex.finrank_real_complex]
      let b := b₀.reindex (finCongr hdim)
      let I₀ := P ⊕ Completion.Surface disk
      let charts := fun s => S.atlas.charts s
      let χ := fun a : P => extChartAt (𝓡 4) a
      let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
      let ctr := fun i : I₀ => Sum.elim (fun a : P => χ a a)
        (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) i
      let valid := fun i : I₀ => Sum.elim
        (fun a : P => (χ a).target ∩ ((χ a).symm ⁻¹' (T a).baseSet))
        (fun s => ASDGeometry.uniformizingSource G ν (charts s).chart) i
      let ord := fun i : I₀ => Sum.elim (fun _ => 1) (fun _ => ν) i
      let _ell := fun i : I₀ => Sum.elim (fun _ => 0) (fun s => (charts s).ell) i
      let base := fun i : I₀ => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
      let inside := fun (i : I₀) (r : ℝ) => Sum.elim
        (fun a : P => MapsTo (χ a).symm (Metric.closedBall (χ a a) r) Ω₀)
        (fun s : Completion.Surface disk =>
          let ψ := (charts s).chart.chart
          let c := ψ.symm (Completion.surfaceMap disk s)
          ∃ ρ : ℝ, 0 < ρ ∧ ρ < Real.pi ∧ r = ρ / 2 ∧
            Metric.closedBall c ρ ⊆ ASDGeometry.uniformizingSource G ν (charts s).chart ∧
            {p : P | p.val ∈ ψ.target ∧ dist (ψ.symm p.val) c < ρ} ⊆ Ω₀) i
      let above := fun (i : I₀) (z : Model 4) (q : P) =>
        Sum.elim (fun a : P => (χ a).symm z = q)
          (fun s => ∃ hz : z ∈ atCover S s,
            ASDAdjoint.coverPoint ν (charts s).chart ⟨z,hz⟩ = q) i
      let e₄ := S4StereographicMetric.basis
      let _K₀ := Metric.closedBall (0 : E4) (1 / 8 : ℝ)
      let _O := Metric.ball (0 : E4) (1 / 8 : ℝ)
      let Q₀ := Metric.closedBall (0 : E4) (1 / 4 : ℝ)
      let _U₀ := Metric.ball (0 : E4) (1 / 2 : ℝ)
      let _encode := fun Y : Fin 4 → V => (WithLp.toLp 2
        (fun p : Fin 3 × Fin 4 => colorRead b p.1 (Y p.2)) : C)
      ∀ p : Completion.Ambient disk, p ∈ Ω →
      ∃ i : I₀, base i = p ∧
        (∀ a, i = .inr a → ASDGeometry.normalProjection (ctr i) = 0) ∧
        ∃ (R sgn : ℝ) (g : MetricField) (A : ℕ → Fin 4 → E4 → V)
          (D₀ : ℕ → Fin 4 → Fin 4 → E4 → V) (L : E4 ≃L[ℝ] E4) (t : ℝ)
          (α : E4 ≃ₜ E4),
          let K := Metric.closedBall (ctr i) R
          let U := Metric.ball (ctr i) R
          let P₄ : Matrix (Fin 4) (Fin 4) ℝ := fun a j => (L (e₄ j)).ofLp a
          let H := fun z => P₄ᵀ * (g (α z) * P₄)
          let A₀ := fun (n : ℕ) (j : Fin 4) (z : E4) =>
            t • ∑ k : Fin 4, (L (e₄ j)).ofLp k • A n k (α z)
          SameFullPhysicalInput S x F hG i R sgn g A D₀ ∧
          SameOriginalChartRows S x i R A ∧
          0 < R ∧ K ⊆ valid i ∧ inside i R ∧
          0 < t ∧ t < 1 ∧ α 0 = ctr i ∧
          (∀ z, α z = L (L.symm (ctr i) + t • z)) ∧
          α '' ClosedBall ⊆ valid i ∧ α '' ClosedBall ⊆ U ∧
          (∀ z ∈ ClosedBall, ∀ q, above i (α z) q → q ∈ Ω₀) ∧
          (∀ k z, α (integerDeck (ord i) k z) = ctr i + integerDeck (ord i) k (α z - ctr i)) ∧
          (∃ ε : ℝ, |ε| = 1 ∧
            ∃ J : ℕ → Fin 4 → Jet 2, ∀ n,
              (∀ j, weakJet (J n j)) ∧
              (∀ j, (fun z => (J n j).1 z) =ᵐ[μ] A₀ n j) ∧
              ∀ᵐ z ∂μ,
                let K := nativePairRead (curvatureRow (fun j => (J n j).1 z)
                  (fun i j => (J n j).2 i z))
                ∀ p : Fin 6, K p + ε • (∑ q : Fin 6,
                  physicalHodgeCoefficient (H z) p q • K q) = 0) ∧
          H 0 = 1 ∧ ContDiffOn ℝ ∞ H Q₀ ∧
          (∀ z ∈ Q₀, (H z).PosDef) ∧
          ∃ F₀ : ℕ → Fin 4 → E4 → V,
            (∀ n j, ContinuousOn (F₀ n j) Q₀) ∧
            (∀ n, ∀ᵐ z ∂volume.restrict Q₀, ∀ j, F₀ n j z = A₀ n j z) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro P μ₀ plus hG hν Ω hΩ Ω₀ x F f E₀ hE hsmall hx hf hmass hself hweighted
    b₀ hdim b I₀ charts χ T ctr valid ord ell base inside above
    e₄ K₀ O Q₀ U₀ encode p hp
  obtain ⟨i, hi, haxis, R, sgn, g, A, D₀, L, t, α, ρ, vs, Us, r, σ, W, w, hpatch⟩ :=
    the_same_single_physical_center_has_its_chosen_sign_and_all_the_actual_jets
      S hG hν Ω hΩ x F f E₀ hE hsmall hx hf hmass hself hweighted p hp id strictMono_id
  refine ⟨i, hi, haxis, R, sgn, g, A, D₀, L, t, α, ?_⟩
  intro K U P₄ H A₀
  obtain ⟨hinput, hrows, hR, hvalid, hin, ht₀, ht₁, hctr, hα, hvalid', hU, habove,
    _, _, hdeck, _, hsigned, hzero, _, _, _, _, _, _, _, _, _,
    _ref, F₀, _u₀, _J₀, _, hF₀, _⟩ := hpatch
  have hmetric : ContDiffOn ℝ ∞ g (valid i) ∧ (∀ z ∈ valid i, (g z).PosDef) :=
    physical_metric_on_valid_set S x F hG i R sgn g A D₀ hinput
  have hpull : ContDiffOn ℝ ∞ H Q₀ ∧ (∀ z ∈ Q₀, (H z).PosDef) :=
    normalized_pullback g (valid i) (ctr i) L t α P₄ hmetric.1 hmetric.2 hα hvalid' hzero
  exact ⟨hinput, hrows, hR, hvalid, hin, ht₀, ht₁, hctr, hα, hvalid', hU, habove,
    hdeck, hsigned, hzero, hpull.1, hpull.2, F₀, fun n => (hF₀ n).1, fun n => (hF₀ n).2.1⟩

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let V := ASDAdjoint.AdjointModel
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    let P := ASDGeometry.Complement G
    let μ₀ := S.measure
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    ∀ (hG : S.GeometryConditions), 0 < ν →
    ∀ Ω : Set (Completion.Ambient disk), IsOpen Ω →
      let Ω₀ := {q : P | q.val ∈ Ω}
      ∀ (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm E)
        (f : ℕ → Lp ActualReadVector 2 μ₀) (E₀ : ℝ),
        0 ≤ E₀ → E₀ < 4 * Real.pi^2 →
        (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
        (∀ n, (fun q => f n q) =ᵐ[μ₀] readOriginalFullCurvature S (F n)) →
        (∀ n, ∀ Q ⊆ Ω₀, (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ₀) ≤ E₀) →
        (∀ n, ∀ᵐ q ∂μ₀, q ∈ Ω₀ → readOriginalFullCurvature S (plus (F n)) q = 0) →
        (∀ n, ∀ Q ⊆ Ω₀, (ν : ℝ) * (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ₀) ≤ E₀) →
      let b₀ := stdOrthonormalBasis ℝ V
      let hdim : Module.finrank ℝ V = 3 := by
        change Module.finrank ℝ ASDAdjoint.AdjointModel = 3
        rw [AdjointModelIdentification.modelIdentification.val.toLinearEquiv.finrank_eq]
        rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℂ)).finrank_eq]
        simp [Module.finrank_prod, Complex.finrank_real_complex]
      let b := b₀.reindex (finCongr hdim)
      let I₀ := P ⊕ Completion.Surface disk
      let charts := fun s => S.atlas.charts s
      let χ := fun a : P => extChartAt (𝓡 4) a
      let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
      let ctr := fun i : I₀ => Sum.elim (fun a : P => χ a a)
        (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) i
      let valid := fun i : I₀ => Sum.elim
        (fun a : P => (χ a).target ∩ ((χ a).symm ⁻¹' (T a).baseSet))
        (fun s => ASDGeometry.uniformizingSource G ν (charts s).chart) i
      let ord := fun i : I₀ => Sum.elim (fun _ => 1) (fun _ => ν) i
      let _ell := fun i : I₀ => Sum.elim (fun _ => 0) (fun s => (charts s).ell) i
      let base := fun i : I₀ => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
      let inside := fun (i : I₀) (r : ℝ) => Sum.elim
        (fun a : P => MapsTo (χ a).symm (Metric.closedBall (χ a a) r) Ω₀)
        (fun s : Completion.Surface disk =>
          let ψ := (charts s).chart.chart
          let c := ψ.symm (Completion.surfaceMap disk s)
          ∃ ρ : ℝ, 0 < ρ ∧ ρ < Real.pi ∧ r = ρ / 2 ∧
            Metric.closedBall c ρ ⊆ ASDGeometry.uniformizingSource G ν (charts s).chart ∧
            {p : P | p.val ∈ ψ.target ∧ dist (ψ.symm p.val) c < ρ} ⊆ Ω₀) i
      let above := fun (i : I₀) (z : Model 4) (q : P) =>
        Sum.elim (fun a : P => (χ a).symm z = q)
          (fun s => ∃ hz : z ∈ atCover S s,
            ASDAdjoint.coverPoint ν (charts s).chart ⟨z,hz⟩ = q) i
      let e₄ := S4StereographicMetric.basis
      let _K₀ := Metric.closedBall (0 : E4) (1 / 8 : ℝ)
      let _O := Metric.ball (0 : E4) (1 / 8 : ℝ)
      let Q₀ := Metric.closedBall (0 : E4) (1 / 4 : ℝ)
      let _U₀ := Metric.ball (0 : E4) (1 / 2 : ℝ)
      let _encode := fun Y : Fin 4 → V => (WithLp.toLp 2
        (fun p : Fin 3 × Fin 4 => colorRead b p.1 (Y p.2)) : C)
      ∀ p : Completion.Ambient disk, p ∈ Ω →
      ∃ i : I₀, base i = p ∧
        (∀ a, i = .inr a → ASDGeometry.normalProjection (ctr i) = 0) ∧
        ∃ (R sgn : ℝ) (g : MetricField) (A : ℕ → Fin 4 → E4 → V)
          (D₀ : ℕ → Fin 4 → Fin 4 → E4 → V) (L : E4 ≃L[ℝ] E4) (t : ℝ)
          (α : E4 ≃ₜ E4),
          let K := Metric.closedBall (ctr i) R
          let U := Metric.ball (ctr i) R
          let P₄ : Matrix (Fin 4) (Fin 4) ℝ := fun a j => (L (e₄ j)).ofLp a
          let H := fun z => P₄ᵀ * (g (α z) * P₄)
          let A₀ := fun (n : ℕ) (j : Fin 4) (z : E4) =>
            t • ∑ k : Fin 4, (L (e₄ j)).ofLp k • A n k (α z)
          SameFullPhysicalInput S x F hG i R sgn g A D₀ ∧
          SameOriginalChartRows S x i R A ∧
          0 < R ∧ K ⊆ valid i ∧ inside i R ∧
          0 < t ∧ t < 1 ∧ α 0 = ctr i ∧
          (∀ z, α z = L (L.symm (ctr i) + t • z)) ∧
          α '' ClosedBall ⊆ valid i ∧ α '' ClosedBall ⊆ U ∧
          (∀ z ∈ ClosedBall, ∀ q, above i (α z) q → q ∈ Ω₀) ∧
          (∀ k z, α (integerDeck (ord i) k z) = ctr i + integerDeck (ord i) k (α z - ctr i)) ∧
          (∃ ε : ℝ, |ε| = 1 ∧
            ∃ J : ℕ → Fin 4 → Jet 2, ∀ n,
              (∀ j, weakJet (J n j)) ∧
              (∀ j, (fun z => (J n j).1 z) =ᵐ[μ] A₀ n j) ∧
              ∀ᵐ z ∂μ,
                let K := nativePairRead (curvatureRow (fun j => (J n j).1 z)
                  (fun i j => (J n j).2 i z))
                ∀ p : Fin 6, K p + ε • (∑ q : Fin 6,
                  physicalHodgeCoefficient (H z) p q • K q) = 0) ∧
          H 0 = 1 ∧ ContDiffOn ℝ ∞ H Q₀ ∧
          (∀ z ∈ Q₀, (H z).PosDef) ∧
          ∃ F₀ : ℕ → Fin 4 → E4 → V,
            (∀ n j, ContinuousOn (F₀ n j) Q₀) ∧
            (∀ n, ∀ᵐ z ∂volume.restrict Q₀, ∀ j, F₀ n j z = A₀ n j z) := the_single_chosen_center_controls_the_whole_inner_metric_and_all_its_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSingleChosenCenterControlsTheWholeInnerMetricAndAllItsRows
