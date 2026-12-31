import KnotHolonomy.ProofExecution20261113.OriginalTheSameSinglePhysicalCenterHasItsChosenSignAndAllTheActualJets
import KnotHolonomy.ProofExecution20261113.OriginalOneClosedPhysicalWindowReadsAllItsStrongCoulombRowsInTheSameQuaternionGauge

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
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts (StrongReadAt)
open KnotHolonomy.ProofExecution20261113.OriginalTheSameSinglePhysicalCenterHasItsChosenSignAndAllTheActualJets
open KnotHolonomy.ProofExecution20261113.OriginalOneClosedPhysicalWindowReadsAllItsStrongCoulombRowsInTheSameQuaternionGauge

namespace KnotHolonomy.ProofExecution20261113.OriginalOneEarlyCenterCarriesTheSignedJetsAndTheAlignedPhysicalGauge

universe u

private theorem physicalInputAlong
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm S.bundle)
    (hG : S.GeometryConditions)
    (i : ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
    (R sgn : ℝ) (g : MetricField) (A : ℕ → Fin 4 → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → V)
    (D : ℕ → Fin 4 → Fin 4 → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → V) (σ : ℕ → ℕ)
    (h : SameFullPhysicalInput S x F hG i R sgn g A D) :
    SameFullPhysicalInput S (x ∘ σ) (F ∘ σ) hG i R sgn g (A ∘ σ) (D ∘ σ) := by
  cases i with
  | inl a =>
    obtain ⟨R₁, sign, g₁, r, v, k, ref, hR, hK, hs, hm, hp, hd, he, hr,
      hconn, hv, eR, es, eg, eA, eD⟩ := h
    refine ⟨R₁, sign, g₁, r, v ∘ σ, k ∘ σ, ref ∘ σ, hR, hK, hs, hm, hp, hd, he,
      hr, hconn, fun n => hv (σ n), eR, es, eg, ?_, ?_⟩
    · exact congrArg (fun u => u ∘ σ) eA
    · exact congrArg (fun u => u ∘ σ) eD
  | inr a =>
    obtain ⟨R₁, hR, hπ, hctr, hK, sign, A₁, D₁, hs, hv, eR, es, eg, eA, eD⟩ := h
    exact ⟨R₁, hR, hπ, hctr, hK, sign, A₁ ∘ σ, D₁ ∘ σ, hs, fun n => hv (σ n),
      eR, es, eg, congrArg (fun u => u ∘ σ) eA, congrArg (fun u => u ∘ σ) eD⟩

private theorem chartRowsAlong
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration)
    (i : ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
    (R : ℝ) (A : ℕ → Fin 4 → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → V) (σ : ℕ → ℕ)
    (h : SameOriginalChartRows S x i R A) :
    SameOriginalChartRows S (x ∘ σ) i R (A ∘ σ) := by
  cases i with
  | inl a =>
    obtain ⟨hR, hK, r, v, hv, hr, hconn, eA⟩ := h
    exact ⟨hR, hK, r, v ∘ σ, fun n => hv (σ n), hr, hconn,
      congrArg (fun u => u ∘ σ) eA⟩
  | inr a =>
    obtain ⟨hR, hctr, hK, hv⟩ := h
    exact ⟨hR, hctr, hK, fun n => hv (σ n)⟩

theorem one_early_center_carries_the_signed_jets_and_the_aligned_physical_gauge :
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
          (α : E4 ≃ₜ E4) (r : ℝ) (σ : ℕ → ℕ),
          let K := Metric.closedBall (ctr i) R
          let U := Metric.ball (ctr i) R
          let P₄ : Matrix (Fin 4) (Fin 4) ℝ := fun a j => (L (e₄ j)).ofLp a
          let H := fun z => P₄ᵀ * (g (α z) * P₄)
          let T' := Metric.ball (0 : E4) (r / 4)
          let A₀ := fun (n : ℕ) (j : Fin 4) (z : E4) =>
            t • ∑ k : Fin 4, (L (e₄ j)).ofLp k • A (σ n) k (α z)
          StrictMono σ ∧
          SameFullPhysicalInput S (x ∘ σ) (F ∘ σ) hG i R sgn g (A ∘ σ) (D₀ ∘ σ) ∧
          SameOriginalChartRows S (x ∘ σ) i R (A ∘ σ) ∧
          0 < R ∧ K ⊆ valid i ∧ inside i R ∧
          0 < t ∧ t < 1 ∧ α 0 = ctr i ∧
          (∀ z, α z = L (L.symm (ctr i) + t • z)) ∧
          α '' ClosedBall ⊆ valid i ∧ α '' ClosedBall ⊆ U ∧
          (∀ z ∈ ClosedBall, ∀ q, above i (α z) q → q ∈ Ω₀) ∧
          (∀ k z, α (integerDeck (ord i) k z) = ctr i + integerDeck (ord i) k (α z - ctr i)) ∧
          H 0 = 1 ∧ 0 < r ∧ r < 1 / 8 ∧
          ContDiffOn ℝ ∞ H T' ∧ (∀ z ∈ T', (H z).PosDef) ∧
          (∃ ε : ℝ, |ε| = 1 ∧
            ∃ J : ℕ → Fin 4 → Jet 2, ∀ n,
              (∀ j, weakJet (J n j)) ∧
              (∀ j, (fun z => (J n j).1 z) =ᵐ[μ] A₀ n j) ∧
              ∀ᵐ z ∂μ,
                let K := nativePairRead (curvatureRow (fun j => (J n j).1 z)
                  (fun i j => (J n j).2 i z))
                ∀ p : Fin 6, K p + ε • (∑ q : Fin 6,
                  physicalHodgeCoefficient (H z) p q • K q) = 0) ∧
          ∃ F₀ : ℕ → Fin 4 → E4 → V,
            (∀ n j, ContinuousOn (F₀ n j) Q₀) ∧
            (∀ n, ∀ᵐ z ∂(Flat Q₀), ∀ j, F₀ n j z = A₀ n j z) ∧
            ∀ φ : Matrix2 →L[ℝ] Quaternion ℝ,
              (∀ A : Matrix2, φ A =
                (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
              let Aq := fun n j z => φ (matrixRead (F₀ n j z))
              let dir := fun (j : Fin 4) (f : E4 → Quaternion ℝ) z =>
                fderiv ℝ f z (EuclideanSpace.single j (1 : ℝ))
              ∃ (C₁ : Fin 4 → ℕ → E4 → Quaternion ℝ) (Yrot : ℕ → E4 → Quaternion ℝ),
                (∀ i, StrongReadAt 3 (0 : E4) (C₁ i)) ∧
                (∀ n, ContDiffOn ℝ 1 (Yrot n) T' ∧ (∀ x ∈ T', ‖Yrot n x‖ = 1) ∧
                  ∀ i x, x ∈ T' → dir i (Yrot n) x + C₁ i n x * Yrot n x = Yrot n x * Aq n i x) ∧
                (∀ n i, ContinuousOn (C₁ i n) T') ∧
                (∀ n i z, z ∈ T' → (C₁ i n z).re = 0) := by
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
    e₄ K₀ O Q₀ _U₀ _encode p hp
  obtain ⟨i, hi, haxis, R, sgn, g, A, D₀, L, t, α, ρ, vs, Us, r, σ, W, w, hpatch⟩ :=
    the_same_single_physical_center_has_its_chosen_sign_and_all_the_actual_jets
      S hG hν Ω hΩ x F f E₀ hE hsmall hx hf hmass hself hweighted p hp id strictMono_id
  refine ⟨i, hi, haxis, R, sgn, g, A, D₀, L, t, α, r, σ, ?_⟩
  intro K U P₄ H T' A₀
  obtain ⟨hinput, hrows, hR, hvalid, hin, ht₀, ht₁, hctr, hα, hvalid', hU, habove,
    hρ, hcover, hdeck, hvs, hsigned, hzero, hr, hr8, hbox, hH, hpos, hσ, hψ, hw, hjets,
    _ref, F₀, u₀, _J₀, _href, hF₀, hu₀⟩ := hpatch
  obtain ⟨ε, hε, Jₐ, hJₐ⟩ := hsigned
  obtain ⟨hball, hbox', hnorm, hvol, hH', hdvol, hpos', ρ₄, φ, hρ₄, hφ,
    hinv, hmul, hstar, htrace, hread⟩ :=
    one_closed_physical_window_reads_all_its_strong_coulomb_rows_in_the_same_quaternion_gauge
      b r hr hr8 H hzero hbox hH hpos W w ⟨hw, hjets⟩ u₀ (fun n => F₀ (σ n))
      (fun n => (hF₀ (σ n)).1) (fun n => ⟨(hu₀ n).2.1, (hu₀ n).2.2.1⟩)
  refine ⟨hσ, physicalInputAlong S x F hG i R sgn g A D₀ σ hinput,
    chartRowsAlong S x i R A σ hrows, hR, hvalid, hin, ht₀, ht₁, hctr, hα,
    hvalid', hU, habove, hdeck, hzero, hr, hr8, hH', fun z hz => (hpos' z hz).1,
    ⟨ε, hε, Jₐ ∘ σ, fun n => hJₐ (σ n)⟩, F₀ ∘ σ,
    fun n => (hF₀ (σ n)).1, fun n => (hF₀ (σ n)).2.1, ?_⟩
  intro θ hθ
  have same : θ = φ := by
    apply ContinuousLinearMap.ext
    intro B
    exact (hθ B).trans (hφ B).symm
  subst θ
  intro Aq dir
  let Z := fun j n (z : E4) => if hz : z ∈ K₀ then W n j ⟨z,hz⟩ else 0
  let C₁ := fun j n z => φ (matrixRead (Z j n z))
  let Yrot := fun n z => φ (u₀ n z : Matrix2)
  refine ⟨C₁, Yrot, hread.1, ?_, ?_, ?_⟩
  · intro n
    have hy := hread.2.2.2 n
    exact ⟨hy.1, fun x hx => (hy.2 x hx).1, fun i x hx => ((hy.2 x hx).2.2 i).1⟩
  · exact fun n i => (hread.2.2.1 n i).2.1
  · exact fun n i z hz => ((hread.2.2.1 n i).2.2 z hz).2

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
          (α : E4 ≃ₜ E4) (r : ℝ) (σ : ℕ → ℕ),
          let K := Metric.closedBall (ctr i) R
          let U := Metric.ball (ctr i) R
          let P₄ : Matrix (Fin 4) (Fin 4) ℝ := fun a j => (L (e₄ j)).ofLp a
          let H := fun z => P₄ᵀ * (g (α z) * P₄)
          let T' := Metric.ball (0 : E4) (r / 4)
          let A₀ := fun (n : ℕ) (j : Fin 4) (z : E4) =>
            t • ∑ k : Fin 4, (L (e₄ j)).ofLp k • A (σ n) k (α z)
          StrictMono σ ∧
          SameFullPhysicalInput S (x ∘ σ) (F ∘ σ) hG i R sgn g (A ∘ σ) (D₀ ∘ σ) ∧
          SameOriginalChartRows S (x ∘ σ) i R (A ∘ σ) ∧
          0 < R ∧ K ⊆ valid i ∧ inside i R ∧
          0 < t ∧ t < 1 ∧ α 0 = ctr i ∧
          (∀ z, α z = L (L.symm (ctr i) + t • z)) ∧
          α '' ClosedBall ⊆ valid i ∧ α '' ClosedBall ⊆ U ∧
          (∀ z ∈ ClosedBall, ∀ q, above i (α z) q → q ∈ Ω₀) ∧
          (∀ k z, α (integerDeck (ord i) k z) = ctr i + integerDeck (ord i) k (α z - ctr i)) ∧
          H 0 = 1 ∧ 0 < r ∧ r < 1 / 8 ∧
          ContDiffOn ℝ ∞ H T' ∧ (∀ z ∈ T', (H z).PosDef) ∧
          (∃ ε : ℝ, |ε| = 1 ∧
            ∃ J : ℕ → Fin 4 → Jet 2, ∀ n,
              (∀ j, weakJet (J n j)) ∧
              (∀ j, (fun z => (J n j).1 z) =ᵐ[μ] A₀ n j) ∧
              ∀ᵐ z ∂μ,
                let K := nativePairRead (curvatureRow (fun j => (J n j).1 z)
                  (fun i j => (J n j).2 i z))
                ∀ p : Fin 6, K p + ε • (∑ q : Fin 6,
                  physicalHodgeCoefficient (H z) p q • K q) = 0) ∧
          ∃ F₀ : ℕ → Fin 4 → E4 → V,
            (∀ n j, ContinuousOn (F₀ n j) Q₀) ∧
            (∀ n, ∀ᵐ z ∂(Flat Q₀), ∀ j, F₀ n j z = A₀ n j z) ∧
            ∀ φ : Matrix2 →L[ℝ] Quaternion ℝ,
              (∀ A : Matrix2, φ A =
                (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
              let Aq := fun n j z => φ (matrixRead (F₀ n j z))
              let dir := fun (j : Fin 4) (f : E4 → Quaternion ℝ) z =>
                fderiv ℝ f z (EuclideanSpace.single j (1 : ℝ))
              ∃ (C₁ : Fin 4 → ℕ → E4 → Quaternion ℝ) (Yrot : ℕ → E4 → Quaternion ℝ),
                (∀ i, StrongReadAt 3 (0 : E4) (C₁ i)) ∧
                (∀ n, ContDiffOn ℝ 1 (Yrot n) T' ∧ (∀ x ∈ T', ‖Yrot n x‖ = 1) ∧
                  ∀ i x, x ∈ T' → dir i (Yrot n) x + C₁ i n x * Yrot n x = Yrot n x * Aq n i x) ∧
                (∀ n i, ContinuousOn (C₁ i n) T') ∧
                (∀ n i z, z ∈ T' → (C₁ i n z).re = 0) := one_early_center_carries_the_signed_jets_and_the_aligned_physical_gauge.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneEarlyCenterCarriesTheSignedJetsAndTheAlignedPhysicalGauge
