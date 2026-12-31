import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalCenterAlreadyGivesTheNormalizedGaugeAndItsStrongCoulombRows
import KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalCenterHasTheSignedEquationOnItsOwnActualWeakJet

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
open OriginalPhysicalGaugesOverTheOpenRegionRealizeAllOrdersOnEverySubsequentCountableFamily
open OriginalEachFixedAnchorCarriesTheSameContinuousRowsOrderedJetsAndClassicalGauge
open KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalCenterHasTheSignedEquationOnItsOwnActualWeakJet
open private common_zero_slot metric_at_the_center from KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalCenterAlreadyGivesTheNormalizedGaugeAndItsStrongCoulombRows

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameSinglePhysicalCenterHasItsChosenSignAndAllTheActualJets

universe u

theorem the_same_single_physical_center_has_its_chosen_sign_and_all_the_actual_jets :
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
      let ell := fun i : I₀ => Sum.elim (fun _ => 0) (fun s => (charts s).ell) i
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
      let K₀ := Metric.closedBall (0 : E4) (1 / 8 : ℝ)
      let O := Metric.ball (0 : E4) (1 / 8 : ℝ)
      let Q₀ := Metric.closedBall (0 : E4) (1 / 4 : ℝ)
      let U₀ := Metric.ball (0 : E4) (1 / 2 : ℝ)
      let encode := fun Y : Fin 4 → V => (WithLp.toLp 2
        (fun p : Fin 3 × Fin 4 => colorRead b p.1 (Y p.2)) : C)
      ∀ p : Completion.Ambient disk, p ∈ Ω →
      ∀ s : ℕ → ℕ, StrictMono s →
      ∃ i : I₀, base i = p ∧
        (∀ a, i = .inr a → ASDGeometry.normalProjection (ctr i) = 0) ∧
        ∃ (R sgn : ℝ) (g : MetricField) (A : ℕ → Fin 4 → E4 → V)
          (D₀ : ℕ → Fin 4 → Fin 4 → E4 → V) (L : E4 ≃L[ℝ] E4) (t : ℝ)
          (α : E4 ≃ₜ E4) (ρ : ℝ) (vs : ℕ → GaugeSecondJet) (Us : ℕ → E4 → SU2)
          (r : ℝ) (σ : ℕ → ℕ) (W : ℕ → Fin 4 → (↥K₀ →ᵇ V)) (w : Fin 4 → (↥K₀ →ᵇ V)),
          let K := Metric.closedBall (ctr i) R
          let U := Metric.ball (ctr i) R
          let P₄ : Matrix (Fin 4) (Fin 4) ℝ := fun a j => (L (e₄ j)).ofLp a
          let H := fun z => P₄ᵀ * (g (α z) * P₄)
          let ψ := s ∘ σ
          let T := Metric.ball (0 : E4) (r / 4)
          let A₀ := fun (n : ℕ) (j : Fin 4) (z : E4) =>
            t • ∑ k : Fin 4, (L (e₄ j)).ofLp k • A n k (α z)
          SameFullPhysicalInput S x F hG i R sgn g A D₀ ∧
          SameOriginalChartRows S x i R A ∧
          0 < R ∧ K ⊆ valid i ∧ inside i R ∧
          0 < t ∧ t < 1 ∧ α 0 = ctr i ∧
          (∀ z, α z = L (L.symm (ctr i) + t • z)) ∧
          α '' ClosedBall ⊆ valid i ∧ α '' ClosedBall ⊆ U ∧
          (∀ z ∈ ClosedBall, ∀ q, above i (α z) q → q ∈ Ω₀) ∧
          0 < ρ ∧ Metric.closedBall (ctr i) ρ ⊆ α '' O ∧
          (∀ k z, α (integerDeck (ord i) k z) = ctr i + integerDeck (ord i) k (α z - ctr i)) ∧
          (∀ n, weakMatrixSecond (vs n) ∧ Measurable (Us n) ∧
            ((fun z => (vs n).1 z) =ᵐ[μ] fun z => (Us n z : Matrix2)) ∧
            ∀ k : ℤ, (fun z => Us n (integerDeck (ord i) k z)) =ᵐ[μ]
              fun z => integerLift (ord i) (ell i) k * Us n z * (integerLift (ord i) (ell i) k)⁻¹) ∧
          (∃ ε : ℝ, |ε| = 1 ∧
            ∃ J : ℕ → Fin 4 → Jet 2, ∀ n,
              (∀ j, weakJet (J n j)) ∧
              (∀ j, (fun z => (J n j).1 z) =ᵐ[μ] A₀ n j) ∧
              ∀ᵐ z ∂μ,
                let K := nativePairRead (curvatureRow (fun j => (J n j).1 z)
                  (fun i j => (J n j).2 i z))
                ∀ p : Fin 6, K p + ε • (∑ q : Fin 6,
                  physicalHodgeCoefficient (H z) p q • K q) = 0) ∧
          H 0 = 1 ∧ 0 < r ∧ r < 1 / 8 ∧
          Metric.closedBall (0 : E4) r ⊆ {z : E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} ∧
          ContDiffOn ℝ ∞ H (Metric.ball 0 r) ∧
          (∀ z ∈ Metric.closedBall (0 : E4) r, (H z).PosDef) ∧
          StrictMono σ ∧ StrictMono ψ ∧
          (∀ j, Tendsto (fun n => W n j) atTop (𝓝 (w j))) ∧
          (∃ v : ℕ → Slots T,
            (∀ n, OrderedWeakJets T 3 (v n) ∧
              ∀ᵐ z ∂(Flat T), ∀ hz : z ∈ K₀, v n [] z = encode (fun j => W n j ⟨z,hz⟩)) ∧
            ∀ l : List (Fin 4), l.length ≤ 3 → CauchySeq (fun n => v n l)) ∧
          ∃ (ref : Fin 4 → E4 → V) (F₀ : ℕ → Fin 4 → E4 → V)
            (u₀ : ℕ → E4 → SU2)
            (J₀ : ℕ → List (Fin 4) → Lp (FullRead 1) 2 (Flat U₀)),
            (∀ j, ContDiffOn ℝ ∞ (ref j) U₀) ∧
            (∀ n,
              (∀ j, ContinuousOn (F₀ n j) Q₀) ∧
              (∀ᵐ z ∂(Flat Q₀), ∀ j, F₀ n j z = A₀ n j z) ∧
              OrderedWeakJets U₀ (S.order - 1) (J₀ n) ∧
              (∀ᵐ z ∂(Flat U₀), ∀ j (c : Fin Colors),
                (J₀ n [] z).ofLp (![j], c) = b₀.repr (A₀ n j z - ref j z) c) ∧
              (∀ᵐ z ∂(Flat Q₀), ∀ j (c : Fin Colors),
                (J₀ n [] z).ofLp (![j], c) = b₀.repr (F₀ n j z - ref j z) c)) ∧
            ∀ n,
              (u₀ n =ᵐ[Flat O] Us (ψ n)) ∧
              ContDiffOn ℝ 1 (fun z => (u₀ n z : Matrix2)) O ∧
              (∀ z, ∀ hz : z ∈ O, ∀ j,
                fderiv ℝ (fun y => (u₀ n y : Matrix2)) z (e₄ j) =
                  (u₀ n z : Matrix2) * matrixRead (F₀ (ψ n) j z) -
                    matrixRead (W n j ⟨z,Metric.ball_subset_closedBall hz⟩) *
                      (u₀ n z : Matrix2)) ∧
              ∀ᵐ z ∂(Flat O), ∀ j, fderiv ℝ (fun y => (u₀ n y : Matrix2)) z (e₄ j) =
                (vs (ψ n)).2.1 j z := by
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
    e₄ K₀ O Q₀ U₀ encode p hp s hs
  -- The point may lie on the surface. Only the other branch has a point of P.
  have center : ∃ i : I₀, base i = p := by
    by_cases hsurf : p ∈ Set.range (Completion.surfaceMap disk)
    · obtain ⟨a, ha⟩ := hsurf
      exact ⟨.inr a, ha⟩
    · exact ⟨.inl ⟨p, hsurf⟩, rfl⟩
  obtain ⟨i, hi⟩ := center
  let I := {a : I₀ // base a ∈ Ω}
  let a : I := ⟨i, by rw [hi]; exact hp⟩
  let D : Set I := {a}
  let j : ↥D := ⟨a, Set.mem_singleton a⟩
  -- Choose the original three colors, before taking any chart subsequence.
  refine Exists.elim
    (physical_gauges_over_the_open_region_realize_all_orders_on_every_subsequent_countable_family.{u} b)
    (fun _θ constants => ?_)
  have witnesses := constants.2.2 3 b
  -- Keep the trace space fixed across all radii and all subsequences.
  refine Exists.elim witnesses (fun X remaining0 => ?_)
  refine Exists.elim remaining0 (fun tr remaining1 => ?_)
  refine Exists.elim remaining1 (fun δ remaining2 => ?_)
  refine Exists.elim remaining2 (fun C₀ remaining3 => ?_)
  refine Exists.elim remaining3 (fun E₁ remaining4 => ?_)
  refine Exists.elim remaining4 (fun Q remaining5 => ?_)
  refine Exists.elim remaining5 (fun C₃ remaining6 => ?_)
  refine Exists.elim remaining6 (fun C₆ remaining7 => ?_)
  refine Exists.elim remaining7 (fun C_sec data => ?_)
  have regionData := data.2.2.2.2.2.2.2.2.2.2 (Knot := Knot) (disk := disk) (ν := ν) (omega := omega)
    S hG hν Ω hΩ x F f E₀ hE hsmall hx hf hmass hself hweighted
  refine Exists.elim regionData (fun R hR => ?_)
  refine Exists.elim hR (fun sgn hsgn => ?_)
  refine Exists.elim hsgn (fun g hg => ?_)
  refine Exists.elim hg (fun A hA => ?_)
  refine Exists.elim hA (fun D₀ region => ?_)
  have rows := region.1 a
  refine ⟨i, hi, rows.2.2.2.2.2.1, ?_⟩
  have gauges := region.2.2.2 1 zero_lt_one
  refine Exists.elim gauges (fun L hL => ?_)
  refine Exists.elim hL (fun t ht => ?_)
  refine Exists.elim ht (fun α hα => ?_)
  refine Exists.elim hα (fun ρ hρ => ?_)
  refine Exists.elim hρ (fun vs hvs => ?_)
  refine Exists.elim hvs (fun Us hUs => ?_)
  refine Exists.elim hUs (fun as_ has_ => ?_)
  refine Exists.elim has_ (fun r hr => ?_)
  refine Exists.elim hr (fun _d result => ?_)
  have hcenter := result.1 a
  have himage := result.2.2.2.1 a
  have selected := result.2.2.2.2.1 a
  have metric := result.2.2.2.2.2.1 a
  have hseq := result.2.2.2.2.2.2 D (Set.countable_singleton a) s hs
  refine Exists.elim hseq (fun σ hσ => ?_)
  refine Exists.elim hσ (fun W hW => ?_)
  refine Exists.elim hW (fun w limits => ?_)
  have hread := limits.2.2.1 j
  have hlimit := limits.2.2.2.1 j
  have hthird := (limits.2.2.2.2.2.2 j).2 2
  have hu := selected.2.2.2.2.2
  have hweak := hu.2.2.2.2
  let field := fun n k (z : E4) => (as_ a n k).val.1 z
  let P₄ : Matrix (Fin 4) (Fin 4) ℝ := fun l k => (L a (e₄ k)).ofLp l
  have hnormal : P₄ᵀ * (g a (α a 0) * P₄) = 1 :=
    metric_at_the_center (L a) (ctr i) (α a) (g a) P₄ hcenter selected.1.2.2.2.1
  have hm := metric.2.2.2.2
  refine ⟨R a, sgn a, g a, A a, D₀ a, L a, t a, α a, ρ a, vs a, Us a,
    r a, σ, W j, w j,
    rows.1, rows.2.1, rows.2.2.1, rows.2.2.2.1, rows.2.2.2.2.1,
    selected.2.1, selected.2.2.1, hcenter, selected.2.2.2.1,
    himage.2.1, hu.1, himage.2.2, hu.2.1, hu.2.2.1, hu.2.2.2.1,
    ?_, ?_, hnormal, metric.2.1, metric.2.2.1, hm.1, hm.2.1,
    fun z hz => (hm.2.2.1 z hz).1,
    limits.1, limits.2.1, hlimit, ?_, ?_⟩
  · intro n
    have hn := hweak n
    exact ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1⟩
  · -- Retain the sign from the selected gauge before passing to continuous rows.
    let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    let _ : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
    have hball : ∀ z ∈ Ball, ∀ q, above i (α a z) q → q ∈ Ω₀ :=
      fun z hz => himage.2.2 z (Metric.ball_subset_closedBall hz)
    obtain ⟨ε, hε, Jₐ, hJₐ⟩ :=
      every_physical_center_has_the_signed_equation_on_its_own_actual_weak_jet
        S x F hG i (R a) (sgn a) (g a) (A a) (D₀ a)
        3 b X tr δ C₀ E₁ Q C₃ C₆ C_sec (ord i) (ell i)
        (L a) (t a) (α a) (ρ a) (vs a) (Us a) (as_ a)
        hν hx rows.1 selected.1 Ω₀ hball hself data.1
    refine ⟨ε, hε, Jₐ, ?_⟩
    intro n
    have hj := hJₐ n
    exact ⟨hj.1, hj.2.1, hj.2.2.2⟩
  · refine Exists.elim hthird (fun v hv => ?_)
    refine Exists.elim hv (fun _q jets => ?_)
    refine ⟨v, ?_, fun l hl => (jets.2.2.2.1 l hl).1⟩
    intro n
    have hT : Metric.ball (0 : E4) (r a / 4) ⊆ K₀ := by
      have hr₁ : r a < 1 / 8 := metric.2.2.1
      exact Set.Subset.trans (Metric.ball_subset_ball (by linarith : r a / 4 ≤ 1 / 8))
        Metric.ball_subset_closedBall
    exact ⟨(jets.1 n).1, common_zero_slot hT (field (s (σ n))) (W j n)
      encode (v n) (jets.1 n).2.1 (hread n)⟩
  · -- The same singleton and the same sequence supply the classical representative.
    let J₁ : Finset Unit := Finset.univ
    let i₁ : ↥J₁ := ⟨(), Finset.mem_univ _⟩
    have classicalRows :=
      every_fixed_anchor_has_one_smooth_reference_and_the_actual_continuous_rows_and_gauges
        S hG hν J₁ (fun _ => i) (fun _ => α a) x (fun _ => R a)
        (fun _ => A a) (fun _ => L a) (fun _ => t a)
        (fun _ => Us a) (s ∘ σ) (fun _ => vs a) (fun _ => field)
        (fun _ => W j) i₁
        ⟨rows.2.1, selected.2.1, selected.2.2.2.1, hu.1⟩
        (fun n => ⟨(hweak n).1, (hweak n).2.2.1, (hweak n).2.2.2.2⟩)
        hread
    refine Exists.elim classicalRows (fun ref href => ?_)
    refine Exists.elim href (fun F₀ hF₀ => ?_)
    refine Exists.elim hF₀ (fun u₀ hu₀ => ?_)
    refine Exists.elim hu₀ (fun J₀ hJ₀ => ?_)
    exact ⟨ref, F₀, u₀, J₀, hJ₀.1, hJ₀.2.1, hJ₀.2.2.2.2.1⟩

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
      let ell := fun i : I₀ => Sum.elim (fun _ => 0) (fun s => (charts s).ell) i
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
      let K₀ := Metric.closedBall (0 : E4) (1 / 8 : ℝ)
      let O := Metric.ball (0 : E4) (1 / 8 : ℝ)
      let Q₀ := Metric.closedBall (0 : E4) (1 / 4 : ℝ)
      let U₀ := Metric.ball (0 : E4) (1 / 2 : ℝ)
      let encode := fun Y : Fin 4 → V => (WithLp.toLp 2
        (fun p : Fin 3 × Fin 4 => colorRead b p.1 (Y p.2)) : C)
      ∀ p : Completion.Ambient disk, p ∈ Ω →
      ∀ s : ℕ → ℕ, StrictMono s →
      ∃ i : I₀, base i = p ∧
        (∀ a, i = .inr a → ASDGeometry.normalProjection (ctr i) = 0) ∧
        ∃ (R sgn : ℝ) (g : MetricField) (A : ℕ → Fin 4 → E4 → V)
          (D₀ : ℕ → Fin 4 → Fin 4 → E4 → V) (L : E4 ≃L[ℝ] E4) (t : ℝ)
          (α : E4 ≃ₜ E4) (ρ : ℝ) (vs : ℕ → GaugeSecondJet) (Us : ℕ → E4 → SU2)
          (r : ℝ) (σ : ℕ → ℕ) (W : ℕ → Fin 4 → (↥K₀ →ᵇ V)) (w : Fin 4 → (↥K₀ →ᵇ V)),
          let K := Metric.closedBall (ctr i) R
          let U := Metric.ball (ctr i) R
          let P₄ : Matrix (Fin 4) (Fin 4) ℝ := fun a j => (L (e₄ j)).ofLp a
          let H := fun z => P₄ᵀ * (g (α z) * P₄)
          let ψ := s ∘ σ
          let T := Metric.ball (0 : E4) (r / 4)
          let A₀ := fun (n : ℕ) (j : Fin 4) (z : E4) =>
            t • ∑ k : Fin 4, (L (e₄ j)).ofLp k • A n k (α z)
          SameFullPhysicalInput S x F hG i R sgn g A D₀ ∧
          SameOriginalChartRows S x i R A ∧
          0 < R ∧ K ⊆ valid i ∧ inside i R ∧
          0 < t ∧ t < 1 ∧ α 0 = ctr i ∧
          (∀ z, α z = L (L.symm (ctr i) + t • z)) ∧
          α '' ClosedBall ⊆ valid i ∧ α '' ClosedBall ⊆ U ∧
          (∀ z ∈ ClosedBall, ∀ q, above i (α z) q → q ∈ Ω₀) ∧
          0 < ρ ∧ Metric.closedBall (ctr i) ρ ⊆ α '' O ∧
          (∀ k z, α (integerDeck (ord i) k z) = ctr i + integerDeck (ord i) k (α z - ctr i)) ∧
          (∀ n, weakMatrixSecond (vs n) ∧ Measurable (Us n) ∧
            ((fun z => (vs n).1 z) =ᵐ[μ] fun z => (Us n z : Matrix2)) ∧
            ∀ k : ℤ, (fun z => Us n (integerDeck (ord i) k z)) =ᵐ[μ]
              fun z => integerLift (ord i) (ell i) k * Us n z * (integerLift (ord i) (ell i) k)⁻¹) ∧
          (∃ ε : ℝ, |ε| = 1 ∧
            ∃ J : ℕ → Fin 4 → Jet 2, ∀ n,
              (∀ j, weakJet (J n j)) ∧
              (∀ j, (fun z => (J n j).1 z) =ᵐ[μ] A₀ n j) ∧
              ∀ᵐ z ∂μ,
                let K := nativePairRead (curvatureRow (fun j => (J n j).1 z)
                  (fun i j => (J n j).2 i z))
                ∀ p : Fin 6, K p + ε • (∑ q : Fin 6,
                  physicalHodgeCoefficient (H z) p q • K q) = 0) ∧
          H 0 = 1 ∧ 0 < r ∧ r < 1 / 8 ∧
          Metric.closedBall (0 : E4) r ⊆ {z : E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} ∧
          ContDiffOn ℝ ∞ H (Metric.ball 0 r) ∧
          (∀ z ∈ Metric.closedBall (0 : E4) r, (H z).PosDef) ∧
          StrictMono σ ∧ StrictMono ψ ∧
          (∀ j, Tendsto (fun n => W n j) atTop (𝓝 (w j))) ∧
          (∃ v : ℕ → Slots T,
            (∀ n, OrderedWeakJets T 3 (v n) ∧
              ∀ᵐ z ∂(Flat T), ∀ hz : z ∈ K₀, v n [] z = encode (fun j => W n j ⟨z,hz⟩)) ∧
            ∀ l : List (Fin 4), l.length ≤ 3 → CauchySeq (fun n => v n l)) ∧
          ∃ (ref : Fin 4 → E4 → V) (F₀ : ℕ → Fin 4 → E4 → V)
            (u₀ : ℕ → E4 → SU2)
            (J₀ : ℕ → List (Fin 4) → Lp (FullRead 1) 2 (Flat U₀)),
            (∀ j, ContDiffOn ℝ ∞ (ref j) U₀) ∧
            (∀ n,
              (∀ j, ContinuousOn (F₀ n j) Q₀) ∧
              (∀ᵐ z ∂(Flat Q₀), ∀ j, F₀ n j z = A₀ n j z) ∧
              OrderedWeakJets U₀ (S.order - 1) (J₀ n) ∧
              (∀ᵐ z ∂(Flat U₀), ∀ j (c : Fin Colors),
                (J₀ n [] z).ofLp (![j], c) = b₀.repr (A₀ n j z - ref j z) c) ∧
              (∀ᵐ z ∂(Flat Q₀), ∀ j (c : Fin Colors),
                (J₀ n [] z).ofLp (![j], c) = b₀.repr (F₀ n j z - ref j z) c)) ∧
            ∀ n,
              (u₀ n =ᵐ[Flat O] Us (ψ n)) ∧
              ContDiffOn ℝ 1 (fun z => (u₀ n z : Matrix2)) O ∧
              (∀ z, ∀ hz : z ∈ O, ∀ j,
                fderiv ℝ (fun y => (u₀ n y : Matrix2)) z (e₄ j) =
                  (u₀ n z : Matrix2) * matrixRead (F₀ (ψ n) j z) -
                    matrixRead (W n j ⟨z,Metric.ball_subset_closedBall hz⟩) *
                      (u₀ n z : Matrix2)) ∧
              ∀ᵐ z ∂(Flat O), ∀ j, fderiv ℝ (fun y => (u₀ n y : Matrix2)) z (e₄ j) =
                (vs (ψ n)).2.1 j z := the_same_single_physical_center_has_its_chosen_sign_and_all_the_actual_jets.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameSinglePhysicalCenterHasItsChosenSignAndAllTheActualJets
