import KnotHolonomy.ProofExecution20261113.OriginalTheSameSinglePhysicalCenterHasItsChosenSignAndAllTheActualJets
import KnotHolonomy.ProofExecution20261113.OriginalOneClosedPhysicalWindowReadsAllItsStrongCoulombRowsInTheSameQuaternionGauge
import KnotHolonomy.ProofExecution20261113.OriginalTheNativeSixSignedRowsAndFirstJetsAreExactlyTheQuaternionTestInputs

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
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)
open KnotHolonomy.ProofExecution20261113.OriginalTheSameSinglePhysicalCenterHasItsChosenSignAndAllTheActualJets
open KnotHolonomy.ProofExecution20261113.OriginalOneClosedPhysicalWindowReadsAllItsStrongCoulombRowsInTheSameQuaternionGauge
open KnotHolonomy.ProofExecution20261113.OriginalTheNativeSixSignedRowsAndFirstJetsAreExactlyTheQuaternionTestInputs

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalCenterSuppliesAllTheSignedQuaternionInputsForTheRightGauge

universe u

theorem one_physical_center_supplies_all_the_signed_quaternion_inputs_for_the_right_gauge :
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
      let _U₀ := Metric.ball (0 : E4) (1 / 2 : ℝ)
      let _encode := fun Y : Fin 4 → V => (WithLp.toLp 2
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
          H 0 = 1 ∧ 0 < r ∧ r < 1 / 8 ∧
          Metric.closedBall (0 : E4) r ⊆ {z : E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} ∧
          ContDiffOn ℝ ∞ H (Metric.ball 0 r) ∧
          (∀ z ∈ Metric.closedBall (0 : E4) r, (H z).PosDef) ∧
          StrictMono σ ∧ StrictMono ψ ∧
          (∀ j, Tendsto (fun n => W n j) atTop (𝓝 (w j))) ∧
          ∃ (F₀ : ℕ → Fin 4 → E4 → V) (u₀ : ℕ → E4 → SU2),
            (∀ n, (∀ j, ContinuousOn (F₀ n j) Q₀) ∧
              (∀ᵐ z ∂(Flat Q₀), ∀ j, F₀ n j z = A₀ n j z)) ∧
            (∀ n,
              (u₀ n =ᵐ[Flat O] Us (ψ n)) ∧
              ContDiffOn ℝ 1 (fun z => (u₀ n z : Matrix2)) O ∧
              (∀ z, ∀ hz : z ∈ O, ∀ j,
                fderiv ℝ (fun y => (u₀ n y : Matrix2)) z (e₄ j) =
                  (u₀ n z : Matrix2) * matrixRead (F₀ (ψ n) j z) -
                    matrixRead (W n j ⟨z,Metric.ball_subset_closedBall hz⟩) *
                      (u₀ n z : Matrix2)) ∧
              ∀ᵐ z ∂(Flat O), ∀ j, fderiv ℝ (fun y => (u₀ n y : Matrix2)) z (e₄ j) =
                (vs (ψ n)).2.1 j z) ∧
            ∃ ε : ℝ, |ε| = 1 ∧
              let vol := fun z => Real.sqrt (H z).det
              let Z := fun j n (z : E4) => if hz : z ∈ K₀ then W n j ⟨z,hz⟩ else 0
              T ⊆ Ball ∧
              Metric.closedBall (0 : E4) (r / 4) ⊆ {z : E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} ∧
              H 0 = 1 ∧ vol 0 = 1 ∧ ContDiffOn ℝ ∞ H T ∧ ContDiffOn ℝ ∞ vol T ∧
              (∀ z ∈ T, (H z).PosDef ∧ 0 < vol z) ∧
              ∃ (ρ₄ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
                (∀ q : Quaternion ℝ,
                  ρ₄ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
                  ρ₄ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
                  ρ₄ q 1 0 = -star (ρ₄ q 0 1) ∧ ρ₄ q 1 1 = star (ρ₄ q 0 0)) ∧
                (∀ A : Matrix2, φ A =
                  (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) ∧
                (∀ q, φ (ρ₄ q) = q) ∧
                (∀ q r, ρ₄ (q * r) = ρ₄ q * ρ₄ r) ∧
                (∀ q, ρ₄ (star q) = star (ρ₄ q)) ∧
                (∀ q r, (Matrix.trace (star (ρ₄ q) * ρ₄ r)).re = 2 * ⟪q, r⟫_ℝ) ∧
                let Y := fun n z => φ (u₀ n z : Matrix2)
                let A := fun n j z => φ (matrixRead (F₀ (ψ n) j z))
                let C := fun j n z => φ (matrixRead (Z j n z))
                (∀ j, StrongReadAt 3 0 (C j)) ∧
                (∀ x ∈ T, ∀ j, StrongReadAt 3 x (C j)) ∧
                (∀ n j, ContinuousOn (A n j) T ∧ ContinuousOn (C j n) T ∧
                  ∀ z ∈ T, (A n j z).re = 0 ∧ (C j n z).re = 0) ∧
                (∀ n, ContDiffOn ℝ 1 (Y n) T ∧ ∀ z ∈ T,
                  ‖Y n z‖ = 1 ∧ ρ₄ (Y n z) = (u₀ n z : Matrix2) ∧
                  ∀ j, fderiv ℝ (Y n) z (EuclideanSpace.single j (1 : ℝ)) +
                    C j n z * Y n z = Y n z * A n j z ∧
                    ρ₄ (C j n z) = matrixRead (Z j n z)) ∧
                ∀ n, ∃ a : Fin 4 → Fin 4 → E4 → Quaternion ℝ,
                  let R := fun z i j => a i j z - a j i z + A n i z * A n j z - A n j z * A n i z
                  (∀ O : Set E4, IsOpen O → O ⊆ T →
                    ∀ i j, MemLp (a i j) 2 (volume.restrict O) ∧
                      weakSixLocalDirection O (A n j) (a i j) i) ∧
                  (∀ᵐ z ∂(volume.restrict T), ∀ p : Fin 6,
                    R z (pairFirst p) (pairSecond p) +
                      ε • (∑ q : Fin 6, physicalHodgeCoefficient (H z) p q •
                        R z (pairFirst q) (pairSecond q)) = 0) := by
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
    e₄ K₀ O Q₀ _U₀ _encode p hp s hs
  obtain ⟨i, hi, haxis, R, sgn, g, A, D₀, L, t, α, ρ, vs, Us, r, σ, W, w, hpatch⟩ :=
    the_same_single_physical_center_has_its_chosen_sign_and_all_the_actual_jets
      S hG hν Ω hΩ x F f E₀ hE hsmall hx hf hmass hself hweighted p hp s hs
  refine ⟨i, hi, haxis, R, sgn, g, A, D₀, L, t, α, ρ, vs, Us, r, σ, W, w, ?_⟩
  intro K U P₄ H ψ T' A₀
  obtain ⟨hinput, hrows, hR, hvalid, hin, ht₀, ht₁, hctr, hα, hvalid', hU, habove,
    hρ, hcover, hdeck, hvs, hsigned, hzero, hr, hr8, hbox, hH, hpos, hσ, hψ, hw, hjets,
    _ref, F₀, u₀, _J₀, _href, hF₀, hu₀⟩ := hpatch
  obtain ⟨ε, hε, Jₐ, hJₐ⟩ := hsigned
  refine ⟨hinput, hrows, hR, hvalid, hin, ht₀, ht₁, hctr, hα, hvalid', hU, habove,
    hρ, hcover, hdeck, hvs, hzero, hr, hr8, hbox, hH, hpos, hσ, hψ, hw,
    F₀, u₀, fun n => ⟨(hF₀ n).1, (hF₀ n).2.1⟩, hu₀, ε, hε, ?_⟩
  intro vol Z
  obtain ⟨hball, hbox', hnorm, hvol, hH', hdvol, hpos', ρ₄, φ, hρ₄, hφ,
    hinv, hmul, hstar, htrace, hread⟩ :=
    one_closed_physical_window_reads_all_its_strong_coulomb_rows_in_the_same_quaternion_gauge
      b r hr hr8 H hzero hbox hH hpos W w ⟨hw, hjets⟩ u₀ (fun n => F₀ (ψ n))
      (fun n => (hF₀ (ψ n)).1) (fun n => ⟨(hu₀ n).2.1, (hu₀ n).2.2.1⟩)
  refine ⟨hball, hbox', hnorm, hvol, hH', hdvol, hpos', ρ₄, φ, hρ₄, hφ,
    hinv, hmul, hstar, htrace, ?_⟩
  intro Y A' C'
  refine ⟨hread.1, hread.2.1, hread.2.2.1, hread.2.2.2, ?_⟩
  intro n
  have hTQ : T' ⊆ Q₀ :=
    Set.Subset.trans (Metric.ball_subset_ball (by linarith : r / 4 ≤ 1 / 4))
      Metric.ball_subset_closedBall
  have hF : ∀ᵐ z ∂(Flat T'), ∀ j, F₀ (ψ n) j z = A₀ (ψ n) j z :=
    ae_restrict_of_ae_restrict_of_subset hTQ (hF₀ (ψ n)).2.1
  have hj := hJₐ (ψ n)
  have hrep : ∀ j, F₀ (ψ n) j =ᵐ[Flat T'] fun z => (Jₐ (ψ n) j).1 z := by
    intro j
    have hJ : (fun z => (Jₐ (ψ n) j).1 z) =ᵐ[Flat T'] A₀ (ψ n) j :=
      ae_restrict_of_ae_restrict_of_subset hball (hj.2.1 j)
    filter_upwards [hF, hJ] with z hz heq
    exact (hz j).trans heq.symm
  refine ⟨fun i j z => φ (matrixRead ((Jₐ (ψ n) j).2 i z)), ?_⟩
  exact the_native_six_signed_rows_and_first_jets_are_exactly_the_quaternion_test_inputs
    ρ₄ φ hρ₄ hφ ε H T' Metric.isOpen_ball hball (Jₐ (ψ n)) hj.1
    (F₀ (ψ n)) hrep hj.2.2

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
      let _U₀ := Metric.ball (0 : E4) (1 / 2 : ℝ)
      let _encode := fun Y : Fin 4 → V => (WithLp.toLp 2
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
          H 0 = 1 ∧ 0 < r ∧ r < 1 / 8 ∧
          Metric.closedBall (0 : E4) r ⊆ {z : E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} ∧
          ContDiffOn ℝ ∞ H (Metric.ball 0 r) ∧
          (∀ z ∈ Metric.closedBall (0 : E4) r, (H z).PosDef) ∧
          StrictMono σ ∧ StrictMono ψ ∧
          (∀ j, Tendsto (fun n => W n j) atTop (𝓝 (w j))) ∧
          ∃ (F₀ : ℕ → Fin 4 → E4 → V) (u₀ : ℕ → E4 → SU2),
            (∀ n, (∀ j, ContinuousOn (F₀ n j) Q₀) ∧
              (∀ᵐ z ∂(Flat Q₀), ∀ j, F₀ n j z = A₀ n j z)) ∧
            (∀ n,
              (u₀ n =ᵐ[Flat O] Us (ψ n)) ∧
              ContDiffOn ℝ 1 (fun z => (u₀ n z : Matrix2)) O ∧
              (∀ z, ∀ hz : z ∈ O, ∀ j,
                fderiv ℝ (fun y => (u₀ n y : Matrix2)) z (e₄ j) =
                  (u₀ n z : Matrix2) * matrixRead (F₀ (ψ n) j z) -
                    matrixRead (W n j ⟨z,Metric.ball_subset_closedBall hz⟩) *
                      (u₀ n z : Matrix2)) ∧
              ∀ᵐ z ∂(Flat O), ∀ j, fderiv ℝ (fun y => (u₀ n y : Matrix2)) z (e₄ j) =
                (vs (ψ n)).2.1 j z) ∧
            ∃ ε : ℝ, |ε| = 1 ∧
              let vol := fun z => Real.sqrt (H z).det
              let Z := fun j n (z : E4) => if hz : z ∈ K₀ then W n j ⟨z,hz⟩ else 0
              T ⊆ Ball ∧
              Metric.closedBall (0 : E4) (r / 4) ⊆ {z : E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} ∧
              H 0 = 1 ∧ vol 0 = 1 ∧ ContDiffOn ℝ ∞ H T ∧ ContDiffOn ℝ ∞ vol T ∧
              (∀ z ∈ T, (H z).PosDef ∧ 0 < vol z) ∧
              ∃ (ρ₄ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
                (∀ q : Quaternion ℝ,
                  ρ₄ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
                  ρ₄ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
                  ρ₄ q 1 0 = -star (ρ₄ q 0 1) ∧ ρ₄ q 1 1 = star (ρ₄ q 0 0)) ∧
                (∀ A : Matrix2, φ A =
                  (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) ∧
                (∀ q, φ (ρ₄ q) = q) ∧
                (∀ q r, ρ₄ (q * r) = ρ₄ q * ρ₄ r) ∧
                (∀ q, ρ₄ (star q) = star (ρ₄ q)) ∧
                (∀ q r, (Matrix.trace (star (ρ₄ q) * ρ₄ r)).re = 2 * ⟪q, r⟫_ℝ) ∧
                let Y := fun n z => φ (u₀ n z : Matrix2)
                let A := fun n j z => φ (matrixRead (F₀ (ψ n) j z))
                let C := fun j n z => φ (matrixRead (Z j n z))
                (∀ j, StrongReadAt 3 0 (C j)) ∧
                (∀ x ∈ T, ∀ j, StrongReadAt 3 x (C j)) ∧
                (∀ n j, ContinuousOn (A n j) T ∧ ContinuousOn (C j n) T ∧
                  ∀ z ∈ T, (A n j z).re = 0 ∧ (C j n z).re = 0) ∧
                (∀ n, ContDiffOn ℝ 1 (Y n) T ∧ ∀ z ∈ T,
                  ‖Y n z‖ = 1 ∧ ρ₄ (Y n z) = (u₀ n z : Matrix2) ∧
                  ∀ j, fderiv ℝ (Y n) z (EuclideanSpace.single j (1 : ℝ)) +
                    C j n z * Y n z = Y n z * A n j z ∧
                    ρ₄ (C j n z) = matrixRead (Z j n z)) ∧
                ∀ n, ∃ a : Fin 4 → Fin 4 → E4 → Quaternion ℝ,
                  let R := fun z i j => a i j z - a j i z + A n i z * A n j z - A n j z * A n i z
                  (∀ O : Set E4, IsOpen O → O ⊆ T →
                    ∀ i j, MemLp (a i j) 2 (volume.restrict O) ∧
                      weakSixLocalDirection O (A n j) (a i j) i) ∧
                  (∀ᵐ z ∂(volume.restrict T), ∀ p : Fin 6,
                    R z (pairFirst p) (pairSecond p) +
                      ε • (∑ q : Fin 6, physicalHodgeCoefficient (H z) p q •
                        R z (pairFirst q) (pairSecond q)) = 0) := one_physical_center_supplies_all_the_signed_quaternion_inputs_for_the_right_gauge.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalCenterSuppliesAllTheSignedQuaternionInputsForTheRightGauge
