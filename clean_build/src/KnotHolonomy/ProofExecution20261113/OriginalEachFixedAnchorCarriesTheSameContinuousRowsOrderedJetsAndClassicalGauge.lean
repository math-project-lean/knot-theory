import KnotHolonomy.ProofExecution20261113.OriginalCoulombChartsSupplyTheActualClassicalGaugesAndTheirCommonConnectionReference

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Function MeasureTheory Manifold Bundle
open Module hiding Flat
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates (FullRead Colors)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (E4 Flat OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherFullAxisPhysicalWeakJets
open OriginalASDRegularSourcePRO002HigherFullAxisWeakDensityTransport
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (ClosedBall)
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open OriginalOrdinaryPhysicalConnectionsHaveTheirContinuousNormalizedRowsWithTheSameSobolevJet OriginalBranchedPhysicalConnectionsHaveTheirContinuousNormalizedRowsWithTheSameSobolevJet
open OriginalSelectedWindowsKeepTheSameSmoothReferenceAndAllTheirOrderedConnectionSlots
open OriginalIndividualGaugesHaveTheirPointwiseClassicalEquationsOnTheOpenCore
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open scoped BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option maxHeartbeats 130000000
open OriginalCoulombChartsSupplyTheActualClassicalGaugesAndTheirCommonConnectionReference

namespace KnotHolonomy.ProofExecution20261113.OriginalEachFixedAnchorCarriesTheSameContinuousRowsOrderedJetsAndClassicalGauge

universe u v

private theorem simultaneous_readings_on_every_subwindow
    (O B Q : Set E4)
    (hO : MeasurableSet O) (hB : O ⊆ B) (hQ : O ⊆ Q)
    (e : Fin 4 → E4)
    (ψ : ℕ → ℕ)
    (v : ℕ → GaugeSecondJet)
    (U₁ u₀ : ℕ → E4 → SU2)
    (A F₀ a : ℕ → Fin 4 → E4 → V)
    (F : ℕ → Fin 4 → (↥B →ᵇ V))
    (hcont : ∀ n j, ContinuousOn (F₀ n j) Q)
    (hcoeff : ∀ n, ∀ᵐ z ∂(Flat Q), ∀ j, F₀ n j z = A n j z)
    (hread : ∀ n j, ∀ᵐ z ∂(Flat B),
      ∀ hz : z ∈ B, F n j ⟨z,hz⟩ = a (ψ n) j z)
    (hgauge : ∀ n,
      (u₀ n =ᵐ[Flat O] U₁ (ψ n)) ∧
      ContDiffOn ℝ 1 (fun z => (u₀ n z : Matrix2)) O ∧
      (∀ z, ∀ hz : z ∈ O, ∀ j,
        fderiv ℝ (fun y => (u₀ n y : Matrix2)) z (e j) =
          (u₀ n z : Matrix2) * matrixRead (F₀ (ψ n) j z) -
            matrixRead (F n j ⟨z,hB hz⟩) * (u₀ n z : Matrix2)) ∧
      ∀ᵐ z ∂(Flat O), ∀ j, fderiv ℝ (fun y => (u₀ n y : Matrix2)) z (e j) =
        (v (ψ n)).2.1 j z) :
    ∀ T : Set E4, T ⊆ O →
      (∀ n j, ContinuousOn (F₀ n j) T) ∧
      (∀ n, ContDiffOn ℝ 1 (fun z => (u₀ n z : Matrix2)) T) ∧
      ∀ᵐ z ∂(Flat T), ∀ n,
        u₀ n z = U₁ (ψ n) z ∧
        ∀ j, F₀ n j z = A n j z ∧
          (∀ hz : z ∈ B, F n j ⟨z,hz⟩ = a (ψ n) j z) ∧
          fderiv ℝ (fun y => (u₀ n y : Matrix2)) z (e j) =
            (v (ψ n)).2.1 j z ∧
          (v (ψ n)).2.1 j z =
            (u₀ n z : Matrix2) * matrixRead (F₀ (ψ n) j z) -
              matrixRead (a (ψ n) j z) * (u₀ n z : Matrix2) := by
  intro T hT
  have hTQ : T ⊆ Q := hT.trans hQ
  refine ⟨fun n j => (hcont n j).mono hTQ, fun n => (hgauge n).2.1.mono hT, ?_⟩
  apply ae_restrict_of_ae_restrict_of_subset hT
  apply ae_all_iff.mpr
  intro n
  have hA : ∀ᵐ z ∂(Flat O), ∀ j, F₀ n j z = A n j z :=
    ae_restrict_of_ae_restrict_of_subset hQ (hcoeff n)
  have hF : ∀ᵐ z ∂(Flat O), ∀ j, ∀ hz : z ∈ B,
      F n j ⟨z,hz⟩ = a (ψ n) j z :=
    ae_restrict_of_ae_restrict_of_subset hB (ae_all_iff.mpr (hread n))
  obtain ⟨hu, _, heq, hd⟩ := hgauge n
  filter_upwards [ae_restrict_mem hO, hu, hA, hF, hd] with z hz hu' hA' hF' hd'
  refine ⟨hu', ?_⟩
  intro j
  refine ⟨hA' j, hF' j, hd' j, ?_⟩
  have hpoint := heq z hz j
  rw [hF' j (hB hz)] at hpoint
  exact (hd' j).symm.trans hpoint

private theorem ordered_slots_on_the_continuous_representative
    (W Q : Set E4) (hQW : Q ⊆ W)
    (k : ℕ) (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
    (r : Fin 4 → E4 → V)
    (A F₀ : ℕ → Fin 4 → E4 → V)
    (hrows : ∀ n,
      (∀ j, ContinuousOn (F₀ n j) Q) ∧
      (∀ᵐ z ∂(Flat Q), ∀ j, F₀ n j z = A n j z) ∧
      ∃ J₀ : List (Fin 4) → Lp (FullRead 1) 2 (Flat W),
        OrderedWeakJets W k J₀ ∧
        ∀ᵐ z ∂(Flat W), ∀ j (c : Fin Colors),
          (J₀ [] z).ofLp (![j], c) = b.repr (A n j z - r j z) c) :
    ∃ J₀ : ℕ → List (Fin 4) → Lp (FullRead 1) 2 (Flat W),
      ∀ n,
        (∀ j, ContinuousOn (F₀ n j) Q) ∧
        (∀ᵐ z ∂(Flat Q), ∀ j, F₀ n j z = A n j z) ∧
        OrderedWeakJets W k (J₀ n) ∧
        (∀ᵐ z ∂(Flat W), ∀ j (c : Fin Colors),
          (J₀ n [] z).ofLp (![j], c) = b.repr (A n j z - r j z) c) ∧
        (∀ᵐ z ∂(Flat Q), ∀ j (c : Fin Colors),
          (J₀ n [] z).ofLp (![j], c) = b.repr (F₀ n j z - r j z) c) := by
  let J₀ := fun n => Classical.choose (hrows n).2.2
  have hslots (n : ℕ) :
      OrderedWeakJets W k (J₀ n) ∧
      ∀ᵐ z ∂(Flat W), ∀ j (c : Fin Colors),
        (J₀ n [] z).ofLp (![j], c) = b.repr (A n j z - r j z) c :=
    Classical.choose_spec (hrows n).2.2
  refine ⟨J₀, ?_⟩
  intro n
  obtain ⟨hc, ha, _⟩ := hrows n
  obtain ⟨ho, he⟩ := hslots n
  refine ⟨hc, ha, ho, he, ?_⟩
  have heQ : ∀ᵐ z ∂(Flat Q), ∀ j (c : Fin Colors),
      (J₀ n [] z).ofLp (![j], c) = b.repr (A n j z - r j z) c :=
    ae_restrict_of_ae_restrict_of_subset hQW he
  filter_upwards [ha, heQ] with z hz hj
  intro j c
  rw [hz j]
  exact hj j c

private theorem the_common_reference_cancels_for_every_pair
    (W Q : Set E4)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
    (r : Fin 4 → E4 → V)
    (A F₀ : ℕ → Fin 4 → E4 → V)
    (J₀ : ℕ → List (Fin 4) → Lp (FullRead 1) 2 (Flat W))
    (ha : ∀ n, ∀ᵐ z ∂(Flat Q), ∀ j, F₀ n j z = A n j z)
    (hjet : ∀ n, ∀ᵐ z ∂(Flat Q), ∀ j (c : Fin Colors),
      (J₀ n [] z).ofLp (![j], c) = b.repr (F₀ n j z - r j z) c) :
    ∀ᵐ z ∂(Flat Q), ∀ m n j (c : Fin Colors),
      (J₀ m [] z).ofLp (![j], c) - (J₀ n [] z).ofLp (![j], c) =
        b.repr (F₀ m j z - F₀ n j z) c ∧
      b.repr (F₀ m j z - F₀ n j z) c =
        b.repr (A m j z - A n j z) c := by
  have hrows : ∀ᵐ z ∂(Flat Q), ∀ n j, F₀ n j z = A n j z :=
    ae_all_iff.mpr ha
  have hjets : ∀ᵐ z ∂(Flat Q), ∀ n j (c : Fin Colors),
      (J₀ n [] z).ofLp (![j], c) = b.repr (F₀ n j z - r j z) c :=
    ae_all_iff.mpr hjet
  filter_upwards [hrows, hjets] with z hrow hslot
  intro m n j c
  constructor
  · rw [hslot m j c, hslot n j c]
    have hcancel :
        F₀ m j z - F₀ n j z = (F₀ m j z - r j z) - (F₀ n j z - r j z) := by
      abel
    rw [hcancel]
    exact congrArg (fun y : EuclideanSpace ℝ (Fin Colors) => y.ofLp c)
      (map_sub b.repr (F₀ m j z - r j z) (F₀ n j z - r j z)).symm
  · rw [hrow m j, hrow n j]

private theorem the_original_weak_derivatives_read_the_continuous_coefficients
    (Q : Set E4) (hQ : Q ⊆ Metric.ball (0 : E4) 1)
    (v : ℕ → GaugeSecondJet) (U₁ : ℕ → E4 → SU2)
    (A F₀ a : ℕ → Fin 4 → E4 → V)
    (hvalue : ∀ n, ((fun z => (v n).1 z) =ᵐ[μ] fun z => (U₁ n z : Matrix2)))
    (hderiv : ∀ n, ∀ᵐ z ∂μ, ∀ k, (v n).2.1 k z =
      (U₁ n z : Matrix2) * matrixRead (A n k z) -
        matrixRead (a n k z) * (U₁ n z : Matrix2))
    (ha : ∀ n, ∀ᵐ z ∂(Flat Q), ∀ j, F₀ n j z = A n j z) :
    ∀ᵐ z ∂(Flat Q), ∀ n,
      (v n).1 z = (U₁ n z : Matrix2) ∧
      ∀ k, (v n).2.1 k z =
        (U₁ n z : Matrix2) * matrixRead (F₀ n k z) -
          matrixRead (a n k z) * (U₁ n z : Matrix2) := by
  apply ae_all_iff.mpr
  intro n
  have hv : ∀ᵐ z ∂(Flat Q), (v n).1 z = (U₁ n z : Matrix2) :=
    ae_mono (Measure.restrict_mono hQ le_rfl) (hvalue n)
  have hd : ∀ᵐ z ∂(Flat Q), ∀ k, (v n).2.1 k z =
      (U₁ n z : Matrix2) * matrixRead (A n k z) -
        matrixRead (a n k z) * (U₁ n z : Matrix2) :=
    ae_mono (Measure.restrict_mono hQ le_rfl) (hderiv n)
  filter_upwards [hv, hd, ha n] with z hu he hz
  refine ⟨hu, ?_⟩
  intro k
  rw [hz k]
  exact he k

/-- The original connection and its ordered slots use the full sample index.
Only the classical gauge uses the subsequence, so its equation reads the
original continuous coefficient at `ψ n` and the bounded gauged row at `n`. -/
theorem every_fixed_anchor_has_one_smooth_reference_and_the_actual_continuous_rows_and_gauges :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let I₀ := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I₀ => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    S.GeometryConditions → 0 < ν →
    ∀ {I : Type v} (J : Finset I) (ζ : I → I₀)
      (α : I → E4 ≃ₜ E4) (x : ℕ → S.Configuration)
      (R : I → ℝ) (A₀ : I → ℕ → Fin 4 → E4 → V)
      (L : I → E4 ≃L[ℝ] E4) (t : I → ℝ)
      (U₁ : ↥J → ℕ → E4 → SU2) (ψ : ℕ → ℕ),
      let e := S4StereographicMetric.basis
      let b := stdOrthonormalBasis ℝ V
      let W := Metric.ball (0 : E4) (1 / 2 : ℝ)
      let Q := Metric.closedBall (0 : E4) (1 / 4 : ℝ)
      let B := Metric.closedBall (0 : E4) (1 / 8 : ℝ)
      let O := Metric.ball (0 : E4) (1 / 8 : ℝ)
      let A := fun (i : ↥J) (n : ℕ) (j : Fin 4) (z : E4) =>
        t i.val • ∑ k : Fin 4, (L i.val (e j)).ofLp k • A₀ i.val n k (α i.val z)
      ∀ (v : ↥J → ℕ → GaugeSecondJet) (a : ↥J → ℕ → Fin 4 → E4 → V)
        (F : ↥J → ℕ → Fin 4 → (↥B →ᵇ V)) (i : ↥J),
        (SameOriginalChartRows S x (ζ i.val) (R i.val) (A₀ i.val) ∧
          0 < t i.val ∧
          (∀ z, α i.val z = L i.val ((L i.val).symm (ctr (ζ i.val)) + t i.val • z)) ∧
          α i.val '' ClosedBall ⊆ Metric.ball (ctr (ζ i.val)) (R i.val)) →
        (∀ n, weakMatrixSecond (v i n) ∧
          ((fun z => (v i n).1 z) =ᵐ[μ] fun z => (U₁ i n z : Matrix2)) ∧
          ∀ᵐ z ∂μ, ∀ k, (v i n).2.1 k z =
            (U₁ i n z : Matrix2) * matrixRead (A i n k z) -
              matrixRead (a i n k z) * (U₁ i n z : Matrix2)) →
        (∀ n j, ∀ᵐ z ∂(Flat B),
          ∀ hz : z ∈ B, F i n j ⟨z,hz⟩ = a i (ψ n) j z) →
        ∃ (r : Fin 4 → E4 → V) (F₀ : ℕ → Fin 4 → E4 → V)
          (u₀ : ℕ → E4 → SU2)
          (J₀ : ℕ → List (Fin 4) → Lp (FullRead 1) 2 (Flat W)),
          (∀ j, ContDiffOn ℝ ∞ (r j) W) ∧
          (∀ n,
            (∀ j, ContinuousOn (F₀ n j) Q) ∧
            (∀ᵐ z ∂(Flat Q), ∀ j, F₀ n j z = A i n j z) ∧
            OrderedWeakJets W (S.order - 1) (J₀ n) ∧
            (∀ᵐ z ∂(Flat W), ∀ j (c : Fin Colors),
              (J₀ n [] z).ofLp (![j], c) = b.repr (A i n j z - r j z) c) ∧
            (∀ᵐ z ∂(Flat Q), ∀ j (c : Fin Colors),
              (J₀ n [] z).ofLp (![j], c) = b.repr (F₀ n j z - r j z) c)) ∧
          (∀ᵐ z ∂(Flat Q), ∀ m n j (c : Fin Colors),
              (J₀ m [] z).ofLp (![j], c) - (J₀ n [] z).ofLp (![j], c) =
                b.repr (F₀ m j z - F₀ n j z) c ∧
              b.repr (F₀ m j z - F₀ n j z) c =
                b.repr (A i m j z - A i n j z) c) ∧
          (∀ᵐ z ∂(Flat Q), ∀ n,
            (v i n).1 z = (U₁ i n z : Matrix2) ∧
            ∀ k, (v i n).2.1 k z =
              (U₁ i n z : Matrix2) * matrixRead (F₀ n k z) -
                matrixRead (a i n k z) * (U₁ i n z : Matrix2)) ∧
          (∀ n,
            (u₀ n =ᵐ[Flat O] U₁ i (ψ n)) ∧
            ContDiffOn ℝ 1 (fun z => (u₀ n z : Matrix2)) O ∧
            (∀ z, ∀ hz : z ∈ O, ∀ j,
              fderiv ℝ (fun y => (u₀ n y : Matrix2)) z (e j) =
                (u₀ n z : Matrix2) * matrixRead (F₀ (ψ n) j z) -
                  matrixRead (F i n j ⟨z,Metric.ball_subset_closedBall hz⟩) *
                    (u₀ n z : Matrix2)) ∧
            ∀ᵐ z ∂(Flat O), ∀ j, fderiv ℝ (fun y => (u₀ n y : Matrix2)) z (e j) =
              (v i (ψ n)).2.1 j z) ∧
          ∀ T : Set E4, T ⊆ O →
            (∀ n j, ContinuousOn (F₀ n j) T) ∧
            (∀ n, ContDiffOn ℝ 1 (fun z => (u₀ n z : Matrix2)) T) ∧
            ∀ᵐ z ∂(Flat T), ∀ n,
              u₀ n z = U₁ i (ψ n) z ∧
              ∀ j, F₀ n j z = A i n j z ∧
                (∀ hz : z ∈ B, F i n j ⟨z,hz⟩ = a i (ψ n) j z) ∧
                fderiv ℝ (fun y => (u₀ n y : Matrix2)) z (e j) =
                  (v i (ψ n)).2.1 j z ∧
                (v i (ψ n)).2.1 j z =
                  (u₀ n z : Matrix2) * matrixRead (F₀ (ψ n) j z) -
                    matrixRead (a i (ψ n) j z) * (u₀ n z : Matrix2) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P I₀ C χ ctr hG hν I J ζ α x R A₀ L t U₁ ψ e b W Q B O A v a F i hchart hweak hread
  obtain ⟨hrows, ht, hα, hball⟩ := hchart
  obtain ⟨r, F₀, u₀, hr, hcoeff, hgauge⟩ :=
    every_selected_sample_has_the_same_original_continuous_coefficient_and_classical_gauge_in_its_actual_normalization
      S hG hν x (ζ i.val) (R i.val) (A₀ i.val) (L i.val) (t i.val) (α i.val)
      hrows ht hα hball ψ (v i) (U₁ i) (a i) (F i) hweak hread
  have hQW : Q ⊆ W :=
    Metric.closedBall_subset_ball (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  have hOB : O ⊆ B := Metric.ball_subset_closedBall
  have hOQ : O ⊆ Q :=
    hOB.trans (Metric.closedBall_subset_closedBall
      (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4))
  obtain ⟨J₀, hJ₀⟩ :=
    ordered_slots_on_the_continuous_representative
      W Q hQW (S.order - 1) b r (A i) F₀ hcoeff
  have hpairs :=
    the_common_reference_cancels_for_every_pair W Q b r (A i) F₀ J₀
      (fun n => (hJ₀ n).2.1) (fun n => (hJ₀ n).2.2.2.2)
  have hQ : Q ⊆ Metric.ball (0 : E4) 1 :=
    Metric.closedBall_subset_ball (by norm_num : (1 / 4 : ℝ) < 1)
  have hactual :=
    the_original_weak_derivatives_read_the_continuous_coefficients Q hQ
      (v i) (U₁ i) (A i) F₀ (a i)
      (fun n => (hweak n).2.1) (fun n => (hweak n).2.2) (fun n => (hJ₀ n).2.1)
  refine ⟨r, F₀, u₀, J₀, hr, hJ₀, hpairs, hactual, hgauge, ?_⟩
  exact simultaneous_readings_on_every_subwindow
    O B Q measurableSet_ball hOB hOQ e ψ (v i)
    (U₁ i) u₀ (A i) F₀ (a i) (F i)
    (fun n => (hcoeff n).1) (fun n => (hcoeff n).2.1) hread hgauge

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let I₀ := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I₀ => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    S.GeometryConditions → 0 < ν →
    ∀ {I : Type v} (J : Finset I) (ζ : I → I₀)
      (α : I → E4 ≃ₜ E4) (x : ℕ → S.Configuration)
      (R : I → ℝ) (A₀ : I → ℕ → Fin 4 → E4 → V)
      (L : I → E4 ≃L[ℝ] E4) (t : I → ℝ)
      (U₁ : ↥J → ℕ → E4 → SU2) (ψ : ℕ → ℕ),
      let e := S4StereographicMetric.basis
      let b := stdOrthonormalBasis ℝ V
      let W := Metric.ball (0 : E4) (1 / 2 : ℝ)
      let Q := Metric.closedBall (0 : E4) (1 / 4 : ℝ)
      let B := Metric.closedBall (0 : E4) (1 / 8 : ℝ)
      let O := Metric.ball (0 : E4) (1 / 8 : ℝ)
      let A := fun (i : ↥J) (n : ℕ) (j : Fin 4) (z : E4) =>
        t i.val • ∑ k : Fin 4, (L i.val (e j)).ofLp k • A₀ i.val n k (α i.val z)
      ∀ (v : ↥J → ℕ → GaugeSecondJet) (a : ↥J → ℕ → Fin 4 → E4 → V)
        (F : ↥J → ℕ → Fin 4 → (↥B →ᵇ V)) (i : ↥J),
        (SameOriginalChartRows S x (ζ i.val) (R i.val) (A₀ i.val) ∧
          0 < t i.val ∧
          (∀ z, α i.val z = L i.val ((L i.val).symm (ctr (ζ i.val)) + t i.val • z)) ∧
          α i.val '' ClosedBall ⊆ Metric.ball (ctr (ζ i.val)) (R i.val)) →
        (∀ n, weakMatrixSecond (v i n) ∧
          ((fun z => (v i n).1 z) =ᵐ[μ] fun z => (U₁ i n z : Matrix2)) ∧
          ∀ᵐ z ∂μ, ∀ k, (v i n).2.1 k z =
            (U₁ i n z : Matrix2) * matrixRead (A i n k z) -
              matrixRead (a i n k z) * (U₁ i n z : Matrix2)) →
        (∀ n j, ∀ᵐ z ∂(Flat B),
          ∀ hz : z ∈ B, F i n j ⟨z,hz⟩ = a i (ψ n) j z) →
        ∃ (r : Fin 4 → E4 → V) (F₀ : ℕ → Fin 4 → E4 → V)
          (u₀ : ℕ → E4 → SU2)
          (J₀ : ℕ → List (Fin 4) → Lp (FullRead 1) 2 (Flat W)),
          (∀ j, ContDiffOn ℝ ∞ (r j) W) ∧
          (∀ n,
            (∀ j, ContinuousOn (F₀ n j) Q) ∧
            (∀ᵐ z ∂(Flat Q), ∀ j, F₀ n j z = A i n j z) ∧
            OrderedWeakJets W (S.order - 1) (J₀ n) ∧
            (∀ᵐ z ∂(Flat W), ∀ j (c : Fin Colors),
              (J₀ n [] z).ofLp (![j], c) = b.repr (A i n j z - r j z) c) ∧
            (∀ᵐ z ∂(Flat Q), ∀ j (c : Fin Colors),
              (J₀ n [] z).ofLp (![j], c) = b.repr (F₀ n j z - r j z) c)) ∧
          (∀ᵐ z ∂(Flat Q), ∀ m n j (c : Fin Colors),
              (J₀ m [] z).ofLp (![j], c) - (J₀ n [] z).ofLp (![j], c) =
                b.repr (F₀ m j z - F₀ n j z) c ∧
              b.repr (F₀ m j z - F₀ n j z) c =
                b.repr (A i m j z - A i n j z) c) ∧
          (∀ᵐ z ∂(Flat Q), ∀ n,
            (v i n).1 z = (U₁ i n z : Matrix2) ∧
            ∀ k, (v i n).2.1 k z =
              (U₁ i n z : Matrix2) * matrixRead (F₀ n k z) -
                matrixRead (a i n k z) * (U₁ i n z : Matrix2)) ∧
          (∀ n,
            (u₀ n =ᵐ[Flat O] U₁ i (ψ n)) ∧
            ContDiffOn ℝ 1 (fun z => (u₀ n z : Matrix2)) O ∧
            (∀ z, ∀ hz : z ∈ O, ∀ j,
              fderiv ℝ (fun y => (u₀ n y : Matrix2)) z (e j) =
                (u₀ n z : Matrix2) * matrixRead (F₀ (ψ n) j z) -
                  matrixRead (F i n j ⟨z,Metric.ball_subset_closedBall hz⟩) *
                    (u₀ n z : Matrix2)) ∧
            ∀ᵐ z ∂(Flat O), ∀ j, fderiv ℝ (fun y => (u₀ n y : Matrix2)) z (e j) =
              (v i (ψ n)).2.1 j z) ∧
          ∀ T : Set E4, T ⊆ O →
            (∀ n j, ContinuousOn (F₀ n j) T) ∧
            (∀ n, ContDiffOn ℝ 1 (fun z => (u₀ n z : Matrix2)) T) ∧
            ∀ᵐ z ∂(Flat T), ∀ n,
              u₀ n z = U₁ i (ψ n) z ∧
              ∀ j, F₀ n j z = A i n j z ∧
                (∀ hz : z ∈ B, F i n j ⟨z,hz⟩ = a i (ψ n) j z) ∧
                fderiv ℝ (fun y => (u₀ n y : Matrix2)) z (e j) =
                  (v i (ψ n)).2.1 j z ∧
                (v i (ψ n)).2.1 j z =
                  (u₀ n z : Matrix2) * matrixRead (F₀ (ψ n) j z) -
                    matrixRead (a i (ψ n) j z) * (u₀ n z : Matrix2) := every_fixed_anchor_has_one_smooth_reference_and_the_actual_continuous_rows_and_gauges.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalEachFixedAnchorCarriesTheSameContinuousRowsOrderedJetsAndClassicalGauge
