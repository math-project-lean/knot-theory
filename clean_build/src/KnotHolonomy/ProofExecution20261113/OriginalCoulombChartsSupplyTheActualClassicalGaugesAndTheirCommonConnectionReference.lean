import KnotHolonomy.ProofExecution20261113.OriginalSelectedWindowsKeepTheSameSmoothReferenceAndAllTheirOrderedConnectionSlots
import KnotHolonomy.ProofExecution20261113.OriginalIndividualGaugesHaveTheirPointwiseClassicalEquationsOnTheOpenCore

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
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
set_option maxHeartbeats 48000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalASDRegularSourcePRO002HigherFullAxisPhysicalWeakJets
open OriginalASDRegularSourcePRO002HigherFullAxisWeakDensityTransport
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (ClosedBall)
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open OriginalOrdinaryPhysicalConnectionsHaveTheirContinuousNormalizedRowsWithTheSameSobolevJet OriginalBranchedPhysicalConnectionsHaveTheirContinuousNormalizedRowsWithTheSameSobolevJet
set_option maxHeartbeats 66000000
open OriginalSelectedWindowsKeepTheSameSmoothReferenceAndAllTheirOrderedConnectionSlots
open OriginalIndividualGaugesHaveTheirPointwiseClassicalEquationsOnTheOpenCore
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open scoped BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option maxHeartbeats 74000000

namespace KnotHolonomy.ProofExecution20261113.OriginalCoulombChartsSupplyTheActualClassicalGaugesAndTheirCommonConnectionReference

universe u

private theorem extend_closed_read
    (B : Set E4) (p : Fin 4 → (↥B →ᵇ V)) :
    ∃ g : Fin 4 → E4 → V,
      (∀ j z (hz : z ∈ B), g j z = p j ⟨z, hz⟩) ∧
      (∀ j, ContinuousOn (g j) B) ∧
      ∃ C : ℝ, ∀ j z, z ∈ B → ‖g j z‖ ≤ C := by
  classical
  let g := fun (j : Fin 4) (z : E4) =>
    if hz : z ∈ B then p j ⟨z, hz⟩ else 0
  have hval (j : Fin 4) (z : E4) (hz : z ∈ B) :
      g j z = p j ⟨z, hz⟩ := by
    exact dite_eq_left hz
  refine ⟨g, hval, ?_, ?_⟩
  · intro j
    apply continuousOn_iff_continuous_domRestrict.mpr
    have heq : B.domRestrict (g j) = fun z : ↥B => p j z := by
      funext z
      exact hval j z.val z.property
    rw [heq]
    exact (p j).continuous
  · refine ⟨∑ j, ‖p j‖, ?_⟩
    intro j z hz
    rw [hval j z hz]
    have hle : ‖p j‖ ≤ ∑ k, ‖p k‖ :=
      Finset.single_le_sum (f := fun k => ‖p k‖)
        (fun k _ => norm_nonneg _) (Finset.mem_univ j)
    exact ((p j).norm_coe_le_norm ⟨z, hz⟩).trans hle

private theorem restricted_equation
    (B O Q : Set E4) (hO : MeasurableSet O)
    (hB : O ⊆ B) (hQ : O ⊆ Q)
    (hball : O ⊆ Metric.ball (0 : E4) 1)
    (J : GaugeSecondJet) (U : E4 → SU2)
    (A a F g : Fin 4 → E4 → V)
    (p : Fin 4 → (↥B →ᵇ V))
    (hrow : ∀ᵐ z ∂μ, ∀ j, J.2.1 j z =
      (U z : Matrix2) * matrixRead (A j z) -
        matrixRead (a j z) * (U z : Matrix2))
    (hF : ∀ᵐ z ∂(Flat Q), ∀ j, F j z = A j z)
    (hp : ∀ j, ∀ᵐ z ∂(Flat B), ∀ hz : z ∈ B, p j ⟨z,hz⟩ = a j z)
    (hg : ∀ j z (hz : z ∈ B), g j z = p j ⟨z, hz⟩) :
    ∀ᵐ z ∂(Flat O), ∀ j, J.2.1 j z =
      (U z : Matrix2) * matrixRead (F j z) -
        matrixRead (g j z) * (U z : Matrix2) := by
  have hmem : ∀ᵐ z ∂(Flat O), z ∈ O :=
    ae_restrict_mem hO
  have hF' : ∀ᵐ z ∂(Flat O), ∀ j, F j z = A j z :=
    ae_mono (Measure.restrict_mono hQ le_rfl) hF
  have hp' : ∀ᵐ z ∂(Flat O), ∀ j, ∀ hz : z ∈ B, p j ⟨z,hz⟩ = a j z :=
    ae_mono (Measure.restrict_mono hB le_rfl) (ae_all_iff.mpr hp)
  have hrow' : ∀ᵐ z ∂(Flat O), ∀ j, J.2.1 j z =
      (U z : Matrix2) * matrixRead (A j z) -
        matrixRead (a j z) * (U z : Matrix2) :=
    ae_mono (Measure.restrict_mono hball le_rfl) hrow
  filter_upwards [hmem, hF', hp', hrow'] with z hz hf hchanged heq
  intro j
  have hgj : g j z = a j z :=
    (hg j z (hB hz)).trans (hchanged j (hB hz))
  rw [hf j, hgj]
  exact heq j

private theorem joint_bound
    (O B Q : Set E4) (hB : O ⊆ B) (hQ : O ⊆ Q)
    (F g : Fin 4 → E4 → V)
    (hF : ∃ C : ℝ, 0 ≤ C ∧ ∀ j z, z ∈ Q → ‖F j z‖ ≤ C)
    (hg : ∃ D : ℝ, ∀ j z, z ∈ B → ‖g j z‖ ≤ D) :
    ∃ M : ℝ, ∀ j z, z ∈ O → ‖F j z‖ ≤ M ∧ ‖g j z‖ ≤ M := by
  obtain ⟨C, _, hC⟩ := hF
  obtain ⟨D, hD⟩ := hg
  refine ⟨max C D, ?_⟩
  intro j z hz
  exact ⟨(hC j z (hQ hz)).trans (le_max_left _ _),
    (hD j z (hB hz)).trans (le_max_right _ _)⟩

private theorem classical_sample
    (J : GaugeSecondJet) (U : E4 → SU2)
    (A a F : Fin 4 → E4 → V) :
    let e := S4StereographicMetric.basis
    let Q := Metric.closedBall (0 : E4) (1/4)
    let B := Metric.closedBall (0 : E4) (1/8)
    let O := Metric.ball (0 : E4) (1/8)
    ∀ (p : Fin 4 → (↥B →ᵇ V)),
      weakMatrixSecond J →
      ((fun z => J.1 z) =ᵐ[μ] fun z => (U z : Matrix2)) →
      (∀ᵐ z ∂μ, ∀ j, J.2.1 j z =
        (U z : Matrix2) * matrixRead (A j z) -
          matrixRead (a j z) * (U z : Matrix2)) →
      (∀ j, ContinuousOn (F j) Q) →
      (∀ᵐ z ∂(Flat Q), ∀ j, F j z = A j z) →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ j z, z ∈ Q → ‖F j z‖ ≤ C) →
      (∀ j, ∀ᵐ z ∂(Flat B), ∀ hz : z ∈ B, p j ⟨z,hz⟩ = a j z) →
      ∃ w : E4 → SU2,
        (w =ᵐ[Flat O] U) ∧
        ContDiffOn ℝ 1 (fun z => (w z : Matrix2)) O ∧
        (∀ z, ∀ hz : z ∈ O, ∀ j,
          fderiv ℝ (fun y => (w y : Matrix2)) z (e j) =
            (w z : Matrix2) * matrixRead (F j z) -
              matrixRead (p j ⟨z,Metric.ball_subset_closedBall hz⟩) * (w z : Matrix2)) ∧
        ∀ᵐ z ∂(Flat O), ∀ j, fderiv ℝ (fun y => (w y : Matrix2)) z (e j) =
          J.2.1 j z := by
  intro e Q B O p hweak hbase hrow hcont hF hbound hp
  have hO : IsOpen O := Metric.isOpen_ball
  have hB : O ⊆ B := Metric.ball_subset_closedBall
  have hQ : O ⊆ Q :=
    hB.trans (Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ)/8 ≤ 1/4))
  have hball : O ⊆ Metric.ball (0 : E4) 1 :=
    Metric.ball_subset_ball (by norm_num : (1 : ℝ)/8 ≤ 1)
  obtain ⟨g, hval, hg, hgbound⟩ := extend_closed_read B p
  have hboth (j : Fin 4) : ContinuousOn (F j) O ∧ ContinuousOn (g j) O :=
    ⟨(hcont j).mono hQ, (hg j).mono hB⟩
  have hb := joint_bound O B Q hB hQ F g hbound hgbound
  have hlocal := restricted_equation B O Q hO.measurableSet hB hQ hball
    J U A a F g p hrow hF hp hval
  obtain ⟨w, hw, hdiff, hpoint, hjet⟩ :=
    one_special_unitary_representative_of_the_actual_weak_gauge_satisfies_the_full_classical_equation_at_every_interior_point
      O J U F g hO hball hweak hbase hboth hb hlocal
  refine ⟨w, hw, hdiff, ?_, hjet⟩
  intro z hz j
  rw [hpoint z hz j, hval j z (hB hz)]


theorem every_selected_sample_has_the_same_original_continuous_coefficient_and_classical_gauge_in_its_actual_normalization :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let e := S4StereographicMetric.basis
    let b := stdOrthonormalBasis ℝ V
    let W := Metric.ball (0 : E4) (1/2)
    let Q := Metric.closedBall (0 : E4) (1/4)
    S.GeometryConditions → 0 < ν →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A : ℕ → Fin 4 → E4 → V)
      (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4),
      let A₀ := fun (n : ℕ) (j : Fin 4) (z : E4) =>
        t • ∑ k : Fin 4, (L (e j)).ofLp k • A n k (α z)
      SameOriginalChartRows S x i R A →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' ClosedBall ⊆ Metric.ball (ctr i) R →
      let B := Metric.closedBall (0 : E4) (1/8)
      let O := Metric.ball (0 : E4) (1/8)
      ∀ (ψ : ℕ → ℕ) (J : ℕ → GaugeSecondJet) (U : ℕ → E4 → SU2)
        (a : ℕ → Fin 4 → E4 → V) (p : ℕ → Fin 4 → (↥B →ᵇ V)),
        (∀ n, weakMatrixSecond (J n) ∧
          ((fun z => (J n).1 z) =ᵐ[μ] fun z => (U n z : Matrix2)) ∧
          (∀ᵐ z ∂μ, ∀ j, (J n).2.1 j z = (U n z : Matrix2) * matrixRead (A₀ n j z) -
            matrixRead (a n j z) * (U n z : Matrix2))) →
        (∀ n j, ∀ᵐ z ∂(Flat B), ∀ hz : z ∈ B, p n j ⟨z,hz⟩ = a (ψ n) j z) →
        ∃ (r : Fin 4 → E4 → V) (F : ℕ → Fin 4 → E4 → V) (u₀ : ℕ → E4 → SU2),
          (∀ j, ContDiffOn ℝ ∞ (r j) W) ∧
          (∀ n, (∀ j, ContinuousOn (F n j) Q) ∧
            (∀ᵐ z ∂(Flat Q), ∀ j, F n j z = A₀ n j z) ∧
            ∃ J₀ : List (Fin 4) → Lp (FullRead 1) 2 (Flat W),
              OrderedWeakJets W (S.order - 1) J₀ ∧
              ∀ᵐ z ∂(Flat W), ∀ j (c : Fin Colors),
                (J₀ [] z).ofLp (![j], c) = b.repr (A₀ n j z - r j z) c) ∧
          ∀ n, (u₀ n =ᵐ[Flat O] U (ψ n)) ∧
            ContDiffOn ℝ 1 (fun z => (u₀ n z : Matrix2)) O ∧
            (∀ z, ∀ hz : z ∈ O, ∀ j,
              fderiv ℝ (fun y => (u₀ n y : Matrix2)) z (e j) =
                (u₀ n z : Matrix2) * matrixRead (F (ψ n) j z) -
                  matrixRead (p n j ⟨z,Metric.ball_subset_closedBall hz⟩) * (u₀ n z : Matrix2)) ∧
            ∀ᵐ z ∂(Flat O), ∀ j, fderiv ℝ (fun y => (u₀ n y : Matrix2)) z (e j) =
              (J (ψ n)).2.1 j z := by
  intro K disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro P I C χ ctr e b W Q hG hν x i R A L t α A₀ hrows ht hα hs B O ψ J U a p hweak hp
  obtain ⟨r, hr, hslots⟩ :=
    each_chosen_affine_window_has_one_smooth_reference_and_the_actual_continuous_read_for_every_original_sample
      S hG hν x i R A L t α hrows ht hα hs
  have hcontinuous (n : ℕ) :
      ∃ f : Fin 4 → E4 → V,
        (∀ j, ContinuousOn (f j) Q) ∧
        (∀ᵐ z ∂(Flat Q), ∀ j, f j z = A₀ n j z) ∧
        ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ j z, z ∈ Q → ‖f j z‖ ≤ C₀ :=
    (hslots n).2
  let F := fun n => Classical.choose (hcontinuous n)
  have hF (n : ℕ) :
      (∀ j, ContinuousOn (F n j) Q) ∧
      (∀ᵐ z ∂(Flat Q), ∀ j, F n j z = A₀ n j z) ∧
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ j z, z ∈ Q → ‖F n j z‖ ≤ C₀ :=
    Classical.choose_spec (hcontinuous n)
  have hrepresentative (n : ℕ) :
      ∃ w : E4 → SU2,
        (w =ᵐ[Flat O] U (ψ n)) ∧
        ContDiffOn ℝ 1 (fun z => (w z : Matrix2)) O ∧
        (∀ z, ∀ hz : z ∈ O, ∀ j,
          fderiv ℝ (fun y => (w y : Matrix2)) z (e j) =
            (w z : Matrix2) * matrixRead (F (ψ n) j z) -
              matrixRead (p n j ⟨z,Metric.ball_subset_closedBall hz⟩) * (w z : Matrix2)) ∧
        ∀ᵐ z ∂(Flat O), ∀ j, fderiv ℝ (fun y => (w y : Matrix2)) z (e j) =
          (J (ψ n)).2.1 j z := by
    obtain ⟨hsecond, hU, hrow⟩ := hweak (ψ n)
    obtain ⟨hcont, heq, hbound⟩ := hF (ψ n)
    exact classical_sample (J (ψ n)) (U (ψ n)) (A₀ (ψ n)) (a (ψ n))
      (F (ψ n)) (p n) hsecond hU hrow hcont heq hbound (hp n)
  let u₀ := fun n => Classical.choose (hrepresentative n)
  refine ⟨r, F, u₀, hr, ?_, ?_⟩
  · intro n
    exact ⟨(hF n).1, (hF n).2.1, (hslots n).1⟩
  · intro n
    exact Classical.choose_spec (hrepresentative n)

end KnotHolonomy.ProofExecution20261113.OriginalCoulombChartsSupplyTheActualClassicalGaugesAndTheirCommonConnectionReference
