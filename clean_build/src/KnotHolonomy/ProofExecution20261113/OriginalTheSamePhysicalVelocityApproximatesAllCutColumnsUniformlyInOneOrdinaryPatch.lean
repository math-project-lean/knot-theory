import KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryCenterHasOneNeighborhoodOfTrueNormalizedFrameDerivativesForAllCores
import KnotHolonomy.ProofExecution20261113.OriginalTheSameContinuousReadingsActOnActualVelocitiesAndRecoverEverySmoothCorePointwise
import KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryWindowReadsTheSameNativeDerivativeAndTheDenseConfigurationValuesTogether
import KnotHolonomy.ProofExecution20261113.OriginalTheDenseCoreDeterminesTheUniformReadingAlongEveryMovingLoopVelocity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open KnotHolonomy.FullContracts20261013.CobordismPerturbations (ConnectionCore coreConnection)
open B2853ActualLoopImageCutoffs
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open private complementFrameDomain_cover from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalTheActualNormalizedLoopColumnsReadTheSameReferenceAndEveryCoreIncrement
open OriginalTheNormalizedLoopFrameReadsTheTrueReferenceDerivativeAndEveryCoreInTheSameCoordinates
set_option maxHeartbeats 67000000
set_option maxRecDepth 55000
set_option synthInstance.maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalOrdinaryNativeConnectionHasItsActualCoordinateCoefficient
open OriginalTheSameContinuousReadingsActOnActualVelocitiesAndRecoverEverySmoothCorePointwise
open private reference_on_target simultaneous_samples inverse_chart_velocity from
  KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryWindowReadsTheSameNativeDerivativeAndTheDenseConfigurationValuesTogether
open private actual_matrix_linear from
  KnotHolonomy.ProofExecution20261113.OriginalTheDenseCoreDeterminesTheUniformReadingAlongEveryMovingLoopVelocity
open OriginalEveryOrdinaryCenterHasOneNeighborhoodOfTrueNormalizedFrameDerivativesForAllCores
set_option maxHeartbeats 116000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalVelocityApproximatesAllCutColumnsUniformlyInOneOrdinaryPatch

universe u

variable {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}

/-- Pull the common frame neighborhood back once. Continuity of the
inverse chart is needed only on its actual target. -/
private theorem restrict_window
    (S : ASDSetup.Raw.{u} disk ν omega) (a : P S) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let χ := extChartAt (𝓡 4) a
    ∀ (D : Set E4) (W : Set (P S)),
      IsOpen D → χ a ∈ D → D ⊆ χ.target →
      IsOpen W → a ∈ W →
      ∃ H : Set E4, IsOpen H ∧ χ a ∈ H ∧ H ⊆ D ∧ MapsTo χ.symm H W := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro χ D W ho hc htarget hw ha
  have hcont : ContinuousOn χ.symm D :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) a).mono htarget
  have hmem : χ.symm (χ a) ∈ W := by
    rw [χ.left_inv (mem_extChartAt_source a)]
    exact ha
  refine ⟨D ∩ χ.symm ⁻¹' W, hcont.isOpen_inter_preimage ho hw,
    ⟨hc, hmem⟩, inter_subset_left, ?_⟩
  intro z hz
  exact hz.2

/-- Restriction preserves the common exceptional set of the countable
family. Form the sums only after the continuous samples are selected. -/
private theorem continuous_rows_on_subwindow
    (D H U : Set E4) (hHD : H ⊆ D) (hDU : D ⊆ U)
    (r : Fin 4 → E4 → V)
    (hr : ∀ j, ContDiffOn ℝ ∞ (r j) U)
    (g t : ℕ → E4 → Fin 4 → V)
    (hg : ∀ n, ContinuousOn (g n) D)
    (ht : ∀ n, g n =ᵐ[(volume : Measure E4).restrict D] t n) :
    let B := fun n j z => r j z + g n z j
    (∀ n j, ContinuousOn (B n j) H) ∧
    (∀ᵐ z ∂(volume : Measure E4).restrict H,
      ∀ n j, r j z + t n z j = B n j z) ∧
    (∀ z (v : E4) n, (∑ j : Fin 4, v j • B n j z) =
      (∑ j : Fin 4, v j • r j z) + ∑ j : Fin 4, v j • g n z j) := by
  intro B
  obtain ⟨hB, heq⟩ := simultaneous_samples D U hDU r hr g t hg ht
  refine ⟨fun n j => (hB n j).mono hHD, ?_, ?_⟩
  · exact ae_restrict_of_ae_restrict_of_subset hHD heq
  intro z v n
  simp only [B, smul_add, Finset.sum_add_distrib]

/-- The two frames use different coordinates on the same fiber.
The base-set hypothesis identifies the total inverse with the inverse
of the actual unitary isometry at this point. -/
private theorem exact_distance_in_both_frames
    (S : ASDSetup.Raw.{u} disk ν omega) (a b p : P S) :
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    let T := trivializationAt V (ASDAdjoint.Fiber E) a
    let U := normalizedActualAdjointFrame E b p
    p ∈ T.baseSet →
    ∀ (w : ASDAdjoint.Fiber E p) (y : V),
      ‖U w - U (T.symm p y)‖ = ‖T.continuousLinearMapAt ℝ p w - y‖ := by
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  intro T U hbase w y
  let R := AdjointUnitaryFrame.frameIsometry E J a p hbase
  have hforward : T.continuousLinearMapAt ℝ p w = R w :=
    T.continuousLinearMapAt_apply_of_mem ℝ hbase w
  have hbackward : T.symm p y = R.symm y := by
    rw [← T.symmL_apply (R := ℝ) hbase y]
    exact T.symmL_apply (R := ℝ) hbase y
  rw [hforward, hbackward, ← map_sub, U.norm_map]
  calc
    ‖w - R.symm y‖ = ‖R (w - R.symm y)‖ := (R.norm_map _).symm
    _ = ‖R w - y‖ := by rw [map_sub, R.apply_symm_apply]

/-- Cancel the common reference before passing from the adjoint norm
to the matrix norm. The operator norm is independent of the center
and of the direction and sample. -/
private theorem matrix_error
    (L : V →L[ℝ] Matrix2)
    (hL : ∀ z, L z = ASDAdjoint.modelMatrix z)
    (r s t : V) (C M δ : ℝ)
    (h : ‖s - t‖ ≤ C * M * δ) :
    ‖ASDAdjoint.modelMatrix (r + s) - ASDAdjoint.modelMatrix (r + t)‖ ≤
      ‖L‖ * C * M * δ := by
  rw [← hL, ← hL, ← map_sub, add_sub_add_left_eq_sub]
  calc
    ‖L (s - t)‖ ≤ ‖L‖ * ‖s - t‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (C * M * δ) := mul_le_mul_of_nonneg_left h (norm_nonneg L)
    _ = ‖L‖ * C * M * δ := by simp only [mul_assoc]


theorem the_one_ordinary_neighborhood_supplies_both_reference_derivatives_and_a_uniform_core_error :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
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
    let b₀ := ASDDomains.coefficientBasis
    let phys := fun (x : S.Configuration) H => ASDDomains.PhysicalRealization E J S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 (S.order - 1)
      (fun _ => 1) x H
    S.GeometryConditions → ∀ (a : P) (R : ℝ),
    let χ := extChartAt (𝓡 4) a
    let T := trivializationAt V (ASDAdjoint.Fiber E) a
    let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
    let c := χ a
    let read := fun (H : ASDAdjoint.CovariantTensor E 1) z (j : Fin 4) =>
      ∑ l, CovariantWeakSobolev.tensorCoefficient V b₀ H a ![j] l z • b₀ l
    0 < R → Metric.closedBall c R ⊆ U →
    ∀ (x : ℕ → S.Configuration) (A : ℕ → Fin 4 → E4 → V)
      (r : Fin 4 → E4 → V) (h : ℕ → ASDAdjoint.CovariantTensor E 1),
      (∀ n, phys (x n) (h n)) →
      (∀ j, ContDiffOn ℝ ∞ (r j) U) →
      (∀ z ∈ U, ∀ j (k l : Fin ASDDomains.coefficientDimension),
        b₀.repr (bracket (r j z) (b₀ l)) k =
          CovariantWeakSobolev.connectionCoefficient V S.nativeAdjoint.val b₀ a j k l z) →
      A = (fun n j z => r j z + read (h n) z j) →
      ∃ (D : Set E4) (B : ℕ → Fin 4 → E4 → V)
        (X : Atom S) (θ : P → ℝ) (C : ℝ),
        let U₁ := normalizedActualAdjointFrame E X.frameChart
        IsOpen D ∧ c ∈ D ∧ D ⊆ Metric.ball c R ∧ 0 ≤ C ∧
        MapsTo χ.symm D (complementFrameDomain E X.frameChart) ∧
        (∀ j, ASDConfiguration.SmoothSection E (cutColumn E X.frameChart θ j)) ∧
        (∀ z ∈ D, θ =ᶠ[𝓝 (χ.symm z)] (fun _ => 1)) ∧
        (∀ n j, ContinuousOn (B n j) D) ∧
        (∀ᵐ z ∂(volume : Measure E4).restrict D, ∀ n j, A n j z = B n j z) ∧
        ∀ z ∈ D, ∀ v : E4,
          let p := χ.symm z
          let u := mfderiv 𝓘(ℝ, E4) (𝓡 4) χ.symm z
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
          ∃ (r₀ r₁ : V) (d : ℕ → V),
            (∀ n, (∑ j : Fin 4, v j • B n j z) = r₀ + d n) ∧
            (∀ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y →
              let s := fun w => T.continuousLinearMapAt ℝ (χ.symm w) (Y (χ.symm w))
              DifferentiableAt ℝ s z ∧ fderiv ℝ s z v + bracket r₀ (s z) =
                T.continuousLinearMapAt ℝ p (S.nativeAdjoint.val Y p u)) ∧
            (∀ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y →
              let s := fun q => U₁ q (Y q)
              ContMDiffAt (𝓡 4) 𝓘(ℝ, V) ∞ s p ∧
              mvfderiv (𝓡 4) s p u + bracket r₁ (s p) = U₁ p (S.nativeAdjoint.val Y p u)) ∧
            ∀ (n : ℕ) (b : ActualCore S) (A₁ : ASDConfiguration.SmoothSU2Connection E),
              A₁.val.val = coreConnection S b →
              ‖cutColumnMatrix E X.frameChart θ A₁ p u -
                ASDAdjoint.modelMatrix (r₁ + U₁ p (T.symm p (d n)))‖ ≤
                C * (∑ j : Fin 4, ‖v j‖) * dist (actualCoreOf S b) (x n) := by
  intro Knot disk ν omega S G E J P b₀ phys hg a R χ T U c read hR hU x A r h hphys hr hentry hA
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  let ms : MeasurableSpace P := borel _
  obtain ⟨D, C, f, ho, hc, hsub, hC, hcont, hagree, _, hvelocity⟩ :=
    every_actual_smooth_core_reading_on_the_open_window_is_the_continuous_representative_in_each_tangent_direction
      S hg a R hR hU
  obtain ⟨X, W, θ, hw, ha, hframe, hcols, hone, hnormalized⟩ :=
    one_smooth_cutoff_and_normalized_frame_read_the_actual_reference_and_all_cores_around_every_center
      S a
  have hDU : D ⊆ U :=
    hsub.trans (Metric.ball_subset_closedBall.trans hU)
  have htarget : D ⊆ χ.target := fun z hz => (hDU hz).1
  obtain ⟨H, hH, hcH, hHD, hmap⟩ :=
    restrict_window S a D W ho hc htarget hw ha
  have hsample (n : ℕ) :
      f (x n) =ᵐ[(volume : Measure E4).restrict D] read (h n) :=
    (hagree (x n) (h n) (hphys n)).1
  let B := fun n j z => r j z + f (x n) z j
  obtain ⟨hB, heq, hsum⟩ :=
    continuous_rows_on_subwindow D H U hHD hDU r hr
      (fun n => f (x n)) (fun n => read (h n))
      (fun n => hcont (x n)) hsample
  obtain ⟨L, hL⟩ := actual_matrix_linear
  have hbound : 0 ≤ ‖L‖ * C := mul_nonneg (norm_nonneg L) hC
  refine ⟨H, B, X, θ, ‖L‖ * C, ?_⟩
  intro U₁
  refine ⟨hH, hcH, hHD.trans hsub, hbound, ?_, hcols, ?_, hB, ?_, ?_⟩
  · intro z hz
    exact hframe (hmap hz)
  · intro z hz
    exact hone _ (hmap hz)
  · rw [hA]
    exact heq
  intro z hz v p u
  have hzD : z ∈ D := hHD hz
  have hzU : z ∈ U := hDU hzD
  have hp : p ∈ W := hmap hz
  have hbase : p ∈ T.baseSet := hzU.2
  let F := fun y : S.Configuration => ∑ j : Fin 4, v j • f y z j
  let d := fun n => F (x n)
  let r₀ := ∑ j : Fin 4, v j • r j z
  obtain ⟨r₁, hderiv, _, hcore⟩ := hnormalized p hp u
  refine ⟨r₀, r₁, d, hsum z v, reference_on_target S a r hentry z hzU v,
    hderiv, ?_⟩
  intro n b A₁ hA₁
  have hu : (∑ j : Fin 4, v j • chartFrame a z j) = u :=
    inverse_chart_velocity a z v
  have hactual := (hvelocity z hzD v).1 b
  rw [hu] at hactual
  let w := b.val.val p ![u]
  have hread : F (actualCoreOf S b) = T.continuousLinearMapAt ℝ p w :=
    hactual
  have hdist :
      ‖U₁ p w - U₁ p (T.symm p (d n))‖ ≤
        C * (∑ j : Fin 4, ‖v j‖) * dist (actualCoreOf S b) (x n) := by
    calc
      _ = ‖T.continuousLinearMapAt ℝ p w - d n‖ :=
        exact_distance_in_both_frames S a X.frameChart p hbase w (d n)
      _ = ‖F (actualCoreOf S b) - F (x n)‖ := by rw [hread]
      _ ≤ _ := (hvelocity z hzD v).2 (actualCoreOf S b) (x n)
  have hmatrix : cutColumnMatrix E X.frameChart θ A₁ p u =
      ASDAdjoint.modelMatrix (r₁ + U₁ p w) :=
    hcore b A₁ hA₁
  rw [hmatrix]
  exact matrix_error L hL r₁ (U₁ p w) (U₁ p (T.symm p (d n)))
    C (∑ j : Fin 4, ‖v j‖) (dist (actualCoreOf S b) (x n)) hdist

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalVelocityApproximatesAllCutColumnsUniformlyInOneOrdinaryPatch
