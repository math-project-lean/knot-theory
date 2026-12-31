import KnotHolonomy.ProofExecution20261113.OriginalTheSameContinuousReadingsActOnActualVelocitiesAndRecoverEverySmoothCorePointwise
import KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryWindowReadsTheSameNativeDerivativeAndTheDenseConfigurationValuesTogether
import KnotHolonomy.ProofExecution20261113.OriginalTheDenseCoreDeterminesTheUniformReadingAlongEveryMovingLoopVelocity
import KnotHolonomy.ProofExecution20261113.OriginalTheActualNormalizedLoopColumnsReadTheSameReferenceAndEveryCoreIncrement
import KnotHolonomy.ProofExecution20261113.OriginalTheNormalizedLoopFrameReadsTheTrueReferenceDerivativeAndEveryCoreInTheSameCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalVelocityApproximatesAllCutColumnsUniformlyInOneOrdinaryPatch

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
open private restrict_window continuous_rows_on_subwindow exact_distance_in_both_frames matrix_error from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalVelocityApproximatesAllCutColumnsUniformlyInOneOrdinaryPatch
open private common_reference core_reading from
  KnotHolonomy.ProofExecution20261113.OriginalTheActualNormalizedLoopColumnsReadTheSameReferenceAndEveryCoreIncrement
open private read_native_adjoint from
  KnotHolonomy.ProofExecution20261113.OriginalTheNormalizedLoopFrameReadsTheTrueReferenceDerivativeAndEveryCoreInTheSameCoordinates
set_option maxHeartbeats 274000000
set_option maxRecDepth 88000
set_option synthInstance.maxHeartbeats 3000000

namespace KnotHolonomy.ProofExecution20261113.OriginalThePrescribedAtomAndItsFixedCutoffGiveTheSameOrdinaryVelocityLimitOnEveryBufferedPatch

universe u

variable {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}

/-- The germ of the prescribed cutoff supplies both the reference matrix
and the native derivative in the prescribed frame. For a core increment
only the value of that very germ at the point is used. -/
private theorem prescribed_reference
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (p : P S) (hp : p ∈ complementFrameDomain S.bundle X.frameChart)
    (θ : P S → ℝ)
    (hcols : ∀ j, ASDConfiguration.SmoothSection S.bundle
      (cutColumn S.bundle X.frameChart θ j))
    (hone : θ =ᶠ[𝓝 p] (fun _ => 1)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let U₁ := normalizedActualAdjointFrame E X.frameChart
    ∀ u : TangentSpace (𝓡 4) p, ∃ r₁ : V,
      (∀ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y →
        let s := fun q => U₁ q (Y q)
        ContMDiffAt (𝓡 4) 𝓘(ℝ, V) ∞ s p ∧
        mvfderiv (𝓡 4) s p u + bracket r₁ (s p) =
          U₁ p (S.nativeAdjoint.val Y p u)) ∧
      ∀ (b : ActualCore S) (A₁ : ASDConfiguration.SmoothSU2Connection E),
        A₁.val.val = coreConnection S b →
        cutColumnMatrix E X.frameChart θ A₁ p u =
          ASDAdjoint.modelMatrix (r₁ + U₁ p (b.val.val p ![u])) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro U₁ u
  obtain ⟨r₁, hall⟩ := common_reference S X p θ hcols hone u
  have href : cutColumnMatrix E X.frameChart θ S.reference p u =
      ASDAdjoint.modelMatrix r₁ :=
    hall θ hcols hone
  refine ⟨r₁, read_native_adjoint S X p hp θ hcols hone u r₁ href, ?_⟩
  intro b A₁ hA₁
  have hpoint : θ p = 1 := hone.self_of_nhds
  exact core_reading S X p θ hpoint b A₁ hA₁ u r₁ href

/-- Transfer a single reading error between the ordinary and prescribed
frames. The same linear realization works at every base point. -/
private theorem prescribed_error
    (S : ASDSetup.Raw.{u} disk ν omega) (a : P S) (X : Atom S)
    (p : P S) (θ : P S → ℝ)
    (L : V →L[ℝ] Matrix2) (hL : ∀ z, L z = ASDAdjoint.modelMatrix z) :
    letI := S.completion.ambientCharts
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    let T := trivializationAt V (ASDAdjoint.Fiber E) a
    let U₁ := normalizedActualAdjointFrame E X.frameChart
    p ∈ T.baseSet →
    ∀ (u : TangentSpace (𝓡 4) p) (r₁ y : V)
      (w : ASDAdjoint.Fiber E p) (A₁ : ASDConfiguration.SmoothSU2Connection E)
      (C M δ : ℝ),
      cutColumnMatrix E X.frameChart θ A₁ p u =
        ASDAdjoint.modelMatrix (r₁ + U₁ p w) →
      ‖T.continuousLinearMapAt ℝ p w - y‖ ≤ C * M * δ →
      ‖cutColumnMatrix E X.frameChart θ A₁ p u -
        ASDAdjoint.modelMatrix (r₁ + U₁ p (T.symm p y))‖ ≤
        ‖L‖ * C * M * δ := by
  let := S.completion.ambientCharts
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  intro T U₁ hp u r₁ y w A₁ C M δ hmatrix hdist
  have htransfer : ‖U₁ p w - U₁ p (T.symm p y)‖ ≤ C * M * δ := by
    calc
      _ = ‖T.continuousLinearMapAt ℝ p w - y‖ :=
        exact_distance_in_both_frames S a X.frameChart p hp w y
      _ ≤ _ := hdist
  rw [hmatrix]
  exact matrix_error L hL r₁ (U₁ p w) (U₁ p (T.symm p y)) C M δ htransfer

/-- The matrix topology is the one used for the error estimate.
In particular no entrywise choice of a limit is required. -/
private theorem matrix_limit
    (F : ℕ → Matrix2) (M : Matrix2)
    (K : ℝ) (δ : ℕ → ℝ)
    (herr : ∀ m, ‖F m - M‖ ≤ K * δ m)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto F atTop (𝓝 M) ∧ limUnder atTop F = M := by
  have hupper : Tendsto (fun m => K * δ m) atTop (𝓝 0) := by
    simpa only [mul_zero] using hδ.const_mul K
  have hnorm : Tendsto (fun m => ‖F m - M‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun m => norm_nonneg _) herr
  have hF : Tendsto F atTop (𝓝 M) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
  exact ⟨hF, hF.limUnder_eq⟩

/-- Apply the single-core bound to arbitrary lifts of an approximating
sequence. The proposed limit depends on the configuration index only. -/
private theorem all_core_limits
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (θ : P S → ℝ) (p : P S) (x : ℕ → S.Configuration)
    (M : ℕ → Matrix2) (K : ℝ) :
    letI := S.completion.ambientCharts
    let E := S.bundle
    ∀ u : TangentSpace (𝓡 4) p,
    (∀ (n : ℕ) (b : ActualCore S) (A₁ : ASDConfiguration.SmoothSU2Connection E),
      A₁.val.val = coreConnection S b →
      ‖cutColumnMatrix E X.frameChart θ A₁ p u - M n‖ ≤
        K * dist (actualCoreOf S b) (x n)) →
    ∀ (n : ℕ) (b : ℕ → ActualCore S) (A₁ : ℕ → ASDConfiguration.SmoothSU2Connection E),
      (∀ m, (A₁ m).val.val = coreConnection S (b m)) →
      Tendsto (fun m => dist (actualCoreOf S (b m)) (x n)) atTop (𝓝 0) →
      let F := fun m => cutColumnMatrix E X.frameChart θ (A₁ m) p u
      Tendsto F atTop (𝓝 (M n)) ∧ limUnder atTop F = M n := by
  let := S.completion.ambientCharts
  intro E u herr n b A₁ hA₁ hdist F
  let δ := fun m => dist (actualCoreOf S (b m)) (x n)
  have hseq (m : ℕ) : ‖F m - M n‖ ≤ K * δ m :=
    herr n (b m) (A₁ m) (hA₁ m)
  exact matrix_limit F (M n) K δ hseq hdist

theorem the_chosen_cut_columns_read_both_native_derivatives_and_the_unique_limit_of_all_approximating_cores :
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
    ∀ (X : Atom S) (W : Set P) (θ : P → ℝ),
    IsOpen W → a ∈ W → W ⊆ complementFrameDomain E X.frameChart →
    (∀ j, ASDConfiguration.SmoothSection E (cutColumn E X.frameChart θ j)) →
    (∀ p ∈ W, θ =ᶠ[𝓝 p] (fun _ => 1)) →
    ∃ (D : Set E4) (C : ℝ),
      IsOpen D ∧ c ∈ D ∧ D ⊆ Metric.ball c R ∧ MapsTo χ.symm D W ∧ 0 ≤ C ∧
    ∀ (x : ℕ → S.Configuration) (A : ℕ → Fin 4 → E4 → V)
      (r : Fin 4 → E4 → V) (h : ℕ → ASDAdjoint.CovariantTensor E 1),
      (∀ n, phys (x n) (h n)) →
      (∀ j, ContDiffOn ℝ ∞ (r j) U) →
      (∀ z ∈ U, ∀ j (k l : Fin ASDDomains.coefficientDimension),
        b₀.repr (bracket (r j z) (b₀ l)) k =
          CovariantWeakSobolev.connectionCoefficient V S.nativeAdjoint.val b₀ a j k l z) →
      A = (fun n j z => r j z + read (h n) z j) →
      ∃ B : ℕ → Fin 4 → E4 → V,
        let U₁ := normalizedActualAdjointFrame E X.frameChart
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
            (∀ (n : ℕ) (b : ActualCore S) (A₁ : ASDConfiguration.SmoothSU2Connection E),
              A₁.val.val = coreConnection S b →
              ‖cutColumnMatrix E X.frameChart θ A₁ p u -
                ASDAdjoint.modelMatrix (r₁ + U₁ p (T.symm p (d n)))‖ ≤
                C * (∑ j : Fin 4, ‖v j‖) * dist (actualCoreOf S b) (x n)) ∧
            ∀ (n : ℕ) (b : ℕ → ActualCore S) (A₁ : ℕ → ASDConfiguration.SmoothSU2Connection E),
              (∀ m, (A₁ m).val.val = coreConnection S (b m)) →
              Tendsto (fun m => dist (actualCoreOf S (b m)) (x n)) atTop (𝓝 0) →
              let F := fun m => cutColumnMatrix E X.frameChart θ (A₁ m) p u
              let M := ASDAdjoint.modelMatrix (r₁ + U₁ p (T.symm p (d n)))
              Tendsto F atTop (𝓝 M) ∧ limUnder atTop F = M := by
  intro Knot disk ν omega S G E J P b₀ phys hg a R χ T U c read hR hU X W θ hw ha hframe hcols hone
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
  have hDU : D ⊆ U :=
    hsub.trans (Metric.ball_subset_closedBall.trans hU)
  have htarget : D ⊆ χ.target := fun z hz => (hDU hz).1
  obtain ⟨H, hH, hcH, hHD, hmap⟩ :=
    restrict_window S a D W ho hc htarget hw ha
  obtain ⟨L, hL⟩ := actual_matrix_linear
  have hbound : 0 ≤ ‖L‖ * C := mul_nonneg (norm_nonneg L) hC
  refine ⟨H, ‖L‖ * C, hH, hcH, hHD.trans hsub, hmap, hbound, ?_⟩
  intro x A r h hphys hr hentry hA
  have hsample (n : ℕ) :
      f (x n) =ᵐ[(volume : Measure E4).restrict D] read (h n) :=
    (hagree (x n) (h n) (hphys n)).1
  let B := fun n j z => r j z + f (x n) z j
  obtain ⟨hB, heq, hsum⟩ :=
    continuous_rows_on_subwindow D H U hHD hDU r hr
      (fun n => f (x n)) (fun n => read (h n))
      (fun n => hcont (x n)) hsample
  refine ⟨B, ?_⟩
  intro U₁
  refine ⟨hB, ?_, ?_⟩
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
  obtain ⟨r₁, hderiv, hcore⟩ :=
    prescribed_reference S X p (hframe hp) θ hcols (hone p hp) u
  let M := fun n => ASDAdjoint.modelMatrix (r₁ + U₁ p (T.symm p (d n)))
  let K := ‖L‖ * C * (∑ j : Fin 4, ‖v j‖)
  have hu : (∑ j : Fin 4, v j • chartFrame a z j) = u :=
    inverse_chart_velocity a z v
  have herr (n : ℕ) (b : ActualCore S) (A₁ : ASDConfiguration.SmoothSU2Connection E)
      (hA₁ : A₁.val.val = coreConnection S b) :
      ‖cutColumnMatrix E X.frameChart θ A₁ p u - M n‖ ≤
        K * dist (actualCoreOf S b) (x n) := by
    have hactual := (hvelocity z hzD v).1 b
    rw [hu] at hactual
    let w := b.val.val p ![u]
    have hread : F (actualCoreOf S b) = T.continuousLinearMapAt ℝ p w :=
      hactual
    have hdist :
        ‖T.continuousLinearMapAt ℝ p w - d n‖ ≤
          C * (∑ j : Fin 4, ‖v j‖) * dist (actualCoreOf S b) (x n) := by
      calc
        _ = ‖F (actualCoreOf S b) - F (x n)‖ := by rw [hread]
        _ ≤ _ := (hvelocity z hzD v).2 (actualCoreOf S b) (x n)
    exact prescribed_error S a X p θ L hL hbase u r₁ (d n) w A₁
      C (∑ j : Fin 4, ‖v j‖) (dist (actualCoreOf S b) (x n))
      (hcore b A₁ hA₁) hdist
  exact ⟨r₀, r₁, d, hsum z v, reference_on_target S a r hentry z hzU v,
    hderiv, herr, all_core_limits S X θ p x M K u herr⟩

end KnotHolonomy.ProofExecution20261113.OriginalThePrescribedAtomAndItsFixedCutoffGiveTheSameOrdinaryVelocityLimitOnEveryBufferedPatch
