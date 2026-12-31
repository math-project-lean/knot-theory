import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import KnotHolonomy.ProofExecution20261113.OriginalSameNativeWeakPairKeepsItsAnchoredAxisFlux

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open KnotHolonomy.ProofExecution20261113.OriginalSameReferenceWeakPairHasItsStrongRelativeTransgression
open KnotHolonomy.ProofExecution20261113.OriginalCoreUniformizerSuppliesItsActualRelativeAxisRate
open KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
open KnotHolonomy.ProofExecution20261113.OriginalNativePuncturedAnnulusHasItsActualRelativeAxisTrace
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsActualAdaptedRadialShell
open KnotHolonomy.ProofExecution20261113.OriginalNativePositiveAdaptedAnnulusHasItsSharpRelativeStokes
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk
open KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
open scoped _root_.Topology ContDiff ENNReal Manifold BigOperators Pointwise Matrix MatrixOrder InnerProductSpace
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 8192
open private metricOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout

namespace KnotHolonomy.ProofExecution20261113.OriginalOrientedPhysicalFrameContractsTheRelativeCurrentWithItsFirstVector

universe u

open private normalized_lateral_on_same_native_metric_rows from
  KnotHolonomy.ProofExecution20261113.OriginalSameNativeWeakPairKeepsItsAnchoredAxisFlux
open private physical_volume_coefficient_in_actual_axes native_ambient_inclusion_orientation_ne_zero
  evaluated_top_form_basis_det from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

theorem the_same_oriented_orthonormal_frame_contracts_the_actual_relative_three_form_in_its_true_order :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (A B : ASDConfiguration.SmoothSU2Connection S.bundle) (ψ : P → ℝ) (q : P)
      (e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) q) (s : ℝ),
      let v := fun i : Fin 4 => e (EuclideanSpace.single i (1 : ℝ))
      (∀ i j, S.metricData.metric.tensor q (v i) (v j) = if i = j then 1 else 0) →
      0 < ASDGeometry.orientationForm G q v →
      mvfderiv (𝓡 4) ψ q (v 0) = s →
      (∀ i : Fin 3, mvfderiv (𝓡 4) ψ q (v i.succ) = 0) →
      nativeRelativeDerivativeDensity S A B ψ q =
        metricOrientationSign G q * ∑ i : Fin 4,
          ((-1 : ℝ)^i.val * mvfderiv (𝓡 4) ψ q
            (CovariantSobolev.metricFrame S.metricData.metric q i)) *
              originalSmoothNativeMetricTripleRead S A B (i.succAbove 0)
                (i.succAbove 1) (i.succAbove 2) q ∧
      nativeRelativeDerivativeDensity S A B ψ q =
        s * originalGlobalNativeRelativeThreeForm S.bundle A B q (fun i : Fin 3 => v i.succ) := by
  classical
  intro K d ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  intro A B ψ q e s v hgram hor hfirst htail
  refine ⟨normalized_lateral_on_same_native_metric_rows S A B ψ q, ?_⟩
  let g := S.metricData.metric
  let w := ASDGeometry.tangentFrame G q
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
    (ASDGeometry.tangentCoordinates G q).symm.toLinearEquiv
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    fun i j => (ASDGeometry.tangentCoordinates G q (v j)).ofLp i
  let H : Matrix (Fin 4) (Fin 4) ℝ := fun i j => g.tensor q (v i) (v j)
  let V := ASDGeometry.volumeCoefficient G g q
  let D := nativeDifferentialWedgedWithRelative S A B ψ q
  have hH : H = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact hgram i j
  have hpos : H.PosDef := by
    rw [hH]
    exact Matrix.PosDef.one
  have hvol : V * M.det =
      (if 0 < ASDGeometry.orientationForm G q v then (1 : ℝ) else -1) * Real.sqrt H.det :=
    physical_volume_coefficient_in_actual_axes G g q e hpos
      (native_ambient_inclusion_orientation_ne_zero G q)
  rw [ite_eq_left hor, hH, Matrix.det_one, Real.sqrt_one, one_mul] at hvol
  have hb : (b : Fin 4 → TangentSpace (𝓡 4) q) = w := by
    funext i
    rfl
  have hdet : b.det v = M.det := by
    rw [Basis.det_apply]
    congr 1
  have heval : D v = D w * M.det := by
    rw [evaluated_top_form_basis_det b D v, hb, hdet]
  have hread : nativeRelativeDerivativeDensity S A B ψ q = D v := by
    change D w / V = D v
    rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right hvol, heval]
  rw [hread]
  unfold D
  rw [native_differential_wedge_apply, Fin.sum_univ_succ]
  simp only [hfirst, htail, smul_zero, Finset.sum_const_zero, add_zero,
    Fin.val_zero, pow_zero, one_smul, Fin.removeNth_zero, smul_eq_mul, zero_mul]
  rfl

end KnotHolonomy.ProofExecution20261113.OriginalOrientedPhysicalFrameContractsTheRelativeCurrentWithItsFirstVector
