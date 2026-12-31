import KnotHolonomy.ProofExecution20261113.OriginalRadialTestWedgeReadsTheActualHorizontalCurvature
import KnotHolonomy.ProofExecution20261113.OriginalGlobalNativeRelativeThreeFormReadsItsAbelianCenter
import KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module
open scoped Topology ContDiff MeasureTheory ENNReal Matrix.Norms.Elementwise Manifold BigOperators Bundle InnerProductSpace
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
open OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 9500000
open OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary
open OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
open OriginalGlobalNativeRelativeThreeFormReadsItsAbelianCenter
open OriginalRadialTestWedgeReadsTheActualHorizontalCurvature

namespace KnotHolonomy.ProofExecution20261113.OriginalRadialTestDensityRetainsItsSignedFrameDeterminant

universe u

private theorem forward_frame {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (C : X ≃L[ℝ] Model 4) (T : X [⋀^Fin 4]→L[ℝ] ℝ) (w : Fin 4 → X) :
    let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j => (C (w j)).ofLp i
    T w = M.det * T (fun i => C.symm (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  intro M
  let U := T.compContinuousLinearMap C.symm.toContinuousLinearMap
  have h := original_native_top_four_form_reads_its_actual_ordered_determinant U (C ∘ w)
  have hM : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (C ∘ w) = M.det := by
    rw [Basis.det_apply]
    congr 1
  have hb : rbasis = fun i => EuclideanSpace.basisFun (Fin 4) ℝ i := by
    funext i
    exact (EuclideanSpace.basisFun_apply (Fin 4) ℝ i).symm
  rw [hM, hb] at h
  have hu : U (C ∘ w) = T w := by
    change T (fun i => C.symm (C (w i))) = _
    simp only [ContinuousLinearEquiv.symm_apply_apply]
  exact hu.symm.trans h

private theorem density_factor (D value V J : ℝ) (hv : V ≠ 0) (hj : J ≠ 0)
    (he : value = J * D) :
    D / V * (V * J) = value ∧ D / V = value / (V * J) := by
  have h : D / V * (V * J) = value := by
    rw [← mul_assoc, div_mul_cancel₀ _ hv, mul_comm, he]
  exact ⟨h, (eq_div_iff (mul_ne_zero hv hj)).mpr h⟩

private theorem omitted_order :
    ∀ (i : Fin 4) (j k : Fin 3), j < k → i.succAbove j < i.succAbove k := by
  decide

theorem the_radial_test_density_retains_its_signed_frame_determinant :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (ψ : ASDGeometry.Complement S.completion → ℝ) (p : ASDGeometry.Complement S.completion)
    (w : Fin 4 → TangentSpace (𝓡 4) p)
    (a : Fin 4 → ℝ) (f : Fin 4 → Fin 4 → ℝ) (x y r s F : ℝ),
    let x₀ := originalRelativeNativeChartCenter p
    let J := originalRelativeActualCenterTangentEquiv S.bundle p
    let A₀ := originalNativeMatrixColumn S.bundle A p
    let B₀ := originalNativeMatrixColumn S.bundle B p
    let P := fun u : TangentSpace (𝓡 4) p =>
      ∑ l : Fin 4, (J.symm u) l • (A₀ l x₀ - B₀ l x₀)
    let FA := fun (C : RankForm) (u v : TangentSpace (𝓡 4) p) =>
      ∑ l : Fin 4, ∑ m : Fin 4, ((J.symm u) l * (J.symm v) m) • rank_curv C l m x₀
    let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates S.completion p (w j)).ofLp i
    let V := ASDGeometry.volumeCoefficient S.completion S.metricData.metric p
    0 < r → x ^ 2 + y ^ 2 = r ^ 2 →
    f 0 1 = F → (∀ i j, i < j → 2 ≤ j → f i j = 0) →
    a 2 = omega * y / r ^ 2 → a 3 = -(omega * x / r ^ 2) →
    mvfderiv (𝓡 4) ψ p (w 0) = 0 → mvfderiv (𝓡 4) ψ p (w 1) = 0 →
    mvfderiv (𝓡 4) ψ p (w 2) = s * x / r → mvfderiv (𝓡 4) ψ p (w 3) = s * y / r →
    ∀ H : RankMatrix, (Matrix.trace (H * H)).re = -2 →
    (∀ i, P (w i) = a i • H) →
    (∀ i j, i < j → FA A₀ (w i) (w j) = f i j • H) →
    (∀ i j, i < j → FA B₀ (w i) (w j) = 0) →
    M.det ≠ 0 →
    V ≠ 0 ∧
    nativeDifferentialWedgedWithRelative S A B ψ p w =
      omega / (4 * Real.pi ^ 2) * (s / r) * F ∧
    nativeRelativeDerivativeDensity S A B ψ p * (V * M.det) =
      omega / (4 * Real.pi ^ 2) * (s / r) * F ∧
    nativeRelativeDerivativeDensity S A B ψ p =
      (omega / (4 * Real.pi ^ 2) * (s / r) * F) / (V * M.det) := by
  intro K d ν omega S A B ψ p w a f x y r s F x₀ J A₀ B₀ P FA M V
    hr hrad h01 hz ha2 ha3 h0 h1 h2 h3 H htrace hP hA hB hM
  have hw : nativeDifferentialWedgedWithRelative S A B ψ p w =
      omega / (4 * Real.pi ^ 2) * (s / r) * F := by
    refine the_radial_test_wedge_reads_the_actual_horizontal_curvature S A B ψ p w a f x y r s F
      hr hrad h01 hz ha2 ha3 h0 h1 h2 h3 ?_
    intro i α β
    exact (the_global_native_relative_three_form_reads_its_abelian_center S A B p).1
      (i.removeNth w) H α β htrace (fun j => hP (i.succAbove j))
      (fun j k hjk => hA _ _ (omitted_order i j k hjk))
      (fun j k hjk => hB _ _ (omitted_order i j k hjk))
  have hg : (ASDGeometry.metricGram S.completion S.metricData.metric p).PosDef :=
    @CFCMetricReadout.metricGram_posDef 4 (ASDGeometry.Complement S.completion) _
      (ASDGeometry.complementCharts S.completion) (ASDGeometry.complementManifold S.completion)
      S.metricData.metric p
  have hv : V ≠ 0 := by
    unfold V ASDGeometry.volumeCoefficient
    exact mul_ne_zero (by split <;> norm_num) (Real.sqrt_pos.mpr hg.det_pos).ne'
  let D := nativeDifferentialWedgedWithRelative S A B ψ p
  have he : D w = M.det * D (ASDGeometry.tangentFrame S.completion p) :=
    forward_frame (X := Model 4) (ASDGeometry.tangentCoordinates S.completion p) D w
  exact ⟨hv,hw,density_factor _ _ _ _ hv hM (hw.symm.trans he)⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (ψ : ASDGeometry.Complement S.completion → ℝ) (p : ASDGeometry.Complement S.completion)
    (w : Fin 4 → TangentSpace (𝓡 4) p)
    (a : Fin 4 → ℝ) (f : Fin 4 → Fin 4 → ℝ) (x y r s F : ℝ),
    let x₀ := originalRelativeNativeChartCenter p
    let J := originalRelativeActualCenterTangentEquiv S.bundle p
    let A₀ := originalNativeMatrixColumn S.bundle A p
    let B₀ := originalNativeMatrixColumn S.bundle B p
    let P := fun u : TangentSpace (𝓡 4) p =>
      ∑ l : Fin 4, (J.symm u) l • (A₀ l x₀ - B₀ l x₀)
    let FA := fun (C : RankForm) (u v : TangentSpace (𝓡 4) p) =>
      ∑ l : Fin 4, ∑ m : Fin 4, ((J.symm u) l * (J.symm v) m) • rank_curv C l m x₀
    let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates S.completion p (w j)).ofLp i
    let V := ASDGeometry.volumeCoefficient S.completion S.metricData.metric p
    0 < r → x ^ 2 + y ^ 2 = r ^ 2 →
    f 0 1 = F → (∀ i j, i < j → 2 ≤ j → f i j = 0) →
    a 2 = omega * y / r ^ 2 → a 3 = -(omega * x / r ^ 2) →
    mvfderiv (𝓡 4) ψ p (w 0) = 0 → mvfderiv (𝓡 4) ψ p (w 1) = 0 →
    mvfderiv (𝓡 4) ψ p (w 2) = s * x / r → mvfderiv (𝓡 4) ψ p (w 3) = s * y / r →
    ∀ H : RankMatrix, (Matrix.trace (H * H)).re = -2 →
    (∀ i, P (w i) = a i • H) →
    (∀ i j, i < j → FA A₀ (w i) (w j) = f i j • H) →
    (∀ i j, i < j → FA B₀ (w i) (w j) = 0) →
    M.det ≠ 0 →
    V ≠ 0 ∧
    nativeDifferentialWedgedWithRelative S A B ψ p w =
      omega / (4 * Real.pi ^ 2) * (s / r) * F ∧
    nativeRelativeDerivativeDensity S A B ψ p * (V * M.det) =
      omega / (4 * Real.pi ^ 2) * (s / r) * F ∧
    nativeRelativeDerivativeDensity S A B ψ p =
      (omega / (4 * Real.pi ^ 2) * (s / r) * F) / (V * M.det) := the_radial_test_density_retains_its_signed_frame_determinant.{u}

end KnotHolonomy.ProofExecution20261113.OriginalRadialTestDensityRetainsItsSignedFrameDeterminant
