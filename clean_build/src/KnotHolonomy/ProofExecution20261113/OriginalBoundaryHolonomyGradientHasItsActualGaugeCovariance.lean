import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport
import KnotHolonomy.FullContracts20261013.CobordismPerturbationData

/-! Pointwise smooth covariance for the same original holonomy gradient and end slice. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 3000000

open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport GaugeGeometry HolonomyPerturbation ManifoldConnections SphereIntegration
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open CobordismPerturbations FloerPerturbations
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act act_apply Gauge)

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientHasItsActualGaugeCovariance

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

def ExpectedWholeB2546 : Prop :=
  (∀ (K : Representative) (n : ℕ), (n : ℝ) ≠ 0 →
    ∀ (P : WeightedFamily K), SeriesAnalyticGoal P →
    ∀ (V : SmoothGradientOutput n P) (pi : Perturbation)
      (g : SmoothGauge K) (A : SmoothConnection K) (p : Complement K)
      (u : TangentSpace (𝓡 3) p),
      (V.gradient pi (act g A)).val p u =
        (g.val p : Matrix2) * (V.gradient pi A).val p u * ((g.val p)⁻¹ : SU2)) ∧
  (∀ (K : Representative) (n : ℕ), (n : ℝ) ≠ 0 →
    ∀ (D : CobordismPerturbations.Data K) (V : ∀ side, SmoothGradientOutput n (D.family side))
      (side : Bool), SeriesAnalyticGoal (D.family side) →
    ∀ (r : ℝ) (g : SmoothGauge (ASDGeometry.endKnot (K := K) side))
      (A : SmoothConnection (ASDGeometry.endKnot (K := K) side))
      (p : Complement (ASDGeometry.endKnot (K := K) side)) (u : TangentSpace (𝓡 3) p),
      D.normalizedGradient n V side r (act g A) p u =
        (g.val p : Matrix2) * D.normalizedGradient n V side r A p u * ((g.val p)⁻¹ : SU2))

private def matrixAdjoint (G : SU2) : Matrix2 →L[ℝ] Matrix2 :=
  ((mulRightLinearMap (Fin 2) ℝ ((G⁻¹ : SU2) : Matrix2)).toContinuousLinearMap).comp
    ((mulLeftLinearMap (Fin 2) ℝ (G : Matrix2)).toContinuousLinearMap)

private theorem matrixAdjoint_apply (G : SU2) (X : Matrix2) :
    matrixAdjoint G X = (G : Matrix2) * X * (G⁻¹ : SU2) := rfl

private theorem inverse_matrix_mul (G : SU2) :
    ((G⁻¹ : SU2) : Matrix2) * (G : Matrix2) = 1 := by
  change ((G⁻¹ * G : SU2) : Matrix2) = 1
  simp

private def adjointDirection {K : Representative} (g : SmoothGauge K)
    (T : SmoothConnection K) : SmoothConnection K := by
  have hProj : ContMDiff (𝓡 3).tangent (𝓡 3) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => z.proj) :=
    Bundle.contMDiff_proj (TangentSpace (𝓡 3))
  refine ⟨fun p => (matrixAdjoint (g.val p)).comp (T.val p),
    fun p u => su2_conjugation_mem (g.val p) (T.property.1 p u), ?_⟩
  exact matrix_contMDiff_mul (𝓡 3).tangent
    (matrix_contMDiff_mul (𝓡 3).tangent (g.property.comp hProj) T.property.2)
    ((su2Inverse_contMDiff (𝓡 3) g.val g.property).comp hProj)

private theorem adjointDirection_apply {K : Representative} (g : SmoothGauge K)
    (T : SmoothConnection K) (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    (adjointDirection g T).val p u = (g.val p : Matrix2) * T.val p u * ((g.val p)⁻¹ : SU2) := rfl

private theorem matrixAdjoint_inv_cancel (G : SU2) (X : Matrix2) :
    matrixAdjoint G⁻¹ (matrixAdjoint G X) = X := by
  simp only [matrixAdjoint_apply, inv_inv]
  calc
    _ = (((G⁻¹ : SU2) : Matrix2) * (G : Matrix2)) * X *
        (((G⁻¹ : SU2) : Matrix2) * (G : Matrix2)) := by simp only [mul_assoc]
    _ = X := by rw [inverse_matrix_mul, one_mul, mul_one]

private theorem matrixAdjoint_eq_zero_iff (G : SU2) (X : Matrix2) :
    matrixAdjoint G X = 0 ↔ X = 0 := by
  constructor
  · intro h
    have hInv := matrixAdjoint_inv_cancel G X
    rw [h, map_zero] at hInv
    exact hInv.symm
  · rintro rfl
    exact map_zero _

private theorem adjointDirection_inv_cancel {K : Representative} (g : SmoothGauge K)
    (T : SmoothConnection K) : adjointDirection g (adjointDirection (Gauge.inv g) T) = T := by
  apply Subtype.ext
  funext p
  apply ContinuousLinearMap.ext
  intro u
  change matrixAdjoint (g.val p) (matrixAdjoint (g.val p)⁻¹ (T.val p u)) = _
  simpa only [inv_inv] using matrixAdjoint_inv_cancel (g.val p)⁻¹ (T.val p u)

private theorem affineLine_apply {K : Representative} (A T : SmoothConnection K) (t : ℝ)
    (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    (affineLine A T t).val p u = A.val p u + t • T.val p u := by
  change affineTangentForm (𝓡 3) A.val (fun _ : Fin 1 => T.val) (fun _ => t) p u = _
  rw [affineTangentForm_apply, Fin.sum_univ_one]

private theorem act_affineLine {K : Representative} (g : SmoothGauge K)
    (A T : SmoothConnection K) (t : ℝ) :
    act g (affineLine A T t) = affineLine (act g A) (adjointDirection g T) t := by
  apply Subtype.ext
  funext p
  apply ContinuousLinearMap.ext
  intro u
  rw [act_apply, affineLine_apply, affineLine_apply, act_apply, adjointDirection_apply]
  rw [← matrixAdjoint_apply, ← matrixAdjoint_apply, ← matrixAdjoint_apply, map_add, map_smul]
  abel

private theorem testNormSquare_eq_zero_iff {K : Representative} (n : ℕ)
    (T : SmoothConnection K) (p : Complement K) :
    testNormSquare n T p = 0 ↔
      ∀ i : Fin 3, T.val p (patchedConeFrame K (n : ℝ) 1 p i) = 0 := by
  constructor
  · intro h i
    apply norm_eq_zero.mp
    have hle : ‖T.val p (patchedConeFrame K (n : ℝ) 1 p i)‖ ^ 2 ≤ testNormSquare n T p := by
      unfold testNormSquare
      apply Finset.single_le_sum _ (Finset.mem_univ i)
      intro j _
      exact sq_nonneg _
    rw [h] at hle
    by_contra hne
    exact (not_lt_of_ge hle) (sq_pos_of_ne_zero hne)
  · intro h
    simp only [testNormSquare, h, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero]

private theorem adjoint_test_support {K : Representative} (n : ℕ) (g : SmoothGauge K)
    (T : SmoothConnection K) :
    tsupport (testNormSquare n (adjointDirection g T)) = tsupport (testNormSquare n T) := by
  unfold tsupport
  congr 1
  ext p
  apply not_congr
  rw [testNormSquare_eq_zero_iff, testNormSquare_eq_zero_iff]
  exact forall_congr' fun i =>
    matrixAdjoint_eq_zero_iff (g.val p) (T.val p (patchedConeFrame K (n : ℝ) 1 p i))

private theorem matrixAdjoint_trace_product (G : SU2) (X Y : Matrix2) :
    Matrix.trace (matrixAdjoint G X * matrixAdjoint G Y) = Matrix.trace (X * Y) := by
  have hm : matrixAdjoint G X * matrixAdjoint G Y =
      (G : Matrix2) * (X * Y) * (G⁻¹ : SU2) := by
    simp only [matrixAdjoint_apply, mul_assoc,
      ← mul_assoc ((G⁻¹ : SU2) : Matrix2) (G : Matrix2), inverse_matrix_mul, one_mul]
  rw [hm, Matrix.trace_mul_cycle, inverse_matrix_mul, one_mul]

private theorem tracePairing_adjoint {K : Representative} (n : ℕ) (g : SmoothGauge K)
    (F T : SmoothConnection K) (p : Complement K) :
    tracePairingDensity n (adjointDirection g F) (adjointDirection g T) p =
      tracePairingDensity n F T p := by
  unfold tracePairingDensity
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg Complex.re (matrixAdjoint_trace_product (g.val p) _ _)

private def directionDifference {K : Representative} (F G : SmoothConnection K) :
    SmoothConnection K :=
  ⟨fun p => F.val p - G.val p, fun p u => su2.sub_mem (F.property.1 p u) (G.property.1 p u),
    F.property.2.sub G.property.2⟩

private theorem tracePairing_difference {K : Representative} (n : ℕ)
    (F G T : SmoothConnection K) (p : Complement K) :
    tracePairingDensity n (directionDifference F G) T p =
      tracePairingDensity n F T p - tracePairingDensity n G T p := by
  simp only [tracePairingDensity, directionDifference, sub_apply, sub_mul,
    Matrix.trace_sub, Complex.sub_re, Finset.sum_sub_distrib, mul_sub]

private theorem derivative_pairings_agree {K : Representative} {n : ℕ}
    {P : WeightedFamily K} (hP : SeriesAnalyticGoal P) (V : SmoothGradientOutput n P)
    (pi : Perturbation) (g : SmoothGauge K) (A T : SmoothConnection K)
    (hT : HasCompactSupport (testNormSquare n T)) :
    (∫ q, tracePairingDensity n (V.gradient pi (act g A)) (adjointDirection g T) q
      ∂patchedConeMeasure K (n : ℝ)) =
      ∫ q, tracePairingDensity n (V.gradient pi A) T q ∂patchedConeMeasure K (n : ℝ) := by
  have hAdj : HasCompactSupport (testNormSquare n (adjointDirection g T)) := by
    change IsCompact (tsupport (testNormSquare n (adjointDirection g T)))
    rw [adjoint_test_support]
    exact hT
  have hGauged := V.derivative pi (act g A) (adjointDirection g T) hAdj
  have hOriginal := V.derivative pi A T hT
  have hEq : ∀ t : ℝ, seriesValue P pi (affineLine A T t) =
      seriesValue P pi (affineLine (act g A) (adjointDirection g T) t) := by
    intro t
    rw [← act_affineLine]
    exact (hP.2.2.2.1 pi g (affineLine A T t)).symm
  exact (hGauged.congr_of_eventuallyEq (Filter.Eventually.of_forall hEq)).unique hOriginal

private theorem smoothGradient_covariance {K : Representative} {n : ℕ} (hn : (n : ℝ) ≠ 0)
    {P : WeightedFamily K} (hP : SeriesAnalyticGoal P) (V : SmoothGradientOutput n P)
    (pi : Perturbation) (g : SmoothGauge K) (A : SmoothConnection K) (p : Complement K)
    (u : TangentSpace (𝓡 3) p) :
    (V.gradient pi (act g A)).val p u =
      (g.val p : Matrix2) * (V.gradient pi A).val p u * ((g.val p)⁻¹ : SU2) := by
  let F := V.gradient pi (act g A)
  let G := V.gradient pi A
  let H := adjointDirection g G
  let D := directionDifference F H
  have hTests (T : SmoothConnection K) (hT : HasCompactSupport (testNormSquare n T)) :
      (∫ q, tracePairingDensity n D T q ∂patchedConeMeasure K (n : ℝ)) = 0 := by
    let T₀ := adjointDirection (Gauge.inv g) T
    have hT₀ : HasCompactSupport (testNormSquare n T₀) := by
      change IsCompact (tsupport (testNormSquare n (adjointDirection (Gauge.inv g) T)))
      rw [adjoint_test_support]
      exact hT
    have hT' : adjointDirection g T₀ = T := adjointDirection_inv_cancel g T
    have hTrace (q : Complement K) :
        tracePairingDensity n H T q = tracePairingDensity n G T₀ q := by
      rw [← hT']
      exact tracePairing_adjoint n g G T₀ q
    have hGradient := derivative_pairings_agree hP V pi g A T₀ hT₀
    rw [hT'] at hGradient
    have hIntegral :
        (∫ q, tracePairingDensity n F T q ∂patchedConeMeasure K (n : ℝ)) =
          ∫ q, tracePairingDensity n H T q ∂patchedConeMeasure K (n : ℝ) :=
      hGradient.trans (integral_congr_ae (Filter.Eventually.of_forall fun q => (hTrace q).symm))
    have hFL2 := V.integrable pi (act g A) T hT
    have hGL2 := V.integrable pi A T₀ hT₀
    have hHL2 : Integrable (tracePairingDensity n H T) (patchedConeMeasure K (n : ℝ)) :=
      hGL2.congr (Filter.Eventually.of_forall fun q => (hTrace q).symm)
    have hDiff := funext (tracePairing_difference n F H T)
    change (∫ q, tracePairingDensity n (directionDifference F H) T q
      ∂patchedConeMeasure K (n : ℝ)) = 0
    rw [hDiff, integral_sub hFL2 hHL2, hIntegral, sub_self]
  have hZero :=
    @KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport.smoothForm_eval_zero_of_compact_tracePairings
      K n hn D Set.univ isOpen_univ (fun T hT _ => hTests T hT) p (Set.mem_univ p) u
  change F.val p u - H.val p u = 0 at hZero
  exact sub_eq_zero.mp hZero

theorem the_same_boundary_holonomy_gradient_has_its_actual_gauge_covariance :
    ExpectedWholeB2546 := by
  constructor
  · intro K n hn P hP V pi g A p u
    exact smoothGradient_covariance hn hP V pi g A p u
  · intro K n hn D V side hP r g A p u
    unfold CobordismPerturbations.Data.normalizedGradient
    rw [smoothGradient_covariance hn hP (V side) (D.fixed side) g A p u,
      smoothGradient_covariance hn hP (V side) (D.transition side) g A p u]
    rw [← matrixAdjoint_apply, ← matrixAdjoint_apply, ← matrixAdjoint_apply]
    simp only [map_add, map_smul]

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientHasItsActualGaugeCovariance
