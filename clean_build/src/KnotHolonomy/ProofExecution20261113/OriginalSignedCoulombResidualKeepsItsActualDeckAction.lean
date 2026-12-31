import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3CompatibleDataHasItsActualOrthogonalPullback
import KnotHolonomy.ProofExecution20261113.OriginalSignedCoulombRowsAreClosedUnderTheirActualStrongValues

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedCoulombResidualKeepsItsActualDeckAction

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalUnitBallGaugeResidualHasItsActualSignedRows (BoundaryValue Value TraceJet SameTraceGraph)
open OriginalSignedCoulombRowsAreClosedUnderTheirActualStrongValues (ResidualRows)

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

def sphereRotate (O : E4 ≃ₗᵢ[ℝ] E4) (θ : Sphere) : Sphere :=
  ⟨O (θ : E4), by
    change dist (O (θ : E4)) 0 = 1
    have hθ : dist (θ : E4) 0 = 1 := θ.property
    simpa only [dist_zero_right, O.norm_map] using hθ⟩

def entry (O : E4 ≃ₗᵢ[ℝ] E4) (j i : Fin 4) : ℝ :=
  inner ℝ (S4StereographicMetric.basis j) (O (S4StereographicMetric.basis i))

def ExpectedActualSignedResidualCommutesWithItsDeckPullback : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (X : Submodule ℝ (Jet 3)) (tr : X →L[ℝ] BoundaryValue)
    (Tr : Submodule ℝ TraceJet) [CompleteSpace Tr] (defect : (Value × Tr) →L[ℝ] V)
    (G : MetricField) (R : ℝ → (Fin 4 → X) →L[ℝ] LinearMap.ker defect.toLinearMap),
    actualTraceGraph X tr → SameTraceGraph Tr →
    (∀ y : Value × Tr, defect y = (∫ x : E4, y.1 x ∂μ) + (∫ θ : Sphere, y.2.val.1 θ ∂σ)) →
    (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) → ResidualRows X tr Tr defect G R →
    ∀ (O : E4 ≃ₗᵢ[ℝ] E4) (C : V ≃ₗᵢ[ℝ] V),
      (∀ x ∈ ClosedBall, ∀ i j : Fin 4,
        G (O x) i j = ∑ a : Fin 4, ∑ b : Fin 4, entry O i a * G x a b * entry O j b) →
      let Y₀ := LinearMap.ker defect.toLinearMap
      ∃ Q : Y₀ ≃ₗᵢ[ℝ] Y₀,
        (∀ y : Y₀,
          ((fun x : E4 => (Q y).val.1 x) =ᵐ[μ] fun x => C (y.val.1 (O x))) ∧
          ((fun θ : Sphere => (Q y).val.2.val.1 θ) =ᵐ[σ]
            fun θ => C (y.val.2.val.1 (sphereRotate O θ))) ∧
          ((fun q : Sphere × Sphere => (Q y).val.2.val.2 q) =ᵐ[σ.prod σ]
            fun q => C (y.val.2.val.2 (sphereRotate O q.1, sphereRotate O q.2)))) ∧
        ∀ r ∈ Icc (0 : ℝ) 1, ∀ a b : Fin 4 → X,
          (∀ i, (fun x : E4 => (b i).val.1 x) =ᵐ[μ] fun x =>
            ∑ j : Fin 4, entry O j i • C ((a j).val.1 (O x))) →
          R r b = Q (R r a)

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

open OriginalUnitBallGaugeResidualHasItsActualSignedRows (derivative)
open OriginalSignedCoulombRowsAreClosedUnderTheirActualStrongValues
  (mixedTest coefficientTest the_same_signed_residual_is_determined_by_its_smooth_tests
    the_same_residual_green_reads_only_the_physical_values)
open OriginalUnitBallP3CompatibleDataHasItsActualOrthogonalPullback
  (the_same_unit_ball_p3_compatible_data_has_its_actual_orthogonal_pullback)

open private bulk bulk_preserving boundary boundary_preserving chain from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannInverseCommutesWithItsActualOrthogonalDomainAction
open private ae_closed_ball ball_weight_integrable sphere_weight_integrable continuous_derivative
  integral_double_sum from
  KnotHolonomy.ProofExecution20261113.OriginalSignedCoulombRowsAreClosedUnderTheirActualStrongValues

private def rotatedTest (O : E4 ≃ₗᵢ[ℝ] E4) (ψ : E4 → ℝ) : E4 → ℝ :=
  ψ ∘ O.symm

private theorem rotatedTest_smooth (O : E4 ≃ₗᵢ[ℝ] E4) {ψ : E4 → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (rotatedTest O ψ) :=
  hψ.comp O.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff

private theorem rotatedTest_compact (O : E4 ≃ₗᵢ[ℝ] E4) {ψ : E4 → ℝ}
    (hψ : HasCompactSupport ψ) : HasCompactSupport (rotatedTest O ψ) :=
  hψ.comp_homeomorph O.symm.toHomeomorph

private theorem rotatedTest_cancel (O : E4 ≃ₗᵢ[ℝ] E4) (ψ : E4 → ℝ) (x : E4) :
    rotatedTest O ψ (O x) = ψ x := by
  rw [rotatedTest, Function.comp_apply, O.symm_apply_apply]

private theorem rotatedTest_derivative (O : E4 ≃ₗᵢ[ℝ] E4) {ψ : E4 → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (i : Fin 4) (x : E4) :
    derivative ψ i x = ∑ l : Fin 4, entry O l i * derivative (rotatedTest O ψ) l (O x) := by
  have hComp : rotatedTest O ψ ∘ O = ψ := funext (rotatedTest_cancel O ψ)
  have h := chain O (rotatedTest_smooth O hψ) i x
  rw [hComp] at h
  exact h

private theorem integral_rotate {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    (e : Z ≃ᵐ Z) (he : MeasurePreserving e ν ν) (C : V ≃ₗᵢ[ℝ] V)
    {f : Z → V} (hf : Integrable f ν) :
    (∫ x : Z, C (f (e x)) ∂ν) = C (∫ y : Z, f y ∂ν) :=
  (he.integral_comp' (fun y => C (f y))).trans
    (C.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hf)

private theorem rotate_mixed_test {Tr : Submodule ℝ TraceJet}
    (O : E4 ≃ₗᵢ[ℝ] E4) (C : V ≃ₗᵢ[ℝ] V) {ψ : E4 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (y z : Value × Tr)
    (hBulk : (fun x : E4 => z.1 x) =ᵐ[μ] fun x => C (y.1 (O x)))
    (hTrace : (fun θ : Sphere => z.2.val.1 θ) =ᵐ[σ]
      fun θ => C (y.2.val.1 (sphereRotate O θ))) :
    mixedTest ψ z = C (mixedTest (rotatedTest O ψ) y) := by
  have hRot := (rotatedTest_smooth O hψ).continuous
  have hBulkTest : (∫ x : E4, ψ x • z.1 x ∂μ) =
      C (∫ x : E4, rotatedTest O ψ x • y.1 x ∂μ) := by
    calc
      _ = ∫ x : E4, C (rotatedTest O ψ (bulk O x) • y.1 (bulk O x)) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hBulk] with x hx
        change z.1 x = C (y.1 (O x)) at hx
        change ψ x • z.1 x = C (rotatedTest O ψ (O x) • y.1 (O x))
        rw [hx, rotatedTest_cancel, map_smul]
      _ = _ := integral_rotate (bulk O) (bulk_preserving O) C
        (ball_weight_integrable hRot y.1)
  have hTraceTest : (∫ θ : Sphere, ψ (θ : E4) • z.2.val.1 θ ∂σ) =
      C (∫ θ : Sphere, rotatedTest O ψ (θ : E4) • y.2.val.1 θ ∂σ) := by
    calc
      _ = ∫ θ : Sphere, C (rotatedTest O ψ (boundary O θ : E4) • y.2.val.1 (boundary O θ)) ∂σ := by
        apply integral_congr_ae
        filter_upwards [hTrace] with θ hθ
        change z.2.val.1 θ = C (y.2.val.1 (boundary O θ)) at hθ
        change ψ (θ : E4) • z.2.val.1 θ =
          C (rotatedTest O ψ (O (θ : E4)) • y.2.val.1 (boundary O θ))
        rw [hθ, rotatedTest_cancel, map_smul]
      _ = _ := integral_rotate (boundary O) (boundary_preserving O) C
        (sphere_weight_integrable (hRot.comp continuous_subtype_val) y.2.val.1)
  unfold mixedTest
  rw [hBulkTest, hTraceTest, map_add]

private theorem integral_weight_sub {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    (w : Z → ℝ) (a b : Lp V 3 ν)
    (ha : Integrable (fun x => w x • a x) ν) (hb : Integrable (fun x => w x • b x) ν) :
    (∫ x : Z, w x • (a - b) x ∂ν) = (∫ x : Z, w x • a x ∂ν) - ∫ x : Z, w x • b x ∂ν := by
  rw [← integral_sub ha hb]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub a b] with x hx
  change (a - b) x = a x - b x at hx
  rw [hx, smul_sub]

private theorem mixed_test_sub {Tr : Submodule ℝ TraceJet} {ψ : E4 → ℝ} (hψ : Continuous ψ)
    (a b : Value × Tr) : mixedTest ψ (a - b) = mixedTest ψ a - mixedTest ψ b := by
  have hσ : Continuous (fun θ : Sphere => ψ (θ : E4)) := hψ.comp continuous_subtype_val
  unfold mixedTest
  change ((∫ x : E4, ψ x • (a.1 - b.1) x ∂μ) +
    ∫ θ : Sphere, ψ (θ : E4) • (a.2.val.1 - b.2.val.1) θ ∂σ) = _
  rw [integral_weight_sub ψ a.1 b.1 (ball_weight_integrable hψ _) (ball_weight_integrable hψ _),
    integral_weight_sub (fun θ : Sphere => ψ (θ : E4)) a.2.val.1 b.2.val.1
      (sphere_weight_integrable hσ _) (sphere_weight_integrable hσ _)]
  abel

private def coefficientIntegrand (G : MetricField) (ψ : E4 → ℝ)
    (a : Fin 4 → Value) (x : E4) : V :=
  ∑ i : Fin 4, ∑ j : Fin 4, (derivative ψ i x * G x i j) • a j x

private theorem coefficient_integrand_integrable (G : MetricField)
    (hG : ∀ i j, Continuous (fun x => G x i j))
    (ψ : E4 → ℝ) (hψ : ContDiff ℝ ∞ ψ) (a : Fin 4 → Value) :
    Integrable (coefficientIntegrand G ψ a) μ :=
  integrable_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ =>
      ball_weight_integrable ((continuous_derivative hψ i).mul (hG i j)) (a j)

private theorem coefficient_test_integral (G : MetricField)
    (hG : ∀ i j, Continuous (fun x => G x i j))
    (ψ : E4 → ℝ) (hψ : ContDiff ℝ ∞ ψ) (a : Fin 4 → Value) :
    coefficientTest G ψ a = ∫ x : E4, coefficientIntegrand G ψ a x ∂μ :=
  (integral_double_sum
    (fun i j (x : E4) => (derivative ψ i x * G x i j) • a j x)
    (fun i j => ball_weight_integrable ((continuous_derivative hψ i).mul (hG i j)) (a j))).symm

private theorem contraction_in_rotated_coordinates
    (O : E4 ≃ₗᵢ[ℝ] E4) (g : Fin 4 → Fin 4 → ℝ) (p : Fin 4 → ℝ) (v : Fin 4 → V) :
    (∑ i : Fin 4, ∑ j : Fin 4, ((∑ l : Fin 4, entry O l i * p l) * g i j) •
      (∑ k : Fin 4, entry O k j • v k)) =
    ∑ l : Fin 4, ∑ k : Fin 4,
      (p l * (∑ i : Fin 4, ∑ j : Fin 4, entry O l i * g i j * entry O k j)) • v k := by
  let t (i j l k : Fin 4) : V := (p l * (entry O l i * g i j * entry O k j)) • v k
  calc
    _ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, ∑ k : Fin 4, t i j l k := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [smul_smul]
      dsimp only [t]
      congr 1
      ring
    _ = ∑ i : Fin 4, ∑ l : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, t i j l k :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm (f := fun j l => ∑ k : Fin 4, t i j l k)
    _ = ∑ l : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, t i j l k :=
      Finset.sum_comm (f := fun i l => ∑ j : Fin 4, ∑ k : Fin 4, t i j l k)
    _ = ∑ l : Fin 4, ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, t i j l k :=
      Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_comm (f := fun j k => t i j l k)
    _ = ∑ l : Fin 4, ∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, t i j l k :=
      Finset.sum_congr rfl fun l _ => Finset.sum_comm (f := fun i k => ∑ j : Fin 4, t i j l k)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro k _
      simp only [t, Finset.mul_sum, Finset.sum_smul]

private theorem dilation_mem_closed (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1)
    {x : E4} (hx : x ∈ ClosedBall) : r • x ∈ ClosedBall := by
  have hn : ‖x‖ ≤ 1 := by
    change dist x 0 ≤ 1 at hx
    simpa only [dist_zero_right] using hx
  change dist (r • x) 0 ≤ 1
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1]
  simpa only [one_mul] using mul_le_mul hr.2 hn (norm_nonneg x) (zero_le_one : (0 : ℝ) ≤ 1)

private theorem rotate_coefficient_test
    (G : MetricField) (hG : ∀ i j, ContDiff ℝ ∞ (fun x => G x i j))
    (O : E4 ≃ₗᵢ[ℝ] E4) (C : V ≃ₗᵢ[ℝ] V)
    (hGcov : ∀ x ∈ ClosedBall, ∀ i j : Fin 4,
      G (O x) i j = ∑ a : Fin 4, ∑ b : Fin 4, entry O i a * G x a b * entry O j b)
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1)
    {ψ : E4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (a b : Fin 4 → Value)
    (hb : ∀ i, (fun x : E4 => b i x) =ᵐ[μ]
      fun x => ∑ j : Fin 4, entry O j i • C (a j (O x))) :
    coefficientTest (fun x => G (r • x)) ψ b =
      C (coefficientTest (fun x => G (r • x)) (rotatedTest O ψ) a) := by
  let Gᵣ : MetricField := fun x => G (r • x)
  have hGᵣ (i j : Fin 4) : Continuous (fun x => Gᵣ x i j) :=
    ((hG i j).comp (contDiff_id.const_smul r)).continuous
  have hRot := rotatedTest_smooth O hψ
  change coefficientTest Gᵣ ψ b = C (coefficientTest Gᵣ (rotatedTest O ψ) a)
  rw [coefficient_test_integral Gᵣ hGᵣ ψ hψ b,
    coefficient_test_integral Gᵣ hGᵣ (rotatedTest O ψ) hRot a]
  calc
    _ = ∫ x : E4, C (coefficientIntegrand Gᵣ (rotatedTest O ψ) a (bulk O x)) ∂μ := by
      apply integral_congr_ae
      have hbAll : ∀ᵐ x ∂μ, ∀ i : Fin 4, b i x = ∑ j : Fin 4, entry O j i • C (a j (O x)) :=
        Filter.eventually_all.2 hb
      filter_upwards [ae_closed_ball, hbAll] with x hx hbx
      have hMat (l k : Fin 4) :
          Gᵣ (O x) l k = ∑ i : Fin 4, ∑ j : Fin 4, entry O l i * Gᵣ x i j * entry O k j := by
        have h := hGcov (r • x) (dilation_mem_closed r hr hx) l k
        rw [map_smul] at h
        exact h
      change coefficientIntegrand Gᵣ ψ b x = C (coefficientIntegrand Gᵣ (rotatedTest O ψ) a (O x))
      simp only [coefficientIntegrand, hbx, rotatedTest_derivative O hψ, map_sum, map_smul]
      rw [contraction_in_rotated_coordinates]
      simp only [hMat]
    _ = _ := integral_rotate (bulk O) (bulk_preserving O) C
      (coefficient_integrand_integrable Gᵣ hGᵣ (rotatedTest O ψ) hRot a)

theorem the_same_signed_coulomb_residual_commutes_with_its_actual_deck_pullback :
    ExpectedActualSignedResidualCommutesWithItsDeckPullback := by
  intro X tr Tr hComplete defect G R hX hTr hDefect hG hRows O C hGcov Y₀
  obtain ⟨P, T, Q, hP, hT, hPairs, _, hQ⟩ :=
    the_same_unit_ball_p3_compatible_data_has_its_actual_orthogonal_pullback V Tr defect hTr hDefect O C
  have hBulk (y : Y₀) : (fun x : E4 => (Q y).val.1 x) =ᵐ[μ] fun x => C (y.val.1 (O x)) := by
    rw [hQ y]
    exact hP y.val.1
  have hTrace (y : Y₀) : (fun θ : Sphere => (Q y).val.2.val.1 θ) =ᵐ[σ]
      fun θ => C (y.val.2.val.1 (sphereRotate O θ)) := by
    rw [hQ y]
    exact hT y.val.2
  have hDifference (y : Y₀) : (fun q : Sphere × Sphere => (Q y).val.2.val.2 q) =ᵐ[σ.prod σ]
      fun q => C (y.val.2.val.2 (sphereRotate O q.1, sphereRotate O q.2)) := by
    rw [hQ y]
    exact hPairs y.val.2
  refine ⟨Q, fun y => ⟨hBulk y, hTrace y, hDifference y⟩, ?_⟩
  intro r hr a b hb
  have hGreen := the_same_residual_green_reads_only_the_physical_values X tr Tr defect G R hX hTr hG hRows
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply the_same_signed_residual_is_determined_by_its_smooth_tests Tr hTr
  intro ψ hψ hK
  rw [mixed_test_sub hψ.continuous]
  apply sub_eq_zero.mpr
  calc
    mixedTest ψ (R r b).val =
        -coefficientTest (fun x => G (r • x)) ψ (fun i => (b i).val.1) :=
      hGreen r hr b ψ hψ hK
    _ = -C (coefficientTest (fun x => G (r • x)) (rotatedTest O ψ) (fun i => (a i).val.1)) :=
      congrArg Neg.neg (rotate_coefficient_test G hG O C hGcov r hr hψ _ _ hb)
    _ = C (mixedTest (rotatedTest O ψ) (R r a).val) := by
      rw [hGreen r hr a (rotatedTest O ψ) (rotatedTest_smooth O hψ) (rotatedTest_compact O hK), map_neg]
    _ = mixedTest ψ (Q (R r a)).val :=
      (rotate_mixed_test O C hψ _ _ (hBulk (R r a)) (hTrace (R r a))).symm


end KnotHolonomy.ProofExecution20261113.OriginalSignedCoulombResidualKeepsItsActualDeckAction
