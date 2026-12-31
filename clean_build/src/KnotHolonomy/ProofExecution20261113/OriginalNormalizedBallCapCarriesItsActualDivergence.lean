import KnotHolonomy.ProofExecution20261113.OriginalNormalizedBallCapCarriesItsActualCovectorCurl
import KnotHolonomy.ProofExecution20261113.OriginalBallCoordinatesHaveTheirActualPiolaCancellation

noncomputable section

open Set Filter Function Matrix
open scoped _root_.Topology ContDiff BigOperators Matrix

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalizedBallCapCarriesItsActualDivergence

open OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection (E flatBasis)
open OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows (E4 V)
open OriginalBallCapHasItsActualNormalizedMetricAtTheBoundary
  (actualPullbackMetric actualPullbackVolume actualConormalMatrix)
open OriginalNormalizedBallCapCarriesItsActualCovectorCurl
  (flatDir physicalDir jacobian pullbackValue)
open OriginalBallCoordinatesHaveTheirActualPiolaCancellation (closedRowsAt densityInverseEntry)

def physicalDiv (a : Fin 4 → E4 → V) (x : E4) : V :=
  ∑ k : Fin 4, fderiv ℝ (a k) x (physicalDir k)

def conormalFlux (F : E → E4) (a : Fin 4 → E4 → V) (i : Fin 4) (q : E) : V :=
  ∑ j : Fin 4, actualConormalMatrix F q i j • pullbackValue F a j q

def ExpectedActualJacobianHasClosedRows : Prop :=
  ∀ (F : E → E4) (U : Set E), IsOpen U → ContDiffOn ℝ ∞ F U →
    (∀ j i : Fin 4, ContDiffOn ℝ ∞ (fun x => jacobian F x j i) U) ∧
    ∀ q ∈ U, closedRowsAt (jacobian F) q

def ExpectedActualConormalCoefficientsAreSmooth : Prop :=
  ∀ (F : E → E4) (U : Set E), IsOpen U → ContDiffOn ℝ ∞ F U →
    (∀ q ∈ U, (actualPullbackMetric F q).PosDef) →
    ContDiffOn ℝ ∞ (actualPullbackVolume F) U ∧
    (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun q => actualConormalMatrix F q i j) U) ∧
    ∀ q ∈ U, 0 < actualPullbackVolume F q

def ExpectedActualConormalDivergence : Prop :=
  ∀ (F : E → E4) (U : Set E) (a : Fin 4 → E4 → V),
    IsOpen U → ContDiffOn ℝ ∞ F U →
    (∀ q ∈ U, (actualPullbackMetric F q).PosDef) → (∀ k, ContDiff ℝ ∞ (a k)) →
    (∀ i : Fin 4, ContDiffOn ℝ ∞ (conormalFlux F a i) U) ∧
    ∀ q ∈ U,
      (∑ i : Fin 4, fderiv ℝ (conormalFlux F a i) q (flatDir i)) =
        actualPullbackVolume F q • physicalDiv a (F q)

def ExpectedActualFlatDivergenceDefect : Prop :=
  ∀ (F : E → E4) (U : Set E) (a : Fin 4 → E4 → V),
    IsOpen U → ContDiffOn ℝ ∞ F U →
    (∀ q ∈ U, (actualPullbackMetric F q).PosDef) → (∀ k, ContDiff ℝ ∞ (a k)) →
    ∀ q ∈ U,
      let G := actualConormalMatrix F
      let v := pullbackValue F a
      (∑ i : Fin 4, fderiv ℝ (v i) q (flatDir i)) =
        actualPullbackVolume F q • physicalDiv a (F q) -
          (∑ i : Fin 4, ∑ j : Fin 4,
            fderiv ℝ (fun x => G x i j) q (flatDir i) • v j q) -
          (∑ i : Fin 4, ∑ j : Fin 4,
            (G q i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) • fderiv ℝ (v j) q (flatDir i))


open OriginalNormalizedBallCapCarriesItsActualCovectorCurl (ExpectedSameJacobianHasItsActualGramDensity ExpectedSameConormalReadIsItsActualPiolaRead)
open OriginalBallCoordinatesHaveTheirActualPiolaCancellation (ExpectedActualDensityInverseColumnIsDivergenceFree)

open private jacobian_smooth jacobian_second_read physical_linear_expansion from KnotHolonomy.ProofExecution20261113.OriginalNormalizedBallCapCarriesItsActualCovectorCurl
open private volume_matrix_smooth_on from KnotHolonomy.ProofExecution20261113.OriginalBallCapHasItsActualNormalizedMetricAtTheBoundary

theorem the_same_actual_jacobian_has_its_closed_ordered_rows :
    ExpectedActualJacobianHasClosedRows := by
  intro F U hU hF
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by simp)
  refine ⟨fun j i => jacobian_smooth hD j i, fun q hq i j l => ?_⟩
  have hN := hU.mem_nhds hq
  have hDAt := (hD.contDiffAt hN).differentiableAt (by simp)
  have hSym : IsSymmSndFDerivAt ℝ F q := (hF.contDiffAt hN).isSymmSndFDerivAt (by simp)
  change fderiv ℝ (fun x => jacobian F x j l) q (flatDir i) =
    fderiv ℝ (fun x => jacobian F x j i) q (flatDir l)
  rw [jacobian_second_read hDAt, jacobian_second_read hDAt]
  exact congrArg (fun v : E4 => v j) (hSym (flatDir i) (flatDir l))

theorem the_same_actual_conormal_coefficients_are_smooth :
    ExpectedActualConormalCoefficientsAreSmooth := by
  intro F U hU hF hPos
  obtain ⟨hρ, hG⟩ := volume_matrix_smooth_on hU hF hPos
  exact ⟨hρ, hG, fun q hq => Real.sqrt_pos.2 (hPos q hq).det_pos⟩

private theorem pullback_values_smooth (F : E → E4) (U : Set E) (a : Fin 4 → E4 → V)
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (ha : ∀ k, ContDiff ℝ ∞ (a k)) :
    ∀ i, ContDiffOn ℝ ∞ (pullbackValue F a i) U := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by simp)
  intro i
  unfold pullbackValue
  exact ContDiffOn.sum fun k _ => (jacobian_smooth hD k i).smul ((ha k).comp_contDiffOn hF)

set_option backward.isDefEq.respectTransparency false in
private theorem ordered_sum_smul_derivative (w : Fin 4 → E → ℝ) (b : Fin 4 → E → V)
    (q v : E) (hw : ∀ k, DifferentiableAt ℝ (w k) q) (hb : ∀ k, DifferentiableAt ℝ (b k) q) :
    fderiv ℝ (fun x => ∑ k : Fin 4, w k x • b k x) q v =
      ∑ k : Fin 4, (fderiv ℝ (w k) q v • b k q + w k q • fderiv ℝ (b k) q v) := by
  let _ : NormedSpace ℝ V := inferInstance
  have hterm (k : Fin 4) : DifferentiableAt ℝ (fun x => w k x • b k x) q :=
    DifferentiableAt.smul (𝕜' := ℝ) (hw k) (hb k)
  rw [fderiv_fun_sum (fun k _ => hterm k), _root_.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_fun_smul (𝕜' := ℝ) (hw k) (hb k)]
  exact add_comm _ _

private theorem columns_cancel (c : Fin 4 → Fin 4 → ℝ) (b : Fin 4 → V)
    (h : ∀ k, (∑ i : Fin 4, c i k) = 0) :
    (∑ i : Fin 4, ∑ k : Fin 4, c i k • b k) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← Finset.sum_smul, h k, zero_smul]

private theorem density_chain_contract (D : Matrix (Fin 4) (Fin 4) ℝ) (ρ : ℝ)
    (hdet : IsUnit D.det) (b : Fin 4 → Fin 4 → V) :
    (∑ i : Fin 4, ∑ k : Fin 4,
      (ρ * (D⁻¹) i k) • (∑ l : Fin 4, D l i • b k l)) = ρ • ∑ k : Fin 4, b k k := by
  classical
  calc
    _ = ∑ i : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, (ρ * (D l i * (D⁻¹) i k)) • b k l := by
      simp only [Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => ?_
      congr 1
      ring
    _ = ∑ k : Fin 4, ∑ i : Fin 4, ∑ l : Fin 4, (ρ * (D l i * (D⁻¹) i k)) • b k l :=
      Finset.sum_comm
    _ = ∑ k : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4, (ρ * (D l i * (D⁻¹) i k)) • b k l :=
      Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hD (l : Fin 4) :
          (∑ i : Fin 4, D l i * (D⁻¹) i k) = (1 : Matrix (Fin 4) (Fin 4) ℝ) l k := by
        rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv D hdet]
      calc
        _ = ∑ l : Fin 4, (ρ * (1 : Matrix (Fin 4) (Fin 4) ℝ) l k) • b k l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.sum_smul, ← Finset.mul_sum, hD l]
        _ = ∑ l : Fin 4, if l = k then ρ • b k l else 0 := by
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases h : l = k
          · subst l
            simp
          · simp [h]
        _ = _ := by simp

private theorem separate_identity_coefficients (G : Matrix (Fin 4) (Fin 4) ℝ)
    (b : Fin 4 → Fin 4 → V) :
    (∑ i : Fin 4, ∑ j : Fin 4, G i j • b i j) =
      (∑ i : Fin 4, b i i) +
        ∑ i : Fin 4, ∑ j : Fin 4, (G i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) • b i j := by
  classical
  have hDiag (i : Fin 4) :
      (∑ j : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) i j • b i j) = b i i := by
    calc
      _ = ∑ j : Fin 4, if i = j then b i j else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i = j
        · subst j
          simp
        · simp [h]
      _ = _ := by simp
  calc
    _ = ∑ i : Fin 4, ∑ j : Fin 4,
        ((1 : Matrix (Fin 4) (Fin 4) ℝ) i j • b i j +
          (G i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) • b i j) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← add_smul]
      congr 1
      ring
    _ = _ := by simp only [Finset.sum_add_distrib, hDiag]

set_option maxHeartbeats 1500000 in
private theorem conormal_divergence_impl
    (hGram : ExpectedSameJacobianHasItsActualGramDensity)
    (hRead : ExpectedSameConormalReadIsItsActualPiolaRead)
    (hPiola : ExpectedActualDensityInverseColumnIsDivergenceFree) :
    ExpectedActualConormalDivergence := by
  intro F U a hU hF hPos ha
  have hJ := the_same_actual_jacobian_has_its_closed_ordered_rows F U hU hF
  have hG := (the_same_actual_conormal_coefficients_are_smooth F U hU hF hPos).2.1
  have hv := pullback_values_smooth F U a hU hF ha
  refine ⟨?_, ?_⟩
  · intro i
    unfold conormalFlux
    exact ContDiffOn.sum fun j _ => (hG i j).smul (hv j)
  · intro q hq
    have hN := hU.mem_nhds hq
    have hFAt : DifferentiableAt ℝ F q := (hF.contDiffAt hN).differentiableAt (by simp)
    have haAt (k : Fin 4) : DifferentiableAt ℝ (a k) (F q) :=
      (ha k).differentiable (by simp) (F q)
    have hJAt (j l : Fin 4) : DifferentiableAt ℝ (fun x => jacobian F x j l) q :=
      ((hJ.1 j l).contDiffAt hN).differentiableAt (by simp)
    have hUnit : IsUnit (jacobian F q).det := (hGram F q).2.2 (hPos q hq)
    let W (i k : Fin 4) : E → ℝ := densityInverseEntry (jacobian F) i k
    let b (k : Fin 4) : E → V := a k ∘ F
    have hP := hPiola (jacobian F) q hJAt (hJ.2 q hq) hUnit.ne_zero
    have hW (i k : Fin 4) : DifferentiableAt ℝ (W i k) q := (hP.2 k).1 i
    have hZero (k : Fin 4) : (∑ i : Fin 4, fderiv ℝ (W i k) q (flatDir i)) = 0 :=
      (hP.2 k).2
    have hFlux (i : Fin 4) : conormalFlux F a i =ᶠ[nhds q]
        fun x => ∑ k : Fin 4, W i k x • b k x := by
      filter_upwards [hN] with x hx
      have h := hRead F x a (hPos x hx) i
      change conormalFlux F a i x =
        ∑ k : Fin 4, (actualPullbackVolume F x * ((jacobian F x)⁻¹) i k) • a k (F x) at h
      simpa only [W, b, densityInverseEntry, Function.comp_apply, (hGram F x).2.1] using h
    have hEach (i : Fin 4) :
        fderiv ℝ (conormalFlux F a i) q (flatDir i) =
          ∑ k : Fin 4, (fderiv ℝ (W i k) q (flatDir i) • b k q +
            W i k q • fderiv ℝ (b k) q (flatDir i)) := by
      rw [(hFlux i).fderiv_eq]
      exact ordered_sum_smul_derivative (W i) b q (flatDir i) (hW i)
        (fun k => (haAt k).comp q hFAt)
    have hChain (i k : Fin 4) :
        fderiv ℝ (b k) q (flatDir i) =
          ∑ l : Fin 4, jacobian F q l i • fderiv ℝ (a k) (F q) (physicalDir l) := by
      change fderiv ℝ (a k ∘ F) q (flatDir i) = _
      rw [fderiv_comp q (haAt k) hFAt]
      exact physical_linear_expansion (fderiv ℝ (a k) (F q)) (fderiv ℝ F q (flatDir i))
    have hCoefficient (i k : Fin 4) :
        W i k q = actualPullbackVolume F q * ((jacobian F q)⁻¹) i k := by
      simp only [W, densityInverseEntry, (hGram F q).2.1]
    calc
      _ = (∑ i : Fin 4, ∑ k : Fin 4, fderiv ℝ (W i k) q (flatDir i) • b k q) +
          (∑ i : Fin 4, ∑ k : Fin 4, W i k q • fderiv ℝ (b k) q (flatDir i)) := by
        simp only [hEach, Finset.sum_add_distrib]
      _ = _ := by
        rw [columns_cancel _ _ hZero, zero_add]
        simp only [hChain, hCoefficient]
        exact density_chain_contract (jacobian F q) (actualPullbackVolume F q) hUnit
          (fun k l => fderiv ℝ (a k) (F q) (physicalDir l))

set_option maxHeartbeats 1200000 in
private theorem flat_defect_impl (hDiv : ExpectedActualConormalDivergence) :
    ExpectedActualFlatDivergenceDefect := by
  intro F U a hU hF hPos ha q hq
  dsimp only
  have hExact := (hDiv F U a hU hF hPos ha).2 q hq
  have hv := pullback_values_smooth F U a hU hF ha
  have hG := (the_same_actual_conormal_coefficients_are_smooth F U hU hF hPos).2.1
  have hN := hU.mem_nhds hq
  let v := pullbackValue F a
  let G := actualConormalMatrix F
  have hProduct (i : Fin 4) :
      fderiv ℝ (conormalFlux F a i) q (flatDir i) =
        ∑ j : Fin 4, (fderiv ℝ (fun x => G x i j) q (flatDir i) • v j q +
          G q i j • fderiv ℝ (v j) q (flatDir i)) :=
    ordered_sum_smul_derivative (fun j x => G x i j) v q (flatDir i)
      (fun j => ((hG i j).contDiffAt hN).differentiableAt (by simp))
      (fun j => ((hv j).contDiffAt hN).differentiableAt (by simp))
  have hPrincipal := separate_identity_coefficients (G q)
    (fun i j => fderiv ℝ (v j) q (flatDir i))
  change (∑ i : Fin 4, fderiv ℝ (v i) q (flatDir i)) =
    actualPullbackVolume F q • physicalDiv a (F q) -
      (∑ i : Fin 4, ∑ j : Fin 4, fderiv ℝ (fun x => G x i j) q (flatDir i) • v j q) -
      (∑ i : Fin 4, ∑ j : Fin 4, (G q i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) •
        fderiv ℝ (v j) q (flatDir i))
  rw [← hExact]
  simp only [hProduct, Finset.sum_add_distrib]
  rw [hPrincipal]
  abel

theorem the_same_actual_conormal_flux_has_its_physical_divergence :
    ExpectedActualConormalDivergence :=
  conormal_divergence_impl
    OriginalNormalizedBallCapCarriesItsActualCovectorCurl.the_same_coordinate_jacobian_gives_the_actual_gram_and_density
    OriginalNormalizedBallCapCarriesItsActualCovectorCurl.the_same_conormal_flux_is_the_actual_piola_read
    OriginalBallCoordinatesHaveTheirActualPiolaCancellation.the_actual_density_inverse_column_has_zero_divergence

theorem the_same_flat_divergence_has_the_actual_two_coefficient_defects :
    ExpectedActualFlatDivergenceDefect :=
  flat_defect_impl the_same_actual_conormal_flux_has_its_physical_divergence

#print axioms the_same_actual_jacobian_has_its_closed_ordered_rows
#print axioms the_same_actual_conormal_coefficients_are_smooth
#print axioms the_same_actual_conormal_flux_has_its_physical_divergence
#print axioms the_same_flat_divergence_has_the_actual_two_coefficient_defects

end KnotHolonomy.ProofExecution20261113.OriginalNormalizedBallCapCarriesItsActualDivergence
