import KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
import KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
import KnotHolonomy.ProofExecution20261113.OriginalGoodAffineWindowsHaveTheirActualCoulombGauges
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ContDiff ENNReal NNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow bracket)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeObservedEnergyDensity)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (metricTwoSquare)
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 6000000
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedMetricNormalizationCommutesWithEveryActualDeckRotation

open private spatialRotation_apply from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions

private theorem deck_matrix (ν : ℕ) [NeZero ν] (k : ℤ) :
    let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let T : Matrix (Fin 4) (Fin 4) ℝ := fun i j => integerRotationEntry ν k i j
    Tᵀ * T = 1 ∧ T * Tᵀ = 1 ∧
      (∀ i, T 0 i = if 0 = i then 1 else 0) ∧
      ∃ f : E4 →ₗ[ℝ] E4, LinearMap.toMatrix b b f = T ∧ ∀ x, f x = integerDeck ν k x := by
  intro b T
  obtain ⟨O, ho, _⟩ := the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions ν 0
  let u := O (Multiplicative.ofAdd (k : ZMod ν))
  let f := u.toLinearEquiv.toLinearMap
  have hf (x : E4) : f x = integerDeck ν k x := ho k x
  have hb (i : Fin 4) : b i = S4StereographicMetric.basis i :=
    EuclideanSpace.basisFun_apply (Fin 4) ℝ i
  have hentry (i j : Fin 4) : T i j = integerDeck ν k (S4StereographicMetric.basis j) i := by
    change inner ℝ (S4StereographicMetric.basis i) (integerDeck ν k (S4StereographicMetric.basis j)) = _
    rw [S4StereographicMetric.basis, EuclideanSpace.inner_single_left, map_one, one_mul]
  have hmat : LinearMap.toMatrix b b f = T := by
    ext i j
    rw [LinearMap.toMatrix_apply, hb, hf, hentry]
    unfold b
    rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  have hu : T ∈ Matrix.unitaryGroup (Fin 4) ℝ := by
    rw [← hmat]
    exact u.toMatrix_mem_unitaryGroup (EuclideanSpace.basisFun (Fin 4) ℝ)
      (EuclideanSpace.basisFun (Fin 4) ℝ)
  have hrow (i : Fin 4) : T 0 i = if 0 = i then 1 else 0 := by
    have hfix (x : E4) : integerDeck ν k x 0 = x 0 :=
      (spatialRotation_apply (ASDAdjoint.deckCircle ν k) x).1
    rw [hentry, hfix, S4StereographicMetric.basis]
    rw [EuclideanSpace.single, PiLp.single_apply]
  refine ⟨?_, ?_, hrow, f, hmat, hf⟩
  · simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Matrix.mem_unitaryGroup_iff'.mp hu
  · simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Matrix.mem_unitaryGroup_iff.mp hu

private theorem reflection_commutes (T : Matrix (Fin 4) (Fin 4) ℝ)
    (ht : T * Tᵀ = 1) (hr : ∀ i, T 0 i = if 0 = i then 1 else 0) (σ : ℝ) :
    Commute (Matrix.diagonal (fun i : Fin 4 => if i = 0 then σ else 1)) T := by
  have hc (i : Fin 4) : T i 0 = if i = 0 then 1 else 0 := by
    have he := congrArg (fun B : Matrix (Fin 4) (Fin 4) ℝ => B i 0) ht
    change (T * Tᵀ) i 0 = (1 : Matrix (Fin 4) (Fin 4) ℝ) i 0 at he
    simpa [Matrix.mul_apply, hr, Matrix.one_apply, mul_ite] using he
  unfold Commute SemiconjBy
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      rw [mul_comm]
    · rw [hr, ite_eq_right (Ne.symm hj), mul_zero, zero_mul]
  · by_cases hj : j = 0
    · subst j
      rw [hc]
      simp only [ite_eq_right hi, mul_zero, zero_mul]
    · rw [ite_eq_right hi, ite_eq_right hj, one_mul, mul_one]

private theorem inverse_commutes (S Q T : Matrix (Fin 4) (Fin 4) ℝ)
    (hSQ : S * Q = 1) (hQS : Q * S = 1) (h : Commute S T) : Commute Q T := by
  show Q * T = T * Q
  calc
    Q * T = Q * (T * (S * Q)) := by rw [hSQ, Matrix.mul_one]
    _ = Q * ((S * T) * Q) := by rw [← Matrix.mul_assoc T, h.eq]
    _ = T * Q := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQS, Matrix.one_mul]

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem the_actual_oriented_normalizing_chart_commutes_with_each_spatial_deck_action_and_its_transpose :
  ∀ (ν : ℕ) [NeZero ν] (G : Matrix (Fin 4) (Fin 4) ℝ) (σ : ℝ),
    let R : ℤ → Matrix (Fin 4) (Fin 4) ℝ := fun k i j => integerRotationEntry ν k i j
    G.PosDef → (σ = 1 ∨ σ = -1) →
    (∀ k : ℤ, G = R k * G * (R k)ᵀ) →
    ∃ L : E4 ≃L[ℝ] E4,
      let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
      Pᵀ * (G * P) = 1 ∧ 0 < σ * P.det ∧ P.det = LinearMap.det L.toLinearEquiv.toLinearMap ∧
      (∀ k : ℤ, (R k)ᵀ * R k = 1 ∧ R k * (R k)ᵀ = 1 ∧ Commute P (R k) ∧ Commute Pᵀ (R k)) ∧
      (∀ (k : ℤ) (x : E4), L (integerDeck ν k x) = integerDeck ν k (L x)) := by
  intro ν _ G σ R hG hσ hinv
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let S := CFC.sqrt G
  let Q := S⁻¹
  have hS₀ := CFC.sqrt_nonneg G
  have hS₂ : S * S = G := CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg
  have hSunit : IsUnit S := (CFC.isUnit_sqrt_iff G hG.posSemidef.nonneg).2 hG.isUnit
  have hDetUnit : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).1 hSunit
  have hST : Sᵀ = S := by
    have h := (Matrix.nonneg_iff_posSemidef.mp hS₀).isHermitian.eq
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hQT : Qᵀ = Q := by simp [Q, Matrix.transpose_nonsing_inv, hST]
  have hSQ : S * Q = 1 := Matrix.mul_nonsing_inv S hDetUnit
  have hQS : Q * S = 1 := Matrix.nonsing_inv_mul S hDetUnit
  have hdet : 0 ≤ S.det := (Matrix.nonneg_iff_posSemidef.mp hS₀).det_nonneg
  have hQdet : 0 < Q.det := by
    refine pos_of_mul_pos_right ?_ hdet
    rw [← Matrix.det_mul, hSQ, Matrix.det_one]
    exact zero_lt_one
  have hQG : Qᵀ * (G * Q) = 1 := by
    rw [hQT, ← hS₂, Matrix.mul_assoc S S Q, hSQ, Matrix.mul_one, hQS]
  let d : Fin 4 → ℝ := fun i => if i = 0 then σ else 1
  let D := Matrix.diagonal d
  have hD : Dᵀ * D = 1 := by
    have hd : (fun i => d i * d i) = fun _ => (1 : ℝ) := by
      funext i
      by_cases hi : i = 0
      · simpa only [d, ite_eq_left hi] using hσσ
      · simp [d, hi]
    unfold D
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, hd, Matrix.diagonal_one]
  have hDdet : D.det = σ := by
    unfold D
    rw [Matrix.det_diagonal, Fin.prod_univ_succ]
    simp [d]
  let A := Q * D
  have hAG : Aᵀ * (G * A) = 1 := by
    unfold A
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc G Q D, Matrix.mul_assoc Dᵀ Qᵀ,
      ← Matrix.mul_assoc Qᵀ (G * Q) D, hQG, Matrix.one_mul, hD]
  have hA : 0 < σ * A.det := by
    unfold A
    rw [Matrix.det_mul, hDdet, mul_comm Q.det σ, ← mul_assoc, hσσ, one_mul]
    exact hQdet
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr fun h => by
    rw [h, mul_zero] at hA
    exact (lt_irrefl _ hA)
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let L : E4 ≃L[ℝ] E4 := (Matrix.toLinearEquiv b A hu).toContinuousLinearEquiv
  have hm : LinearMap.toMatrix b b L.toLinearEquiv.toLinearMap = A := by
    change LinearMap.toMatrix b b (Matrix.toLin b b A) = A
    exact LinearMap.toMatrix_toLin b b A
  have hb (i : Fin 4) : b i = S4StereographicMetric.basis i := by
    exact EuclideanSpace.basisFun_apply (Fin 4) ℝ i
  refine ⟨L, ?_⟩
  intro P
  have hp : P = A := by
    ext a i
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M a i) hm
    change LinearMap.toMatrix b b L.toLinearEquiv.toLinearMap a i = A a i at h
    rw [LinearMap.toMatrix_apply, hb] at h
    unfold b at h
    rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr] at h
    exact h
  rw [hp]
  have hcomm (k : ℤ) :
      (R k)ᵀ * R k = 1 ∧ R k * (R k)ᵀ = 1 ∧ Commute A (R k) ∧ Commute Aᵀ (R k) := by
    obtain ⟨h₁, h₂, hr, _⟩ := deck_matrix ν k
    have horth : (R k)ᵀ * R k = 1 := h₁
    have hGR : Commute G (R k) := by
      show G * R k = R k * G
      calc
        G * R k = (R k * G * (R k)ᵀ) * R k := congrArg (fun B => B * R k) (hinv k)
        _ = R k * G := by rw [Matrix.mul_assoc, horth, Matrix.mul_one]
    have hSR : Commute S (R k) := hGR.cfcₙ_nnreal NNReal.sqrt
    have hQR := inverse_commutes S Q (R k) hSQ hQS hSR
    have hDR : Commute D (R k) := reflection_commutes (R k) h₂ hr σ
    refine ⟨h₁, h₂, hQR.mul_left hDR, ?_⟩
    unfold A
    rw [Matrix.transpose_mul, hQT, show Dᵀ = D from Matrix.diagonal_transpose d]
    exact hDR.mul_left hQR
  refine ⟨hAG, hA, (congrArg Matrix.det hm).symm.trans (LinearMap.det_toMatrix b _), hcomm, ?_⟩
  intro k x
  obtain ⟨f, hf, hx⟩ := (deck_matrix ν k).2.2.2
  have hf' : LinearMap.toMatrix b b f = R k := hf
  let g := L.toLinearEquiv.toLinearMap
  have hgf : g.comp f = f.comp g := by
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_comp b b b,
      hf', show LinearMap.toMatrix b b g = A from hm]
    exact (hcomm k).2.2.1.eq
  rw [← hx x, ← hx (L x)]
  exact LinearMap.congr_fun hgf x

end KnotHolonomy.ProofExecution20261113.OriginalSignedMetricNormalizationCommutesWithEveryActualDeckRotation
