import KnotHolonomy.ProofExecution20261113.OriginalSignedMetricNormalizationCommutesWithEveryActualDeckRotation
import KnotHolonomy.ProofExecution20261113.OriginalLinearChartTransfersActualWeakRowsNullSetsAndIntegrals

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
open OriginalSignedMetricNormalizationCommutesWithEveryActualDeckRotation
open OriginalLinearChartTransfersActualWeakRowsNullSetsAndIntegrals
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalizedPhysicalChartsKeepTheSameDeckMetricAndAllConnectionRows

private theorem rotation_entries (R G : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (R * G * Rᵀ) i j = ∑ p : Fin 4, ∑ q : Fin 4, R i p * G p q * R j q := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem metric_intertwining (P R G : Matrix (Fin 4) (Fin 4) ℝ)
    (ht : Commute Pᵀ R) :
    Pᵀ * (R * G * Rᵀ * P) = R * (Pᵀ * (G * P)) * Rᵀ := by
  have hc : Rᵀ * P = P * Rᵀ := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
      congrArg Matrix.transpose ht.eq
  simp only [Matrix.mul_assoc]
  rw [hc, ← Matrix.mul_assoc Pᵀ R, ht.eq]
  simp only [Matrix.mul_assoc]

private theorem transform_rows (P R : Matrix (Fin 4) (Fin 4) ℝ)
    (T : V ≃ₗᵢ[ℝ] V) (u v : Fin 4 → V) (hc : Commute P R)
    (hu : ∀ a, u a = ∑ l : Fin 4, R l a • T (v l)) (i : Fin 4) :
    (∑ a : Fin 4, P a i • u a) = ∑ l : Fin 4, R l i • T (∑ a : Fin 4, P a l • v a) := by
  calc
    _ = ∑ l : Fin 4, (R * P) l i • T (v l) := by
      simp only [hu, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by rw [mul_comm]
    _ = ∑ l : Fin 4, (P * R) l i • T (v l) := by rw [hc.eq]
    _ = _ := by
      simp only [Matrix.mul_apply, Finset.sum_smul, map_sum, map_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by rw [mul_comm]

theorem the_actual_signed_normalizing_chart_conjugates_the_centered_rotations_and_transports_every_weak_connection_row :
  ∀ (ν ell : ℕ) [NeZero ν] (σ : ℝ)
    (c : E4) (K O U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V),
    let hctr := fun (k : ℤ) (x : E4) => c + integerDeck ν k (x - c)
    IsCompact K → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K → c ∈ U →
    (σ = 1 ∨ σ = -1) → Measurable g →
    (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K) →
    (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g x i j) U) →
    (∀ x ∈ K, (g x).PosDef) →
    (∀ j, OriginalNativeAffineWeakRows K O (A j) (J j)) →
    (∀ j i, MemLp (A j i) 4 ((volume : Measure E4).restrict K)) →
    ((∀ (k : ℤ) x, x ∈ U → hctr k x ∈ U → ∀ i j : Fin 4,
        g (hctr k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
          integerRotationEntry ν k i p * g x p q * integerRotationEntry ν k j q) ∧
      (∀ j (k : ℤ) i, A j i =ᵐ[((volume : Measure E4).restrict (U))] fun x =>
        ∑ l : Fin 4, integerRotationEntry ν k l i •
          actualAd (integerLift ν ell k)⁻¹ (A j l (hctr k x)))) →
    ∃ L : E4 ≃L[ℝ] E4,
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
    let x₀ := L.symm c
    let g₀ := fun x : E4 => Pᵀ * (g (L x) * P)
    let A₀ := fun (j : ℕ) (i : Fin 4) (x : E4) => ∑ a : Fin 4, P a i • A j a (L x)
    let centered := fun (k : ℤ) (x : E4) => x₀ + integerDeck ν k (x - x₀)
    0 < σ * P.det ∧ P.det = LinearMap.det L.toLinearEquiv.toLinearMap ∧
    (∀ (k : ℤ) x, L (centered k x) = hctr k (L x)) ∧
    g₀ x₀ = 1 ∧ Measurable g₀ ∧
    (∀ i l, ContinuousOn (fun x => g₀ x i l) (L ⁻¹' K)) ∧
    (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g₀ x i j) (L ⁻¹' U)) ∧
    (∀ x ∈ L ⁻¹' K, (g₀ x).PosDef) ∧
      (∀ (k : ℤ) x, x ∈ L ⁻¹' U → centered k x ∈ L ⁻¹' U → ∀ i j : Fin 4,
        g₀ (centered k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
          integerRotationEntry ν k i p * g₀ x p q * integerRotationEntry ν k j q) ∧
      (∀ j (k : ℤ) i, A₀ j i =ᵐ[((volume : Measure E4).restrict (L ⁻¹' U))] fun x =>
        ∑ l : Fin 4, integerRotationEntry ν k l i •
          actualAd (integerLift ν ell k)⁻¹ (A₀ j l (centered k x))) := by
  intro ν ell _ σ c K O U g A J hctr hK hO _ hUO hOK hc hσ hm hcont hdiff hpos hw hmem hcov
  obtain ⟨hg, ha⟩ := hcov
  let R : ℤ → Matrix (Fin 4) (Fin 4) ℝ := fun k i j => integerRotationEntry ν k i j
  have hrot (k : ℤ) (x : E4) (hx : x ∈ U) (hy : hctr k x ∈ U) :
      g (hctr k x) = R k * g x * (R k)ᵀ := by
    ext i j
    rw [rotation_entries]
    exact hg k x hx hy i j
  have hfix (k : ℤ) : hctr k c = c := by
    simp [hctr, integerDeck, ASDAdjoint.deckCoordinates]
  have hinv (k : ℤ) : g c = R k * g c * (R k)ᵀ := by
    have h := hrot k c hc (by rwa [hfix])
    rwa [hfix] at h
  obtain ⟨L, hL⟩ :=
    the_actual_oriented_normalizing_chart_commutes_with_each_spatial_deck_action_and_its_transpose
      ν (g c) σ (hpos c (hOK (hUO hc))) hσ hinv
  refine ⟨L, ?_⟩
  intro P x₀ g₀ A₀ centered
  have hnorm : Pᵀ * (g c * P) = 1 := hL.1
  have hor : 0 < σ * P.det := hL.2.1
  have hdetL : P.det = LinearMap.det L.toLinearEquiv.toLinearMap := hL.2.2.1
  have hcomm (k : ℤ) : Commute P (R k) ∧ Commute Pᵀ (R k) := (hL.2.2.2.1 k).2.2
  have hcenter (k : ℤ) (x : E4) : L (centered k x) = hctr k (L x) := by
    unfold centered hctr x₀
    rw [map_add, hL.2.2.2.2 k, map_sub, L.apply_symm_apply]
  refine ⟨hor, hdetL, hcenter, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold g₀ x₀
    rw [L.apply_symm_apply]
    exact hnorm
  · have hmul : Continuous (fun A : Matrix (Fin 4) (Fin 4) ℝ => Pᵀ * (A * P)) :=
      (continuous_const : Continuous (fun _ : Matrix (Fin 4) (Fin 4) ℝ => Pᵀ)).matrix_mul
        ((continuous_id : Continuous (fun A : Matrix (Fin 4) (Fin 4) ℝ => A)).matrix_mul
          (continuous_const : Continuous (fun _ : Matrix (Fin 4) (Fin 4) ℝ => P)))
    exact hmul.measurable.comp (hm.comp L.continuous.measurable)
  · intro i j
    have hcL (a b : Fin 4) : ContinuousOn (fun x => g (L x) a b) (L ⁻¹' K) :=
      (hcont a b).comp L.continuous.continuousOn (fun _ hx => hx)
    simp only [g₀, Matrix.mul_apply]
    exact continuousOn_finsetSum _ fun a _ => continuousOn_const.mul
      (continuousOn_finsetSum _ fun b _ => (hcL a b).mul continuousOn_const)
  · intro i j
    have hdL (a b : Fin 4) : ContDiffOn ℝ ∞ (fun x => g (L x) a b) (L ⁻¹' U) :=
      (hdiff a b).comp L.contDiff.contDiffOn (fun _ hx => hx)
    simp only [g₀, Matrix.mul_apply]
    exact ContDiffOn.sum fun a _ => contDiffOn_const.mul
      (ContDiffOn.sum fun b _ => (hdL a b).mul contDiffOn_const)
  · intro x hx
    have hdet : P.det ≠ 0 := fun he => by
      rw [he, mul_zero] at hor
      exact lt_irrefl _ hor
    have hinj : Function.Injective P.mulVec := Matrix.mulVec_injective_of_det_ne_zero hdet
    have hp := (hpos (L x) hx).conjTranspose_mul_mul_same hinj
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] at hp
    exact hp
  · intro k x hx hy i j
    have hy' : hctr k (L x) ∈ U := by rw [← hcenter]; exact hy
    have he : g₀ (centered k x) = R k * g₀ x * (R k)ᵀ := by
      unfold g₀
      rw [hcenter, hrot k (L x) hx hy']
      exact metric_intertwining P (R k) (g (L x)) (hcomm k).2
    rw [he]
    exact rotation_entries (R k) (g₀ x) i j
  · intro j k i
    have htr :=
      the_same_linear_chart_transfers_the_actual_weak_rows_null_sets_and_jacobians
        L K O (A j) (J j) hdetL hK hO hOK (hw j) (hmem j)
    let T := actualAd (integerLift ν ell k)⁻¹
    have ha' : ∀ᵐ y ∂(volume : Measure E4).restrict U, ∀ a : Fin 4,
        A j a y = ∑ l : Fin 4, R k l a • T (A j l (hctr k y)) :=
      ae_all_iff.mpr (fun a => ha j k a)
    have hpull := htr.2.2.1 U _ ha'
    filter_upwards [hpull] with x hx
    change (∑ a : Fin 4, P a i • A j a (L x)) =
      ∑ l : Fin 4, R k l i • T (∑ a : Fin 4, P a l • A j a (L (centered k x)))
    simp only [hcenter]
    exact transform_rows P (R k) T (fun a => A j a (L x))
      (fun l => A j l (hctr k (L x))) (hcomm k).1 hx i

end KnotHolonomy.ProofExecution20261113.OriginalNormalizedPhysicalChartsKeepTheSameDeckMetricAndAllConnectionRows
