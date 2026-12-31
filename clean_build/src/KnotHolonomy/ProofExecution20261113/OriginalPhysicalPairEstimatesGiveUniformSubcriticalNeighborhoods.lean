import KnotHolonomy.ProofExecution20261113.OriginalArbitraryCenterMetricHasUniformSmallPhysicalNeighborhoods
import KnotHolonomy.ProofExecution20261113.OriginalLinearNormalizationKeepsTheActualPhysicalMassOnEverySubregion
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
open OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound (ActualB2150NativeProjectedEnvelope)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (positiveProjectedPair nativePairRead)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open KnotHolonomy.ProofExecution20261113.OriginalArbitraryCenterMetricHasUniformSmallPhysicalNeighborhoods
open KnotHolonomy.ProofExecution20261113.OriginalLinearNormalizationKeepsTheActualPhysicalMassOnEverySubregion
open KnotHolonomy.ProofExecution20261113.OriginalLinearChartTransfersActualWeakRowsNullSetsAndIntegrals

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalPairEstimatesGiveUniformSubcriticalNeighborhoods

open private continuous_inverse_on_actual_compact from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau

private theorem projected_measurable (K : Set E4) (g : MetricField)
    (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (hK : MeasurableSet K) (hg : ContinuousOn g K) (hp : ∀ x ∈ K, (g x).PosDef)
    (hA : ∀ i, MemLp (A i) 4 ((volume : Measure E4).restrict K))
    (hJ : ∀ i j, MemLp (J i j) 2 ((volume : Measure E4).restrict K)) (p : Fin 6) :
    AEStronglyMeasurable (fun x => positiveProjectedPair (g x)
      (nativePairRead (curvatureRow (fun i => A i x) (fun i j => J i j x))) p)
      ((volume : Measure E4).restrict K) := by
  have hi := continuous_inverse_on_actual_compact hg hp
  have he (i j : Fin 4) : ContinuousOn (fun x => (g x)⁻¹ i j) K :=
    (continuous_id.matrix_elem i j).comp_continuousOn' hi
  have hc (q : Fin 6) : ContinuousOn (fun x => _root_.KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (g x) p q) K := by
    simp_rw [_root_.KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient_exact.1]
    apply (Real.continuous_sqrt.comp_continuousOn'
      (continuous_id.matrix_det.comp_continuousOn' hg)).mul
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    exact ((he _ _).mul (he _ _)).mul continuousOn_const
  let b := fun x => nativePairRead (curvatureRow (fun i => A i x) (fun i j => J i j x))
  have hb (q : Fin 6) : AEStronglyMeasurable (fun x => b x q)
      ((volume : Measure E4).restrict K) :=
    (_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau.the_actual_native_weak_curvature_has_its_local_l2_read K A J hA hJ
      (ASDGeometry.pairFirst q) (ASDGeometry.pairSecond q)).aestronglyMeasurable
  have hs : AEStronglyMeasurable
      (fun x => ∑ q : Fin 6, _root_.KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (g x) p q • b x q)
      ((volume : Measure E4).restrict K) :=
    Finset.aestronglyMeasurable_fun_sum _ fun q _ =>
      ((hc q).aemeasurable hK).aestronglyMeasurable.smul (hb q)
  exact (aestronglyMeasurable_const (b := (1 / 2 : ℝ))).smul ((hb p).add hs)

theorem the_same_subcritical_physical_rows_have_small_neighborhoods_from_actual_pointwise_projection_bounds :
  ∀ (m : ℕ) (_basis : OrthonormalBasis (Fin m) ℝ V)
    (c : E4) (K O U : Set E4) (g : MetricField) (σ : ℝ)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V) (E₀ : ℝ),
    let raw := fun n => nativeObservedEnergyDensity g (A n) (J n)
    IsCompact K → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K → c ∈ U →
    (σ = 1 ∨ σ = -1) → Measurable g →
    (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K) →
    (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g x i j) U) →
    (∀ x ∈ K, (g x).PosDef) →
    (∀ n, OriginalNativeAffineWeakRows K O (A n) (J n)) →
    (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K)) →
    (∀ n, IntegrableOn (raw n) K (volume : Measure E4)) →
    0 ≤ E₀ → (∀ n, (∫ x in K, raw n x) ≤ E₀) → E₀ < 4 * Real.pi^2 →
    (∀ L : E4 ≃L[ℝ] E4,
      let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
      let h := fun x : E4 => Pᵀ * (g (L x) * P)
      0 < σ * P.det → P.det = LinearMap.det L.toLinearEquiv.toLinearMap → h (L.symm c) = 1 →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure E4).restrict K,
        let F := curvatureRow (fun i => A n i x) (fun i j => J n i j x)
        let FL := fun (i j : Fin 4) => ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • F a b
        ∀ l : Fin 6, ‖positiveProjectedPair (Pᵀ * (g x * P)) (nativePairRead FL) l‖ ≤ M) →
    ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ Metric.closedBall c r ⊆ U ∧
      ∀ (n : ℕ) (W : Set E4), MeasurableSet W → W ⊆ Metric.closedBall c r →
        (∫ x in W, raw n x) < ε := by
  intro m basis c K O U g σ A J E₀ raw hK hO hU hUO hOK hc hσ hgm hgc hgs hgp
    hweak hA hi hE hbudget hsmall hpoint
  refine the_actual_weak_rows_at_an_arbitrary_center_have_uniform_small_neighborhoods
    m basis c K O U g σ A J E₀ hK hO hU hUO hOK hc hσ hgm hgc hgs hgp hweak hA hi
    hE hbudget hsmall ?_
  intro L P h Ap Jp hor hdet hnorm
  obtain ⟨M, hM, hb⟩ := hpoint L hor hdet hnorm
  refine ⟨M, hM, ?_⟩
  unfold ActualB2150NativeProjectedEnvelope
  intro d₀ F₀ ξ₀ n p
  obtain ⟨hw, hA', hae, _⟩ :=
    the_same_linear_chart_transfers_the_actual_weak_rows_null_sets_and_jacobians
      L K O (A n) (J n) hdet hK hO hOK (hweak n) (hA n)
  have hcurv :=
    (the_same_linear_normalization_keeps_the_actual_curvature_rows_and_mass_on_every_subregion
      L g K O (A n) (J n) hgp hdet hK hO hOK (hweak n) (hA n)).2.2.1
  have hK' := hK.measurableSet.preimage L.continuous.measurable
  have hsub : L ⁻¹' U ⊆ L ⁻¹' K := Set.preimage_mono (hUO.trans hOK)
  have hcont : ContinuousOn h (L ⁻¹' K) := by
    have hGram : ContinuousOn g K := continuousOn_pi.2 fun i => continuousOn_pi.2 (hgc i)
    have hmul : Continuous (fun B : Matrix (Fin 4) (Fin 4) ℝ => Pᵀ * (B * P)) :=
      (continuous_const : Continuous (fun _ : Matrix (Fin 4) (Fin 4) ℝ => Pᵀ)).matrix_mul
        ((continuous_id : Continuous (fun B : Matrix (Fin 4) (Fin 4) ℝ => B)).matrix_mul
          (continuous_const : Continuous (fun _ : Matrix (Fin 4) (Fin 4) ℝ => P)))
    exact hmul.comp_continuousOn' (hGram.comp L.continuous.continuousOn (fun _ hx => hx))
  have hpos (x : E4) (hx : x ∈ L ⁻¹' K) : (h x).PosDef := by
    have hne : P.det ≠ 0 := by
      rw [hdet]
      exact L.toLinearEquiv.isUnit_det'.ne_zero
    have hinj : Function.Injective P.mulVec := Matrix.mulVec_injective_of_det_ne_zero hne
    have hp := (hgp (L x) hx).conjTranspose_mul_mul_same hinj
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] at hp
    exact hp
  have hac : physicalVolume (L ⁻¹' U) d₀ ≪ (volume : Measure E4).restrict (L ⁻¹' K) :=
    (withDensity_absolutelyContinuous ((volume : Measure E4).restrict (L ⁻¹' U))
      (fun x => ENNReal.ofReal (d₀ x))).trans
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hsub le_rfl))
  have hm : AEStronglyMeasurable (fun x => ξ₀ n x p) (physicalVolume (L ⁻¹' U) d₀) :=
    (projected_measurable (L ⁻¹' K) h (Ap n) (Jp n) hK' hcont hpos hA' hw.2.1 p).mono_ac hac
  have hbound : ∀ᵐ x ∂physicalVolume (L ⁻¹' U) d₀, ‖ξ₀ n x p‖ ≤ M := by
    apply hac.ae_le
    filter_upwards [hae K _ (hb n), ae_restrict_mem (μ := (volume : Measure E4)) hK'] with x hx hxK
    have heq : F₀ n x = (fun i j => ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) •
        curvatureRow (fun k => A n k (L x)) (fun k l => J n k l (L x)) a b) :=
      funext fun i => funext fun j => hcurv x hxK i j
    change ‖positiveProjectedPair (h x) (nativePairRead (F₀ n x)) p‖ ≤ M
    rw [heq]
    exact hx p
  refine ⟨memLp_top_of_bound hm M hbound, ?_⟩
  rw [eLpNorm_exponent_top hm]
  exact eLpNormEssSup_le_of_ae_bound hbound

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalPairEstimatesGiveUniformSubcriticalNeighborhoods
