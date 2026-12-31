import KnotHolonomy.ProofExecution20261113.OriginalLinearNormalizationKeepsTheActualPhysicalMassOnEverySubregion
import KnotHolonomy.ProofExecution20261113.OriginalMetricChoosesItsActualOrientedSmoothNormalizedChart
import KnotHolonomy.ProofExecution20261113.OriginalWeakPhysicalChartHasUniformVanishingEnergyOnShrinkingBalls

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
open KnotHolonomy.ProofExecution20261113.OriginalLinearNormalizationKeepsTheActualPhysicalMassOnEverySubregion
open KnotHolonomy.ProofExecution20261113.OriginalMetricChoosesItsActualOrientedSmoothNormalizedChart
open KnotHolonomy.ProofExecution20261113.OriginalWeakPhysicalChartHasUniformVanishingEnergyOnShrinkingBalls

namespace KnotHolonomy.ProofExecution20261113.OriginalArbitraryCenterMetricHasUniformSmallPhysicalNeighborhoods

theorem the_actual_weak_rows_at_an_arbitrary_center_have_uniform_small_neighborhoods :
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
      let Ap := fun (n : ℕ) (i : Fin 4) (x : E4) => ∑ a : Fin 4, P a i • A n a (L x)
      let Jp := fun (n : ℕ) (i j : Fin 4) (x : E4) =>
        ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • J n a b (L x)
      0 < σ * P.det → P.det = LinearMap.det L.toLinearEquiv.toLinearMap → h (L.symm c) = 1 →
      ∃ M : ℝ, 0 ≤ M ∧ ActualB2150NativeProjectedEnvelope h (L ⁻¹' U) Ap Jp M) →
    ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ Metric.closedBall c r ⊆ U ∧
      ∀ (n : ℕ) (W : Set E4), MeasurableSet W → W ⊆ Metric.closedBall c r →
        (∫ x in W, raw n x) < ε := by
  intro m basis c K O U g σ A J E₀ raw hK hO hU hUO hOK hc hσ hgm hgc hgs hgp
    hweak hA hi hE hbudget hsmall henv ε hε
  obtain ⟨L, hor, hdet, hnorm, hm, hcont, hdiff, hpos⟩ :=
    the_same_original_metric_has_its_actual_smooth_normalized_linear_chart
      g K U c σ (hOK (hUO hc)) hσ hgm hgc hgs hgp
  let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
  let h := fun x : E4 => Pᵀ * (g (L x) * P)
  let Ap := fun (n : ℕ) (i : Fin 4) (x : E4) => ∑ a : Fin 4, P a i • A n a (L x)
  let Jp := fun (n : ℕ) (i j : Fin 4) (x : E4) =>
    ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • J n a b (L x)
  let x₀ := L.symm c
  have htrans (n : ℕ) :=
    the_same_linear_normalization_keeps_the_actual_curvature_rows_and_mass_on_every_subregion
      L g K O (A n) (J n) hgp hdet hK hO hOK (hweak n) (hA n)
  have hmass (n : ℕ) (S : Set E4) (hs : S ⊆ K) (hmS : MeasurableSet S) :
      (∫ x in L ⁻¹' S, nativeObservedEnergyDensity h (Ap n) (Jp n) x) =
      ∫ x in S, raw n x :=
    (htrans n).2.2.2.2 S hs hmS
  obtain ⟨M, hM, hforce⟩ := henv L hor hdet hnorm
  have hx : x₀ ∈ L ⁻¹' U := by
    change L (L.symm c) ∈ U
    rwa [L.apply_symm_apply]
  have hu := hU.preimage L.continuous
  obtain ⟨R, hR, hRU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds hx)
  obtain ⟨a, ha, haR, hballs⟩ :=
    (the_original_physical_curvature_energy_vanishes_on_all_moving_shrinking_balls
      m basis x₀ (L ⁻¹' K) (L ⁻¹' O) (L ⁻¹' U) (fun _ => 1) h Ap Jp M E₀ R id
      (L.toHomeomorph.isCompact_preimage.mpr hK) (hO.preimage L.continuous) hu
      (Set.preimage_mono hUO) (Set.preimage_mono hOK) hx continuous_const
      (fun _ _ => ⟨zero_le_one, le_rfl⟩) (fun _ _ => rfl)
      hnorm hm hcont hdiff hpos (fun n => (htrans n).1) (fun n => (htrans n).2.1)
      hM hforce hE (fun n => (hmass n K Subset.rfl hK.measurableSet).trans_le (hbudget n))
      hR hRU hsmall).1 ε hε
  let B := Metric.closedBall x₀ a
  have hBU : L '' B ⊆ U := by
    rintro _ ⟨x, hxB, rfl⟩
    exact hRU (Metric.closedBall_subset_closedBall haR hxB)
  have hBK := hBU.trans (hUO.trans hOK)
  have hBm : MeasurableSet (L '' B) :=
    L.toHomeomorph.measurableEmbedding.measurableSet_image.mpr Metric.isClosed_closedBall.measurableSet
  have hnh : L '' B ∈ 𝓝 c := by
    have hpre : L.symm ⁻¹' B ∈ 𝓝 c :=
      L.symm.continuous.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds x₀ ha)
    exact mem_of_superset hpre (fun y hy => ⟨L.symm y, hy, L.apply_symm_apply y⟩)
  obtain ⟨r, hr, hrB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnh
  refine ⟨r, hr, hrB.trans hBU, ?_⟩
  intro n W _hW hWr
  have hle : (∫ x in W, raw n x) ≤ ∫ x in L '' B, raw n x := by
    refine setIntegral_mono_set ((hi n).mono_set hBK) ?_ (hWr.trans hrB).eventuallySubset
    filter_upwards with x
    change 0 ≤ nativeObservedEnergyDensity g (A n) (J n) x
    unfold nativeObservedEnergyDensity
    exact mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  apply hle.trans_lt
  rw [← hmass n (L '' B) hBK hBm, Set.preimage_image_eq B L.injective]
  exact hballs n x₀ a (by simp)

end KnotHolonomy.ProofExecution20261113.OriginalArbitraryCenterMetricHasUniformSmallPhysicalNeighborhoods
