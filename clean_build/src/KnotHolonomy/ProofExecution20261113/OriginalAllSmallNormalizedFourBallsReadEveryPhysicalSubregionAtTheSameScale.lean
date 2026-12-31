import KnotHolonomy.ProofExecution20261113.OriginalLinearNormalizationKeepsTheActualPhysicalMassOnEverySubregion
import KnotHolonomy.ProofExecution20261113.OriginalGoodAffineWindowsHaveTheirActualCoulombGauges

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
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball ClosedBall)
open OriginalPositivePlateauFitsTheActualInnerGoodBall
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)
set_option maxHeartbeats 18000000

open KnotHolonomy.ProofExecution20261113
open OriginalLinearNormalizationKeepsTheActualPhysicalMassOnEverySubregion

namespace KnotHolonomy.ProofExecution20261113.OriginalAllSmallNormalizedFourBallsReadEveryPhysicalSubregionAtTheSameScale

theorem the_actual_quartic_mass_at_one_common_scale_reads_every_original_subregion_of_every_member :
  ∀ (c : E4) (K O U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (L : E4 ≃L[ℝ] E4),
    let raw := fun j => nativeObservedEnergyDensity g (A j) (J j)
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
    let x₀ := L.symm c
    let g₀ := fun x : E4 => Pᵀ * (g (L x) * P)
    let A₀ := fun (j : ℕ) (i : Fin 4) (x : E4) => ∑ a : Fin 4, P a i • A j a (L x)
    let J₀ := fun (j : ℕ) (i l : Fin 4) (x : E4) =>
      ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b l) • J j a b (L x)
    let F₀ := fun j x => curvatureRow (fun i => A₀ j i x) (fun i l => J₀ j i l x)
    let d₀ := fun x : E4 => Real.sqrt ((g₀ x).det)
    IsCompact K → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K → c ∈ U →
    (∀ x ∈ K, (g x).PosDef) →
    (∀ j, OriginalNativeAffineWeakRows K O (A j) (J j)) →
    (∀ j i, MemLp (A j i) 4 ((volume : Measure E4).restrict K)) →
    P.det = LinearMap.det L.toLinearEquiv.toLinearMap →
    (∀ i l, ContinuousOn (fun x => g₀ x i l) (L ⁻¹' K)) →
    (∀ x ∈ L ⁻¹' K, (g₀ x).PosDef) →
    (∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧ Metric.closedBall c a ⊆ U ∧
      ∀ (j : ℕ) (W : Set E4), MeasurableSet W → W ⊆ Metric.closedBall c a →
        (∫ x in W, raw j x) < ε) →
    (∀ j, OriginalNativeAffineWeakRows (L ⁻¹' K) (L ⁻¹' O) (A₀ j) (J₀ j)) ∧
    (∀ j x, x ∈ L ⁻¹' K → ∀ i l, F₀ j x i l =
      ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b l) •
        curvatureRow (fun i => A j i (L x)) (fun i l => J j i l (L x)) a b) ∧
    ∃ e : ℕ → E4 → ℝ,
      (∀ j, Integrable (e j) (volume : Measure E4) ∧
        e j =ᵐ[(volume : Measure E4).restrict (L ⁻¹' U)] fun x =>
          protectedCurvatureDensity (d₀ x) g₀ x (F₀ j x)) ∧
      ∀ (r : ℕ → ℝ), Tendsto r atTop (𝓝 0) → (∀ n, 0 < r n) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
          let ψ := fun x : E4 => x₀ + r n • x
          (L ∘ ψ) '' ClosedBall ⊆ U ∧
          ∀ j, (∫ x in Ball, (r n)^4 * e j (ψ x)) < ε ∧
            ∀ Q : Set E4, MeasurableSet Q → Q ⊆ ClosedBall →
              (∫ x in Q, (r n)^4 * e j (ψ x)) = ∫ y in (L ∘ ψ) '' Q, raw j y := by
  intro c K O U g A J L raw P x₀ g₀ A₀ J₀ F₀ d₀ hK hO hU hUO hOK _ hg hw hA hdet hg₀ hp₀ hsmall
  have htrans (j : ℕ) :=
    the_same_linear_normalization_keeps_the_actual_curvature_rows_and_mass_on_every_subregion
      L g K O (A j) (J j) hg hdet hK hO hOK (hw j) (hA j)
  refine ⟨fun j => (htrans j).1, fun j => (htrans j).2.2.1, ?_⟩
  let e := fun j => nativeCutoffEnergyDensity (L ⁻¹' K) (fun _ => 1) g₀ (A₀ j) (J₀ j)
  have hcut (j : ℕ) :=
    the_actual_native_curvature_cutoff_keeps_its_own_energy
      (L ⁻¹' K) (L ⁻¹' K) (fun _ => 1) g₀ (A₀ j) (J₀ j)
      (L.toHomeomorph.isCompact_preimage.mpr hK) Subset.rfl continuous_const
      (fun _ _ => ⟨zero_le_one, le_rfl⟩) (fun _ _ => rfl)
      hg₀ hp₀ (htrans j).2.1 (htrans j).1.2.1
  have hi (j : ℕ) : Integrable (e j) (volume : Measure E4) := (hcut j).2.1
  have he (j : ℕ) : EqOn (e j) (nativeObservedEnergyDensity g₀ (A₀ j) (J₀ j)) (L ⁻¹' K) :=
    (hcut j).2.2.2.2.1
  have hUK := hUO.trans hOK
  refine ⟨e, ?_, ?_⟩
  · intro j
    refine ⟨hi j, ?_⟩
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E4))
      (hU.preimage L.continuous).measurableSet] with x hx
    exact he j (show x ∈ L ⁻¹' K from hUK hx)
  intro r hr hrpos ε hε
  obtain ⟨a, ha, haU, hmass⟩ := hsmall ε hε
  have hnh : L ⁻¹' Metric.closedBall c a ∈ 𝓝 x₀ := by
    have hx : L x₀ = c := L.apply_symm_apply c
    exact L.continuous.continuousAt.preimage_mem_nhds
      (by rw [hx]; exact Metric.closedBall_mem_nhds c ha)
  obtain ⟨δ, hδ, hδa⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnh
  filter_upwards [hr.eventually (gt_mem_nhds hδ)] with n hn
  intro ψ
  have hψ : MeasurableEmbedding ψ :=
    ((Homeomorph.smulOfNeZero (r n) (hrpos n).ne' : E4 ≃ₜ E4).trans
      (Homeomorph.addLeft x₀)).measurableEmbedding
  have hball : (L ∘ ψ) '' ClosedBall ⊆ Metric.closedBall c a := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : ‖x‖ ≤ 1 := by
      simpa only [ClosedBall, Metric.mem_closedBall, dist_zero_right] using hx
    refine hδa (show ψ x ∈ Metric.closedBall x₀ δ from ?_)
    rw [Metric.mem_closedBall, dist_eq_norm]
    change ‖x₀ + r n • x - x₀‖ ≤ δ
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hrpos n)]
    exact (mul_le_of_le_one_right (hrpos n).le hx').trans (le_of_lt hn)
  refine ⟨hball.trans haU, ?_⟩
  intro j
  have hread (Q : Set E4) (hm : MeasurableSet Q) (hQ : Q ⊆ ClosedBall) :
      (∫ x in Q, (r n)^4 * e j (ψ x)) = ∫ y in (L ∘ ψ) '' Q, raw j y := by
    have hψm := hψ.measurableSet_image.mpr hm
    have hsub : L '' (ψ '' Q) ⊆ K := by
      rw [Set.image_image]
      exact (image_mono hQ).trans (hball.trans (haU.trans hUK))
    have hLm := L.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hψm
    have hlin : (∫ x in L ⁻¹' (L '' (ψ '' Q)), nativeObservedEnergyDensity g₀ (A₀ j) (J₀ j) x) =
        ∫ y in L '' (ψ '' Q), raw j y :=
      (htrans j).2.2.2.2 _ hsub hLm
    rw [Set.preimage_image_eq _ L.injective, Set.image_image] at hlin
    refine Eq.trans ((the_actual_affine_quartic_mass_uses_its_own_image
      (e j) x₀ (r n) (hrpos n) (hi j)).2 Q hm) ?_
    refine Eq.trans ?_ hlin
    apply setIntegral_congr_fun hψm
    intro x hx
    exact he j (show x ∈ L ⁻¹' K from hsub ⟨x, hx, rfl⟩)
  refine ⟨?_, hread⟩
  have hm : MeasurableSet Ball := Metric.isOpen_ball.measurableSet
  have hsub : Ball ⊆ ClosedBall := Metric.ball_subset_closedBall
  rw [hread Ball hm hsub]
  have hLm : MeasurableSet ((L ∘ ψ) '' Ball) := by
    change MeasurableSet ((fun x => L (ψ x)) '' Ball)
    rw [← Set.image_image]
    exact L.toHomeomorph.measurableEmbedding.measurableSet_image.mpr
      (hψ.measurableSet_image.mpr hm)
  exact hmass j _ hLm ((image_mono hsub).trans hball)

end KnotHolonomy.ProofExecution20261113.OriginalAllSmallNormalizedFourBallsReadEveryPhysicalSubregionAtTheSameScale
