import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalFullPerturbedBodyHasItsActualEnergyControl
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallSpatialRowsControlTheirActualFlatRelativeChernIntegral

private theorem control_cubic {Y E : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {μ : Measure Y}
    (F a q : Lp E 2 μ) (f δ Q : Y → E)
    (hF : ⇑F =ᵐ[μ] f) (ha : ⇑a =ᵐ[μ] δ) (hq : ⇑q =ᵐ[μ] Q)
    (H C M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (haH : ‖a‖ ≤ H) (hH : H ≤ C * ‖F - q‖) (hQ : ‖q‖ ≤ M * H^2)
    (hsmall : C * M * H ≤ 1/2) :
    let J := fun y => inner ℝ (δ y) (f y - (1/3 : ℝ) • Q y)
    MemLp δ 2 μ ∧ MemLp Q 2 μ ∧
    (∫ y, ‖δ y‖^2 ∂μ) ≤ (2 * C)^2 * ‖F‖^2 ∧
    (∫ y, ‖Q y‖^2 ∂μ) ≤ ‖F‖^2 ∧
    Integrable J μ ∧ |∫ y, J y ∂μ| ≤ (8/3 : ℝ) * C * ‖F‖^2 := by
  intro J
  have h0 : 0 ≤ H := (norm_nonneg a).trans haH
  have h1 := hH.trans (mul_le_mul_of_nonneg_left (norm_sub_le F q) hC)
  have hqF : ‖q‖ ≤ ‖F‖ := by
    have hh : ‖q‖ ≤ 1/2 * (‖F‖ + ‖q‖) := by
      calc
        _ ≤ M * H^2 := hQ
        _ = M * H * H := by ring
        _ ≤ M * H * (C * (‖F‖ + ‖q‖)) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hM h0)
        _ = C * M * H * (‖F‖ + ‖q‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (add_nonneg (norm_nonneg _) (norm_nonneg _))
    linarith only [hh]
  have haF : ‖a‖ ≤ 2 * C * ‖F‖ := by
    calc
      _ ≤ C * (‖F‖ + ‖q‖) := haH.trans h1
      _ ≤ C * (‖F‖ + ‖F‖) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hqF) hC
      _ = _ := by ring
  let b := F - (1/3 : ℝ) • q
  have hb : ‖b‖ ≤ (4/3 : ℝ) * ‖F‖ := by
    refine (norm_sub_le F ((1/3 : ℝ) • q)).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1/3)]
    linarith only [hqF]
  have he : (fun y => inner ℝ (a y) (b y)) =ᵐ[μ] J := by
    filter_upwards [ha, hF, hq, Lp.coeFn_sub F ((1/3 : ℝ) • q), Lp.coeFn_smul (1/3 : ℝ) q]
      with y hay hFy hqy hsub hsmul
    simp only [J, b, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, hay, hFy, hqy]
  refine ⟨MemLp.ae_eq ha (Lp.memLp a), MemLp.ae_eq hq (Lp.memLp q), ?_, ?_,
    (L2.integrable_inner (𝕜 := ℝ) a b).congr he, ?_⟩
  · rw [read_integral_sq a δ ha, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) haF 2
  · rw [read_integral_sq q Q hq]
    exact pow_le_pow_left₀ (norm_nonneg _) hqF 2
  · have hint : (∫ y, J y ∂μ) = inner ℝ a b :=
      (integral_congr_ae he).symm.trans (L2.inner_def (𝕜 := ℝ) a b).symm
    rw [hint, ← Real.norm_eq_abs]
    calc
      _ ≤ ‖a‖ * ‖b‖ := norm_inner_le_norm (𝕜 := ℝ) a b
      _ ≤ (2 * C * ‖F‖) * ((4/3 : ℝ) * ‖F‖) :=
        mul_le_mul haF hb (norm_nonneg _) ((norm_nonneg a).trans haF)
      _ = _ := by ring

theorem the_same_actual_small_spatial_rows_control_the_flat_relative_cubic_integral :
  ∀ {K : Representative} {ν : ℕ} {P₀ : WeightedFamily K}
    (V : SmoothGradientOutput ν P₀) (π₀ : Perturbation) (A : SmoothConnection K)
    (ε C M L B : ℝ)
    (F G : Lp Triples 2 (patchedConeMeasure K (ν : ℝ))),
    0 ≤ C → 0 ≤ M → sliceAnalyticInputs V π₀ A ε C M L B F G → ‖F‖ < ε →
    ∃ A₀ : SmoothConnection K,
      let μ := patchedConeMeasure K (ν : ℝ)
      let δ := fun y => formRows ν A y - formRows ν A₀ y
      let q := quadraticRows ν A A₀
      let J := fun y => inner ℝ (δ y) (spatialRows ν A y - (1/3 : ℝ) • q y)
      (∀ y, spatialRows ν A₀ y = 0) ∧
      (∀ y, formRows ν (V.gradient π₀ A₀) y = 0) ∧
      MemLp δ 2 μ ∧ MemLp q 2 μ ∧
      (∫ y, ‖δ y‖^2 ∂μ) ≤ (2 * C)^2 * ‖F‖^2 ∧
      (∫ y, ‖q y‖^2 ∂μ) ≤ ‖F‖^2 ∧
      Integrable J μ ∧ |∫ y, J y ∂μ| ≤ (8/3 : ℝ) * C * ‖F‖^2 := by
  intro K ν P₀ V π₀ A ε C M L B F G hC hM h hsmall
  obtain ⟨A₀, H, a, q, hflat, hzero, ha, hq, haH, hH, hQ, hcut, _⟩ := h.2.2.2 hsmall
  refine ⟨A₀, ?_⟩
  intro μ δ Q J
  exact ⟨hflat, hzero, control_cubic F a q (spatialRows ν A) δ Q h.1 ha hq H C M
    hC hM haH hH hQ hcut⟩

end KnotHolonomy.ProofExecution20261113.OriginalSmallSpatialRowsControlTheirActualFlatRelativeChernIntegral
