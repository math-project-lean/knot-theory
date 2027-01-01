import KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalJetNorm

/-!
The reverse norm comparison actually needed at the axis. A fixed compact
baseline metric lower bound is selected before every shift and physical
tensor. All tensor slots use the same genuine translated differential;
only its original off-axis fiber isometry is evaluated.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualTranslatedIntrinsicNorm
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeOrbifoldBaseDifferential NativeTranslatedCoverGradient
open NativeNormalCoverMetricRegularity NativeNormalCoverMetricBounds
open NativeMetricCoordinates NativeMetricPullbackEnergyBound
open NativeRiemannianParameterGram
open KnotHolonomy.ContractRevision20261029
open ActualTranslatedNormalReference ActualTranslatedNormalTensorJet
open ActualTranslatedNormalJetNorm

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- The constant belongs to the fixed baseline patch, before the outward
translation and before the actual tensor. No bound on the physical
curvature or on an axis-totalized gauge is an input. -/
theorem actualTranslatedNormalTensor_compact_intrinsic_norm_bound
    (hS : S.GeometryConditions) (s : Completion.Surface d)
    (Q : Set (Model 4)) (hQ : IsCompact Q) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ B : ℝ, 0 < B ∧ ∀ (side : Bool) (anchor : endSource (G := S.completion) side)
      (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
      (T : CovariantTensor S.bundle 2)
      (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart),
      z.val ∈ Q →
      (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side →
      1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val →
      ‖CovariantWeakSobolev.weightedTensor AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) T
        (nativeTranslatedCoverBase S side anchor c hc q₀ s z.val)‖ ≤
        B * ‖actualTranslatedNormalTensor S side anchor c hc q₀ s T z.val‖ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨a,ha,hlower⟩ := actualCoverMetricTensor_compact_lower_bound nu
    (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s)
    (hS.metric.2.1.2.1 s) Q hQ
  have hfac : 0 < (1+a⁻¹)^2 := sq_pos_of_pos (by positivity)
  refine ⟨4*(1+a⁻¹)^2,mul_pos (by norm_num) hfac,?_⟩
  intro side anchor c hc q₀ T z hz hend ht
  let q := nativeTranslatedCoverBase S side anchor c hc q₀ s z.val
  let L : Model 4 →ₗ[ℝ] TangentSpace (𝓡 4) q :=
    (actualParameterTangent S.completion
      (nativeTranslatedCoverBase S side anchor c hc q₀ s) z.val).toLinearMap
  let C := actualTranslatedNormalTensor S side anchor c hc q₀ s T z.val
  have hL : ∀ v : Model 4, a * ‖v‖^2 ≤ S.metricData.metric.tensor q (L v) (L v) := by
    intro v
    change a * ‖v‖^2 ≤ S.metricData.metric.tensor
      (nativeTranslatedCoverBase S side anchor c hc q₀ s z.val)
      (actualParameterTangent S.completion (nativeTranslatedCoverBase S side anchor c hc q₀ s) z.val v)
      (actualParameterTangent S.completion (nativeTranslatedCoverBase S side anchor c hc q₀ s) z.val v)
    rw [actualTranslatedNormal_parameter_metric S hS side anchor c hc q₀ s z hend ht]
    exact hlower z.val hz v
  obtain ⟨v,hv,hvbound⟩ := actualMetricFrame_pullback_bound S.metricData.metric q L a ha hL
  have hentry (i j : Fin 4) :
      ‖T q ![metricFrame S.metricData.metric q i,metricFrame S.metricData.metric q j]‖ ≤
        ‖C‖ * (1+a⁻¹)^2 := by
    have hvec : (fun k : Fin 2 => L (![v i,v j] k)) =
        ![metricFrame S.metricData.metric q i,metricFrame S.metricData.metric q j] := by
      funext k
      fin_cases k
      · exact hv i
      · exact hv j
    have hn : ‖C ![v i,v j]‖ =
        ‖T q (fun k : Fin 2 => L (![v i,v j] k))‖ :=
      actualTranslatedNormalFiberMap_norm S side anchor c hc q₀ s z hend _
    rw [hvec] at hn
    rw [← hn]
    have hp := ContinuousMultilinearMap.le_mul_prod_of_opNorm_le_of_le
      (m := ![v i,v j]) (b := fun _ : Fin 2 => 1+a⁻¹) (le_refl ‖C‖)
      (by intro k; fin_cases k <;> exact hvbound _)
    simpa only [Fin.prod_univ_two,pow_two] using hp
  have henergy :
      ‖CovariantWeakSobolev.weightedTensor AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) T q‖^2 ≤
        (4*(1+a⁻¹)^2 * ‖C‖)^2 := by
    rw [actualWeightedTwoTensor_norm_sq]
    calc
      _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, (‖C‖ * (1+a⁻¹)^2)^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        exact (sq_le_sq₀
          (norm_nonneg (T q ![metricFrame S.metricData.metric q i,metricFrame S.metricData.metric q j]))
          (mul_nonneg (norm_nonneg C) hfac.le)).mpr
          (hentry i j)
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        ring
  have hp : 0 ≤ 4*(1+a⁻¹)^2 * ‖C‖ :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hfac.le) (norm_nonneg C)
  exact (sq_le_sq₀ (norm_nonneg _) hp).mp henergy

#print axioms actualTranslatedNormalTensor_compact_intrinsic_norm_bound
end KnotHolonomy.ContractRevision20261030.ActualTranslatedIntrinsicNorm
