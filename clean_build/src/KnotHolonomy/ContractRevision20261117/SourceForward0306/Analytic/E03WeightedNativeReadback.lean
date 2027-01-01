import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03NativeLocalClosability
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ContDiff ENNReal
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeChartWeakJets
open NativeFiniteJets NativeCompactTestStages NativeEuclideanL2 NativeWeakJetFaithfulness NativeCompactMultipliers NativeMollifiers
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
variable {V : A.Chart → Type v} [∀i,NormedAddCommGroup (V i)] [∀i,InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V} {q : ℕ}
variable (R : NativeOrderedTensorData A V B q) (g : NativeMetricData A)
  (i : A.Chart) (w : Fin q → A.Model)
  (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)

/-- Exact integral meaning of the constructed weighted coefficient L2 norm:
one factor rho, not rho squared, and no replacement of physical mu. -/
theorem weightedCoefficientL2_norm_sq_integral (s : nativeChartStage R.toNativeLinearTransport i K) :
    ‖weightedCoefficientL2 R g i w K hK hKU s‖^2 =
      ∫x, nativeMetricDensity g i x * ‖nativeColourReadout B i w (s.val.val i x)‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [weightedCoefficientL2_ae R g i w K hK hKU s] with x hx
  rw [hx,real_inner_self_eq_norm_sq]
  change ‖Real.sqrt (nativeMetricDensity g i x) • (1 • nativeColourReadout B i w (s.val.val i x))‖^2 = _
  have hρ : 0 ≤ nativeMetricDensity g i x := Real.sqrt_nonneg _
  rw [one_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,
    Real.sq_sqrt hρ]

/-- The actual first weak slot is the L2 representative of the signed
covariant residual, tested on every compact vector test. This directly
consumes the native connection IBP, rather than naming a generic derivative. -/
theorem coefficientFirstSlot_covariant_pairing (C : LocalConnectionCoefficients A V)
    (s : nativeChartStage R.toNativeLinearTransport i K) (j : Fin A.dimension)
    (φ : compactTests A.dimension 3) :
    weakTestPair A.dimension 3 ((coefficientWeakJet R i w 1 K hK hKU 1 s).slot
      (firstJetIndex A.dimension j)) φ =
      ∫x, inner ℝ (nativeCovariantPrincipal R i w K C s
        (EuclideanSpace.basisFun (Fin A.dimension) ℝ j) x) (φ.val x) := by
  have he := (coefficientWeakJet R i w 1 K hK hKU 1 s).weak_step ⟨0,by decide⟩ Fin.elim0 j φ
  change weakTestPair A.dimension 3 ((coefficientWeakJet R i w 1 K hK hKU 1 s).slot
      (firstJetIndex A.dimension j)) φ =
    -weakTestPair A.dimension 3 ((coefficientWeakJet R i w 1 K hK hKU 1 s).slot
      (zeroJetIndex A.dimension 1)) (directionalCompactTest A.dimension 3
        (EuclideanSpace.basisFun (Fin A.dimension) ℝ j) φ) at he
  rw [he,coefficientWeakJet_zero_physical]
  simpa only [one_smul] using (nativeCovariantPrincipal_volume_ibp R i w K hK hKU C s
    (EuclideanSpace.basisFun (Fin A.dimension) ℝ j) φ).symm

/-- The limit annihilates every actual compact test, in the SAME local
weighted native setup. Its vanishing comes from the proved closability. -/
theorem nativeWeighted_closable_limit_test_action
    (s : ℕ → nativeChartStage R.toNativeLinearTransport i K) (j : Fin A.dimension)
    (a : ChartL2 A.dimension 3)
    (h0 : Tendsto (fun k => weightedCoefficientL2 R g i w K hK hKU (s k)) atTop (𝓝 0))
    (h1 : Tendsto (fun k => (coefficientWeakJet R i w 1 K hK hKU 1 (s k)).slot
      (firstJetIndex A.dimension j)) atTop (𝓝 a)) (φ : compactTests A.dimension 3) :
    weakTestPair A.dimension 3 a φ = 0 := by
  rw [nativeCoefficient_weighted_firstSlot_closable R g i w K hK hKU s j a h0 h1,
    weakTestPair_eq_inner,inner_zero_left]

end NativeChartWeakJets
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartWeakJets.weightedCoefficientL2_norm_sq_integral
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartWeakJets.coefficientFirstSlot_covariant_pairing
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartWeakJets.nativeWeighted_closable_limit_test_action
