import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03NativeCore
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ContDiff ENNReal
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeChartWeakJets
open NativeFiniteJets NativeCompactTestStages NativeEuclideanL2 NativeWeakJetFaithfulness NativeCompactMultipliers
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
variable {V : A.Chart → Type v} [∀i,NormedAddCommGroup (V i)] [∀i,InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V} {q : ℕ}
variable (R : NativeOrderedTensorData A V B q) (i : A.Chart) (w : Fin q → A.Model)
  (c : ℝ) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)

/-- Full-chart volume and continuity upgrade the actual weak coefficient
identity to a pointwise identity. No native completion injectivity is assumed. -/
theorem coefficientField_eq_of_test_action (m : ℕ)
    (s t : nativeChartStage R.toNativeLinearTransport i K)
    (h : ∀φ : compactTests A.dimension 3,
      weakTestPair A.dimension 3 ((coefficientWeakJet R i w c K hK hKU m s).slot
        (zeroJetIndex A.dimension m)) φ =
      weakTestPair A.dimension 3 ((coefficientWeakJet R i w c K hK hKU m t).slot
        (zeroJetIndex A.dimension m)) φ) :
    coefficientField R i w c K hK hKU s = coefficientField R i w c K hK hKU t := by
  have hs := (coefficientField_smooth R i w c K hK hKU s).continuous
  have ht := (coefficientField_smooth R i w c K hK hKU t).continuous
  apply (hs.ae_eq_iff_eq volume ht).mp
  apply ae_eq_of_compact_test_pairing A.dimension 3 _ _ hs.locallyIntegrable ht.locallyIntegrable
  intro φ
  simpa only [coefficientWeakJet_zero_physical, coefficientField_value] using h φ

/-- All actual tensor-slot actions detect the native tensor on this full chart.
This does not assert that unrelated chart lifts or native completions agree. -/
theorem native_tensor_eq_of_test_actions (m : ℕ)
    (s t : nativeChartStage R.toNativeLinearTransport i K)
    (h : ∀w : Fin q → A.Model, ∀φ : compactTests A.dimension 3,
      weakTestPair A.dimension 3 ((coefficientWeakJet R i w 1 K hK hKU m s).slot
        (zeroJetIndex A.dimension m)) φ =
      weakTestPair A.dimension 3 ((coefficientWeakJet R i w 1 K hK hKU m t).slot
        (zeroJetIndex A.dimension m)) φ) (x : A.Model) : s.val.val i x = t.val.val i x := by
  ext w
  apply (Geometry.GG37.nativeColour A V B i).injective
  have he := congrFun (coefficientField_eq_of_test_action R i w 1 K hK hKU m s t (h w)) x
  change nativeColourReadout B i w (s.val.val i x) = nativeColourReadout B i w (t.val.val i x)
  simpa only [coefficientField_value, one_smul] using he

/-- The same actions determine the actual graph-completion coefficient image,
not just its zeroth slot. -/
theorem coefficientGraphCompletion_eq_of_test_action (m : ℕ)
    (s t : nativeChartStage R.toNativeLinearTransport i K)
    (h : ∀φ : compactTests A.dimension 3,
      weakTestPair A.dimension 3 ((coefficientWeakJet R i w c K hK hKU m s).slot
        (zeroJetIndex A.dimension m)) φ =
      weakTestPair A.dimension 3 ((coefficientWeakJet R i w c K hK hKU m t).slot
        (zeroJetIndex A.dimension m)) φ) :
    coefficientGraphCompletion R i w c K hK hKU m s =
      coefficientGraphCompletion R i w c K hK hKU m t := by
  unfold coefficientGraphCompletion
  rw [weakJet_eq_of_zero_test_action A.dimension 3 m _ _ h]

end NativeChartWeakJets
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartWeakJets.coefficientField_eq_of_test_action
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartWeakJets.native_tensor_eq_of_test_actions
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartWeakJets.coefficientGraphCompletion_eq_of_test_action
