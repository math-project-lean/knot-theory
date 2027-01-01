import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03NativeFaithfulness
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
variable (R : NativeOrderedTensorData A V B q) (i : A.Chart)
  (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)

/-- Only the actual finite ordered coordinate family is needed to detect the
native tensor. The faithful colour frame and tensor reconstruction are reused. -/
theorem native_tensor_eq_of_finite_test_actions (m : ℕ)
    (s t : nativeChartStage R.toNativeLinearTransport i K)
    (h : ∀a : Fin q → Fin A.dimension, ∀φ : compactTests A.dimension 3,
      weakTestPair A.dimension 3 ((coefficientWeakJet R i
        (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j)) 1 K hK hKU m s).slot
        (zeroJetIndex A.dimension m)) φ =
      weakTestPair A.dimension 3 ((coefficientWeakJet R i
        (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j)) 1 K hK hKU m t).slot
        (zeroJetIndex A.dimension m)) φ) (x : A.Model) : s.val.val i x = t.val.val i x := by
  apply KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients.actualModelTensor_ext_basis
  intro a
  apply (Geometry.GG37.nativeColour A V B i).injective
  have he := congrFun (coefficientField_eq_of_test_action R i
    (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j)) 1 K hK hKU m s t (h a)) x
  change nativeColourReadout B i (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j)) (s.val.val i x) =
    nativeColourReadout B i (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j)) (t.val.val i x)
  simpa only [coefficientField_value, one_smul] using he

/-- Actual graph coefficient images give a faithful readback of the original
native chart section, using exactly the finite ordered coordinate slots. -/
theorem native_tensor_eq_of_finite_graph_images (m : ℕ)
    (s t : nativeChartStage R.toNativeLinearTransport i K)
    (h : ∀a : Fin q → Fin A.dimension,
      coefficientGraphCompletion R i (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j))
        1 K hK hKU m s =
      coefficientGraphCompletion R i (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j))
        1 K hK hKU m t) (x : A.Model) : s.val.val i x = t.val.val i x := by
  apply native_tensor_eq_of_finite_test_actions R i K hK hKU m s t _ x
  intro a φ
  have he := congrArg (completedWeakJet A.dimension 3 m) (h a)
  rw [coefficientGraphCompletion_readback, coefficientGraphCompletion_readback] at he
  rw [he]

/-- Zeroth native coefficient actions also determine every literal covariant
jet on the same chart through its original recursive connection formula. -/
theorem native_covariant_jet_eq_of_finite_graph_images (C : LocalConnectionCoefficients A V)
    (m : ℕ) (s t : nativeChartStage R.toNativeLinearTransport i K)
    (h : ∀a : Fin q → Fin A.dimension,
      coefficientGraphCompletion R i (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j))
        1 K hK hKU m s =
      coefficientGraphCompletion R i (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j))
        1 K hK hKU m t) (n : ℕ) :
    orderedCovariantTensorJet C s.val n i = orderedCovariantTensorJet C t.val n i := by
  induction n with
  | zero => exact funext (native_tensor_eq_of_finite_graph_images R i K hK hKU m s t h)
  | succ n ih =>
    funext x
    simp only [orderedCovariantTensorJet_succ]
    rw [ih]

end NativeChartWeakJets
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartWeakJets.native_tensor_eq_of_finite_test_actions
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartWeakJets.native_tensor_eq_of_finite_graph_images

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartWeakJets.native_covariant_jet_eq_of_finite_graph_images
