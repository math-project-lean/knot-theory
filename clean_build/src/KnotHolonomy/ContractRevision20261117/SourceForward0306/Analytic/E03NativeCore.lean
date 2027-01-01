import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03Onto
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E02OrderCoherence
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

def coefficientField (s : nativeChartStage R.toNativeLinearTransport i K) : A.Model → NativeE 3 :=
  (nativeCoefficientStageLinearMap R i w c K hK hKU s).val

theorem coefficientField_value (s : nativeChartStage R.toNativeLinearTransport i K) (x : A.Model) :
    coefficientField R i w c K hK hKU s x = c • nativeColourReadout B i w (s.val.val i x) := rfl

theorem coefficientField_smooth (s : nativeChartStage R.toNativeLinearTransport i K) :
    ContDiff ℝ ∞ (coefficientField R i w c K hK hKU s) :=
  (nativeCoefficientStageLinearMap R i w c K hK hKU s).property.1

theorem coefficientField_compact (s : nativeChartStage R.toNativeLinearTransport i K) :
    HasCompactSupport (coefficientField R i w c K hK hKU s) := by
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra hxK
  exact hx ((nativeCoefficientStageLinearMap R i w c K hK hKU s).property.2 x hxK)

/-- The original native full-chart compact-stage readout produces the
existing finite Euclidean weak object by actual IBP, not an assumed embedding. -/
def coefficientWeakJet (m : ℕ) (s : nativeChartStage R.toNativeLinearTransport i K) :
    WeakJetData A.dimension 3 m :=
  finiteCompactWeakJet A.dimension 3 m (coefficientField R i w c K hK hKU s)
    ((coefficientField_smooth R i w c K hK hKU s).of_le (by simp))
    (coefficientField_compact R i w c K hK hKU s)

theorem coefficientWeakJet_slot_pairing (m : ℕ) (s : nativeChartStage R.toNativeLinearTransport i K)
    (a : JetIndex A.dimension m) (φ : compactTests A.dimension 3) :
    weakTestPair A.dimension 3 ((coefficientWeakJet R i w c K hK hKU m s).slot a) φ =
      ∫x, inner ℝ (iteratedFDeriv ℝ a.1.val (coefficientField R i w c K hK hKU s) x
        (reverseBasisTuple A.dimension a.1.val a.2)) (φ.val x) := by
  exact weakTestPair_toLp_readback A.dimension 3 _
    (finiteCompactCoefficient_memLp A.dimension 3 m a.1.val (coefficientField R i w c K hK hKU s)
      ((coefficientField_smooth R i w c K hK hKU s).of_le (by simp))
      (coefficientField_compact R i w c K hK hKU s) (Nat.le_of_lt_succ a.1.isLt) a.2) φ

theorem coefficientWeakJet_zero_physical (m : ℕ) (s : nativeChartStage R.toNativeLinearTransport i K)
    (φ : compactTests A.dimension 3) :
    weakTestPair A.dimension 3 ((coefficientWeakJet R i w c K hK hKU m s).slot (zeroJetIndex A.dimension m)) φ =
      ∫x, inner ℝ (c • nativeColourReadout B i w (s.val.val i x)) (φ.val x) := by
  rw [coefficientWeakJet_slot_pairing]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    change inner ℝ (iteratedFDeriv ℝ 0 (coefficientField R i w c K hK hKU s) x
      (reverseBasisTuple A.dimension 0 Fin.elim0)) (φ.val x) = _
    rw [iteratedFDeriv_zero_apply,coefficientField_value])

/-- The previously proved actual graph inverse is now consumed by a literal
native core coefficient producer; this is not the native Hm/global identification. -/
def coefficientGraphCompletion (m : ℕ) (s : nativeChartStage R.toNativeLinearTransport i K) :
    SchwartzGraphCompletion A.dimension 3 m :=
  weakJetToGraphCompletion A.dimension 3 m (coefficientWeakJet R i w c K hK hKU m s)

theorem coefficientGraphCompletion_readback (m : ℕ) (s : nativeChartStage R.toNativeLinearTransport i K) :
    completedWeakJet A.dimension 3 m (coefficientGraphCompletion R i w c K hK hKU m s) =
      coefficientWeakJet R i w c K hK hKU m s := completedWeakJet_inverse _ _ _ _

theorem coefficientGraphCompletion_zero_physical (m : ℕ)
    (s : nativeChartStage R.toNativeLinearTransport i K) (φ : compactTests A.dimension 3) :
    weakTestPair A.dimension 3 ((completedWeakJet A.dimension 3 m
      (coefficientGraphCompletion R i w c K hK hKU m s)).slot (zeroJetIndex A.dimension m)) φ =
      ∫x, inner ℝ (c • nativeColourReadout B i w (s.val.val i x)) (φ.val x) := by
  rw [coefficientGraphCompletion_readback]
  exact coefficientWeakJet_zero_physical R i w c K hK hKU m s φ

end NativeChartWeakJets
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartWeakJets.coefficientWeakJet_slot_pairing
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartWeakJets.coefficientWeakJet_zero_physical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartWeakJets.coefficientGraphCompletion_zero_physical
