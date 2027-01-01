import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03Diagonal
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E07ModelJetL2
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open MeasureTheory Filter
open KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeWeakJetFaithfulness
open NativeEuclideanL2 NativeCompactMultipliers NativeInvariantSmoothing

/-- Literal finite tensor reconstruction of the original weak slots. This
uses the existing E07 finite decoder and the actual reverse index adapter. -/
def weakGraphTarget (d r m : ℕ) (J : WeakJetData d r m) : MatrixJetTarget d r m :=
  fun n => (tensorCoefficientCLM d r n.val).compLpL 2 volume
    (modelOrderedCoefficientL2 d r n.val
      (modelWeakJetOrderedCoefficients d r m J n.val (Nat.le_of_lt_succ n.isLt)))

theorem weakGraphTarget_tendsto (d r m : ℕ) (U : ℕ → WeakJetData d r m)
    (J : WeakJetData d r m) (h : ∀a, Tendsto (fun k => (U k).slot a) atTop (𝓝 (J.slot a))) :
    Tendsto (fun k => weakGraphTarget d r m (U k)) atTop (𝓝 (weakGraphTarget d r m J)) := by
  apply tendsto_pi_nhds.mpr
  intro n
  apply ((tensorCoefficientCLM d r n.val).compLpL 2 volume).continuous.tendsto _ |>.comp
  unfold modelOrderedCoefficientL2
  apply tendsto_finset_sum
  intro a ha
  exact ((modelOrderedSlotDecoder d r n.val a).compLpL 2 volume).continuous.tendsto _ |>.comp (h _)

theorem weakGraphTensor_schwartz_ae (d r m : ℕ) (f : SchwartzMap (NativeE d) (NativeE r))
    (n : ℕ) (hn : n ≤ m) :
    (modelOrderedCoefficientL2 d r n
      (modelWeakJetOrderedCoefficients d r m (schwartzWeakJet d r m f) n hn) :
        NativeE d → NativeOrdered d n (NativeE r)) =ᵐ[volume] (fun x => iteratedFDeriv ℝ n f x) := by
  have hk : ∀a : Fin n → Fin d,
      (((modelOrderedSlotDecoder d r n a).compLpL 2 volume
        (modelWeakJetOrderedCoefficients d r m (schwartzWeakJet d r m f) n hn a)) :
          NativeE d → NativeOrdered d n (NativeE r)) =ᵐ[volume]
      (fun x => modelOrderedSlotDecoder d r n a
        (weakSchwartzSlot d r n (reverseIndexEquiv d n a) f x)) := by
    intro a
    filter_upwards [(modelOrderedSlotDecoder d r n a).coeFn_compLpL
      (modelWeakJetOrderedCoefficients d r m (schwartzWeakJet d r m f) n hn a),
      (weakSchwartzSlot d r n (reverseIndexEquiv d n a) f).coeFn_toLp 2 volume] with x hx hy
    exact hx.trans (congrArg (modelOrderedSlotDecoder d r n a) hy)
  have hh := finiteLpSum_readback Finset.univ _ _ hk
  filter_upwards [hh] with x hx
  unfold modelOrderedCoefficientL2
  rw [hx,modelOrderedSlotDecoder_sum d]
  apply actualModelTensor_ext_basis
  intro a
  rw [actualModelTensorFromCoefficients_basis, weakSchwartzSlot_tensor_readback]
  congr 1
  funext j
  simp [reverseBasisTuple,reverseIndexEquiv]

theorem weakGraphTarget_schwartz (d r m : ℕ) (f : SchwartzMap (NativeE d) (NativeE r)) :
    weakGraphTarget d r m (schwartzWeakJet d r m f) = schwartzJetLinear d r m f := by
  funext n
  apply Lp.ext
  filter_upwards [(tensorCoefficientCLM d r n.val).coeFn_compLpL
    (modelOrderedCoefficientL2 d r n.val
      (modelWeakJetOrderedCoefficients d r m (schwartzWeakJet d r m f) n.val (Nat.le_of_lt_succ n.isLt))),
    weakGraphTensor_schwartz_ae d r m f n.val (Nat.le_of_lt_succ n.isLt),
    (schwartzCoefficient_memLp d r n.val f).coeFn_toLp] with x hx hy hz
  exact (hx.trans (congrArg (tensorCoefficientCLM d r n.val) hy)).trans hz.symm

theorem weakJetDiagonal_graph_tendsto (d r m : ℕ) (J : WeakJetData d r m) :
    Tendsto (fun j => completedGraphJets d r m
      (weakJetDiagonalCore d r m J j : SchwartzGraphCompletion d r m))
      atTop (𝓝 (weakGraphTarget d r m J)) := by
  have h := weakGraphTarget_tendsto d r m
    (fun j => schwartzWeakJet d r m (weakJetDiagonalSchwartz d r m J j)) J
    (weakJetDiagonal_slot_tendsto d r m J)
  have he : ∀j, completedGraphJets d r m
      (weakJetDiagonalCore d r m J j : SchwartzGraphCompletion d r m) =
      weakGraphTarget d r m (schwartzWeakJet d r m (weakJetDiagonalSchwartz d r m J j)) := by
    intro j
    rw [completedGraphJets_coe,weakGraphTarget_schwartz]
    rfl
  simpa only [he] using h

end NativeWeakJetFaithfulness
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.weakGraphTarget_tendsto
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.weakGraphTarget_schwartz
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.weakJetDiagonal_graph_tendsto
