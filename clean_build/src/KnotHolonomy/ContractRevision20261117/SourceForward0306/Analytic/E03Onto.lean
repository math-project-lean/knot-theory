import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03WeakGraphTarget
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeWeakJetFaithfulness
open NativeEuclideanL2 NativeCompactMultipliers

theorem completedGraphJets_isometry (d r m : ℕ) : Isometry (completedGraphJets d r m) := by
  apply Isometry.of_dist_eq
  intro u v
  rw [dist_eq_norm,dist_eq_norm,← map_sub,completedGraphJets_norm]

theorem weakGraphTarget_mem_completed_range (d r m : ℕ) (J : WeakJetData d r m) :
    weakGraphTarget d r m J ∈ Set.range (completedGraphJets d r m) := by
  apply (completedGraphJets_isometry d r m).isClosedEmbedding.isClosed_range.mem_of_tendsto
    (weakJetDiagonal_graph_tendsto d r m J)
  exact Eventually.of_forall (fun j => ⟨(weakJetDiagonalCore d r m J j : SchwartzGraphCompletion d r m), rfl⟩)

/-- Actual compact-core convergence in the SAME graph completion, derived
from graph isometry and the globally proved finite-slot diagonal sequence. -/
theorem weakJetDiagonal_core_tendsto_of_graph (d r m : ℕ) (J : WeakJetData d r m)
    (u : SchwartzGraphCompletion d r m) (hu : completedGraphJets d r m u = weakGraphTarget d r m J) :
    Tendsto (fun j => (weakJetDiagonalCore d r m J j : SchwartzGraphCompletion d r m))
      atTop (𝓝 u) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := tendsto_iff_norm_sub_tendsto_zero.mp (weakJetDiagonal_graph_tendsto d r m J)
  simpa only [← hu, ← map_sub, completedGraphJets_norm] using h

/-- Surjectivity onto the ORIGINAL existing Euclidean WeakJetData. Neither
core density nor a desired weak/completion identification is a premise. -/
theorem completedWeakJet_surjective (d r m : ℕ) : Function.Surjective (completedWeakJet d r m) := by
  intro J
  obtain ⟨u,hu⟩ := weakGraphTarget_mem_completed_range d r m J
  refine ⟨u,?_⟩
  apply weakJet_zeroSlot_injective d r m
  have hc := weakJetDiagonal_core_tendsto_of_graph d r m J u hu
  have hs := (completedWeakSlot d r m (zeroJetIndex d m)).continuous.tendsto u |>.comp hc
  exact tendsto_nhds_unique hs (weakJetDiagonal_completed_core_tendsto d r m J (zeroJetIndex d m))

/-- The chosen inverse is backed by the proved actual onto theorem. -/
def weakJetToGraphCompletion (d r m : ℕ) (J : WeakJetData d r m) : SchwartzGraphCompletion d r m :=
  Classical.choose (completedWeakJet_surjective d r m J)

theorem completedWeakJet_inverse (d r m : ℕ) (J : WeakJetData d r m) :
    completedWeakJet d r m (weakJetToGraphCompletion d r m J) = J :=
  Classical.choose_spec (completedWeakJet_surjective d r m J)

theorem weakJetToGraphCompletion_inverse (d r m : ℕ) (u : SchwartzGraphCompletion d r m) :
    weakJetToGraphCompletion d r m (completedWeakJet d r m u) = u :=
  completedWeakJet_injective d r m (completedWeakJet_inverse d r m _)

/-- Faithful and onto for the actual Euclidean weak object only. This does
not assert the still-unprovided native I03/I10/global physical binding. -/
def actualGraphWeakJetEquiv (d r m : ℕ) : SchwartzGraphCompletion d r m ≃ WeakJetData d r m where
  toFun := completedWeakJet d r m
  invFun := weakJetToGraphCompletion d r m
  left_inv := weakJetToGraphCompletion_inverse d r m
  right_inv := completedWeakJet_inverse d r m

theorem weakJetDiagonal_core_tendsto (d r m : ℕ) (J : WeakJetData d r m) :
    Tendsto (fun j => (weakJetDiagonalCore d r m J j : SchwartzGraphCompletion d r m))
      atTop (𝓝 (weakJetToGraphCompletion d r m J)) := by
  obtain ⟨u,hu⟩ := weakGraphTarget_mem_completed_range d r m J
  have hc := weakJetDiagonal_core_tendsto_of_graph d r m J u hu
  have he : completedWeakJet d r m u = J := by
    apply weakJet_zeroSlot_injective d r m
    exact tendsto_nhds_unique
      ((completedWeakSlot d r m (zeroJetIndex d m)).continuous.tendsto u |>.comp hc)
      (weakJetDiagonal_completed_core_tendsto d r m J (zeroJetIndex d m))
  have hi : u = weakJetToGraphCompletion d r m J :=
    completedWeakJet_injective d r m (he.trans (completedWeakJet_inverse d r m J).symm)
  exact hi ▸ hc

end NativeWeakJetFaithfulness
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.completedWeakJet_surjective
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.actualGraphWeakJetEquiv
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.weakJetDiagonal_core_tendsto
