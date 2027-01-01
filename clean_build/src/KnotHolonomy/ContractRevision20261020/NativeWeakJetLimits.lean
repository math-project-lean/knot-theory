import KnotHolonomy.ContractRevision20261020.NativeWeakDerivativeLimits

/-! Limit identities for one ORIGINAL finite dependent weak-jet family.
Each order remains an actual tensor on the same bundle. Local L² membership
at every original order is recovered from the definition, and every adjacent
weak derivative identity is passed to the limit through its actual tests. -/
noncomputable section
set_option autoImplicit false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
  [MeasurableSpace M] (μ : Measure M) (weight : M → ℝ) (p k : ℕ)

/-- Every actual order in an original weak-jet witness is locally L² in
every fixed original chart. The successor fact comes from that same family's
original weak derivative output, including when the initial order is zero. -/
theorem nativeWeakJet_locallyL2
    (J : WeakJetFamily (n := n) (V := V) p k)
    (hJ : IsWeakJet F g A b μ weight p k J) :
    ∀ (j : Fin (k + 1)) (q : M) (index : Fin (tensorRank p j.val) → Fin n)
      (out : Fin r), LocallyL2 (chartDomain (n := n) F (V := V) q)
        (tensorCoefficient F b (J j) q index out) := by
  intro j
  induction j using Fin.induction with
  | zero => exact hJ.1
  | succ j ih => exact (hJ.2.1 j).2.1

/-- All original weak derivative identities pass to the same finite limit
family. The local convergence hypotheses concern the literal coefficients;
the separate global membership here will be supplied by the original Lp
limit classes in the closed-graph theorem. -/
theorem nativeWeakJet_of_localL2_limits
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (sequence : ℕ → WeakJetFamily (n := n) (V := V) p k)
    (J : WeakJetFamily (n := n) (V := V) p k)
    (hsequence : ∀ N, IsWeakJet F g A b μ weight p k (sequence N))
    (hconv : ∀ (j : Fin (k + 1)) (q : M)
      (index : Fin (tensorRank p j.val) → Fin n) (out : Fin r)
      (C : Set (Model n)), IsCompact C → C ⊆ chartDomain (n := n) F (V := V) q →
        Tendsto (fun N => eLpNorm
          (tensorCoefficient F b (sequence N j) q index out -
            tensorCoefficient F b (J j) q index out) 2 (volume.restrict C)) atTop (𝓝 0))
    (hmem : ∀ j : Fin (k + 1), MemLp (weightedTensor F g b weight (J j)) 2 μ) :
    IsWeakJet F g A b μ weight p k J := by
  refine ⟨?_, ?_, hmem⟩
  · intro q index out
    exact nativeLocallyL2_of_eLpNorm_sub_tendsto
      (chartDomain (n := n) F (V := V) q)
      (fun N => tensorCoefficient F b (sequence N 0) q index out)
      (tensorCoefficient F b (J 0) q index out)
      (fun N => (hsequence N).1 q index out) (hconv 0 q index out)
  · intro j
    exact nativeWeakCovariantDerivative_of_localL2_limits F b g A hA
      (fun N => sequence N j.castSucc) (fun N => sequence N j.succ)
      (J j.castSucc) (J j.succ) (fun N => (hsequence N).2.1 j)
      (hconv j.castSucc) (hconv j.succ)

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
