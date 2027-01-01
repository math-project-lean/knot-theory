import KnotHolonomy.ContractRevision20261020.NativeWeakTensorFourierSobolev
import KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev

/-! All-order local Fourier admission for ONE actual E21 covariant
weak-jet family. Each induction step uses the adjacent tensors of that same
family and its original weak derivative proof. No old global IsWeakJet or old coefficient MemLp is supplied.
The accepted local gain theorem uses only unchanged local derivative tests.
No completed jet component
is replaced by an independently chosen scalar or tensor witness. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.WeakJetFourierSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
  [MeasurableSpace M] (μ : Measure M) (weight : M → ℝ) (p k : ℕ)

/-- Every tensor in the given original family has actual locally L²
scalar coefficients, including the terminal tensor. -/
theorem nativeWeakJet_coefficient_locallyL2
    (J : WeakJetFamily (n := n) (V := V) p k)
    (hJ : IsWeakJet F g A b μ weight p k J)
    (q : M) (j : Fin (k+1)) :
    ∀ (index : Fin (tensorRank p j.val) → Fin n) (out : Fin r),
      LocallyL2 (chartDomain (n := n) F (V := V) q)
        (tensorCoefficient F b (J j) q index out) := by
  exact Fin.cases (hJ.1 q) (fun i => (hJ.2.1 i).2.1 q) j

/-- Each coefficient at level j has the full remaining Fourier order.
The proof inducts on the requested order, using j and j+1 from ONE J. -/
theorem nativeWeakJet_coefficient_localFourierSobolev
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (J : WeakJetFamily (n := n) (V := V) p k)
    (hJ : IsWeakJet F g A b μ weight p k J)
    (q : M) (ell : ℕ) :
    ∀ (j : Fin (k+1)), j.val+ell ≤ k →
      ∀ (index : Fin (tensorRank p j.val) → Fin n) (out : Fin r),
        nativeLocalFourierSobolev (chartDomain (n := n) F (V := V) q)
          (tensorCoefficient F b (J j) q index out) (ell : ℝ) := by
  induction ell with
  | zero =>
      intro j hj index out
      simpa only [Nat.cast_zero] using nativeLocalFourierSobolev_order_zero _ _
        (nativeWeakJet_coefficient_locallyL2 F b g A μ weight p k J hJ q j index out)
  | succ ell ih =>
      intro j hj
      let i : Fin k := ⟨j.val,by omega⟩
      have ha := ih i.castSucc (by dsimp [i]; omega)
      have hda := ih i.succ (by dsimp [i]; omega)
      have hgain := nativeWeakTensor_localFourier_gain F b g A hA
        (J i.castSucc) (J i.succ) (hJ.2.1 i) q (ell : ℝ) ha hda
      have hell : ((ell+1 : ℕ) : ℝ) = (ell : ℝ)+1 := by simp
      rw [hell]
      convert hgain using 1 <;> rfl

/-- In particular, the SAME zeroth original tensor has all k orders. -/
theorem nativeWeakJet_zero_coefficient_localFourierSobolev
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (J : WeakJetFamily (n := n) (V := V) p k)
    (hJ : IsWeakJet F g A b μ weight p k J) (q : M) :
    ∀ (index : Fin p → Fin n) (out : Fin r),
      nativeLocalFourierSobolev (chartDomain (n := n) F (V := V) q)
        (tensorCoefficient F b (J 0) q index out) (k : ℝ) := by
  exact nativeWeakJet_coefficient_localFourierSobolev F b g A μ weight p k hA J hJ q k
    0 (by simp)

#print axioms nativeWeakJet_coefficient_locallyL2
#print axioms nativeWeakJet_coefficient_localFourierSobolev
#print axioms nativeWeakJet_zero_coefficient_localFourierSobolev

end KnotHolonomy.ContractRevision20261021.WeakJetFourierSobolev
