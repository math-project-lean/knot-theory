import KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev

/-! The E21 smooth finite-norm core maps into the E21 maximal weak jet graph.
The very same recursively constructed physical tensor family supplies every
original local weak derivative. Its NEW coefficient weakJetLpMap is exactly
the NEW jetLpMap. No old/new Lp equivalence, derivative witness, or density
conclusion is assumed. This proves the core range inclusion only; the converse
and closure-to-maximal identification remain separate analytic obligations. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)

theorem nativeSmoothTensorJet_weighted_eq {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (weight : M → ℝ) (j : ℕ) :
    weightedTensor F g b weight (nativeSmoothTensorJet F b g A hA a ha j).val =
      weightedJet F g A b weight a j :=
  (weightedJet_eq_nativeSmoothTensorJet F g A b hA weight a ha j).symm

variable [MeasurableSpace M] (μ : Measure M) (weight : M → ℝ) (p k : ℕ)

/-- The SAME actual native tensor at each derivative order, restricted to
the required finite range of orders. -/
def nativeSmoothCoreWeakFamily (a : SmoothFiniteNormCore F g A b μ weight p k) :
    WeakJetFamily (n := n) (V := V) p k :=
  fun j => (nativeSmoothTensorJet F b g A hA a.val a.property.1 j.val).val

theorem nativeSmoothCoreWeakFamily_zero
    (a : SmoothFiniteNormCore F g A b μ weight p k) :
    nativeSmoothCoreWeakFamily F b g A hA μ weight p k a 0 = a.val := rfl

theorem nativeSmoothCoreWeakFamily_isWeakJet
    (a : SmoothFiniteNormCore F g A b μ weight p k) :
    IsWeakJet F g A b μ weight p k (nativeSmoothCoreWeakFamily F b g A hA μ weight p k a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q index out
    exact nativeSmoothTensorCoefficient_locallyL2 F b a.val a.property.1 q index out
  · intro j
    exact nativeSmoothTensorJet_weakDerivative F b g A hA a.val a.property.1 j.val
  · intro j
    change MemLp
      (weightedTensor F g b weight (nativeSmoothTensorJet F b g A hA a.val a.property.1 j.val).val)
      2 μ
    rw [nativeSmoothTensorJet_weighted_eq]
    exact a.property.2 j

/-- A genuine E21 weak witness, constructed from the smooth core's
native formula and its actual finite-norm proof. -/
def nativeSmoothCoreWeakWitness (a : SmoothFiniteNormCore F g A b μ weight p k) :
    WeakJetWitness F g A b μ weight p k :=
  ⟨nativeSmoothCoreWeakFamily F b g A hA μ weight p k a,
    nativeSmoothCoreWeakFamily_isWeakJet F b g A hA μ weight p k a⟩

/-- Equality in the literal same finite L² jet product, component by
component, with the actual E21 native jetLpMap. -/
theorem nativeSmoothCoreWeakWitness_map
    (a : SmoothFiniteNormCore F g A b μ weight p k) :
    weakJetLpMap F g A b μ weight p k (nativeSmoothCoreWeakWitness F b g A hA μ weight p k a) =
      jetLpMap F g A b μ weight p k a := by
  apply PiLp.ext
  intro j
  change ((nativeSmoothCoreWeakWitness F b g A hA μ weight p k a).property.2.2 j).toLp
      (weightedTensor F g b weight (nativeSmoothCoreWeakFamily F b g A hA μ weight p k a j)) =
    (a.property.2 j).toLp (weightedJet F g A b weight a.val j.val)
  apply MemLp.toLp_congr
  exact Eventually.of_forall (congrFun
    (nativeSmoothTensorJet_weighted_eq F b g A hA a.val a.property.1 weight j.val))

include hA in
theorem nativeSmoothCore_jetLpMap_mem_maximalWeak
    (a : SmoothFiniteNormCore F g A b μ weight p k) :
    jetLpMap F g A b μ weight p k a ∈ MaximalWeakJetSet F g A b μ weight p k :=
  ⟨nativeSmoothCoreWeakWitness F b g A hA μ weight p k a,
    nativeSmoothCoreWeakWitness_map F b g A hA μ weight p k a⟩

include hA in
theorem nativeSmoothCore_range_subset_maximalWeak :
    Set.range (jetLpMap F g A b μ weight p k) ⊆ MaximalWeakJetSet F g A b μ weight p k := by
  rintro _ ⟨a, rfl⟩
  exact nativeSmoothCore_jetLpMap_mem_maximalWeak F b g A hA μ weight p k a

#print axioms nativeSmoothTensorJet_weighted_eq
#print axioms nativeSmoothCoreWeakFamily_zero
#print axioms nativeSmoothCoreWeakFamily_isWeakJet
#print axioms nativeSmoothCoreWeakWitness_map
#print axioms nativeSmoothCore_jetLpMap_mem_maximalWeak
#print axioms nativeSmoothCore_range_subset_maximalWeak

end KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission
