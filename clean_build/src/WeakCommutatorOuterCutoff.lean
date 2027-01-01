import WeakFirstOrderCommutator

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped ContDiff Topology BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2
open P038.Cutoffs
namespace P038.WeakFirstOrderCommutator
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {i : A.Chart} {K : Set A.Model} {r t : ℕ}

/-- The produced E16 outer cutoff is exactly one on every nonzero first
cutoff derivative, including the full native singular chart. -/
theorem NestedCutoffs.outer_one_on_derivative (c : NestedCutoffs A i K) (x : A.Model)
    (v : A.Model) (h : fderiv ℝ c.inner.value x v ≠ 0) :
    c.outer.value x = 1 ∧ x ∈ A.domain i := by
  have hD : fderiv ℝ c.inner.value x ≠ 0 := by
    intro h0
    apply h
    rw [h0]
    rfl
  have hx : x ∈ c.inner.carrier := c.inner.support_subset
    (tsupport_fderiv_subset (𝕜:=ℝ) (f:=c.inner.value) (subset_tsupport _ hD))
  exact ⟨c.outer.one x (c.outer.contains (c.actual_nested_supports.2.2.1 hx)),
    c.inner.carrier_subset hx⟩

/-- E16 is consumed directly: localizing the actual native formal-adjoint
coefficients by η does not alter the weak commutator symbol of χ₀. -/
theorem commutatorTranspose_original_coefficients
    (c : NestedCutoffs A i K)
    (C : Fin A.dimension → A.Model → (NativeE t →L[ℝ] NativeE r))
    (hC : ∀ j, ContDiffOn ℝ ∞ (C j) (A.domain i)) (x : A.Model) :
    (commutatorTranspose (fun j => nativeCoefficient c.outer (C j) (hC j)) c.inner).value x =
      -(∑ j : Fin A.dimension,
        (fderiv ℝ c.inner.value x (EuclideanSpace.basisFun (Fin A.dimension) ℝ j)) • C j x) := by
  change -(∑ j : Fin A.dimension,
    (fderiv ℝ c.inner.value x (EuclideanSpace.basisFun (Fin A.dimension) ℝ j)) •
      coefficientExtension (A.domain i) c.outer.value (C j) x) = _
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : fderiv ℝ c.inner.value x (EuclideanSpace.basisFun (Fin A.dimension) ℝ j) = 0
  · rw [h]
    exact (zero_smul ℝ (coefficientExtension (A.domain i) c.outer.value (C j) x)).trans
      (zero_smul ℝ (C j x)).symm
  · obtain ⟨h1,hx⟩ := NestedCutoffs.outer_one_on_derivative c x _ h
    rw [coefficientExtension_eq_original c.outer.value (C j) x hx h1]

/-- The bounded negative matrix in the E26 weak law has derivative-supported
carrier, so no outer-boundary term is introduced by extending coefficients. -/
theorem commutator_support_inside_outer (c : NestedCutoffs A i K)
    (C : Fin A.dimension → CompactMatrix A.dimension t r) :
    tsupport (commutatorTranspose C c.inner).value ⊆ c.outer.plateau :=
  (commutatorTranspose C c.inner).support.trans
    (c.actual_nested_supports.2.2.1.trans c.outer.contains)

end P038.WeakFirstOrderCommutator
