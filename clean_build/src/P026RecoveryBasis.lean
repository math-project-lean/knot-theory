import KnotHolonomy.ContractRevision20261020.NativeAdjointCurvatureRecovery
import Mathlib.Analysis.InnerProductSpace.CanonicalTensor

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG32Recovery
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020
open NativeAdjointCurvatureRecovery NativeAdjointModelIdentification NativeWeakCurvatureConstruction
open KnotHolonomy.Dots.Development.SingularAnalysis

/-- The actual three native generators are an orthonormal family for the
original minus-half-trace metric, not an auxiliary replacement metric. -/
theorem nativeGenerator_orthonormal : Orthonormal ℝ nativeGenerator := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [← nativeHilbertEquiv_inner]
  simp only [nativeGenerator, LinearEquiv.apply_symm_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [hilbertGenerator, SU2HilbertTrace.diagonal, SU2HilbertTrace.root,
      WithLp.prod_inner_apply, Complex.mul_re, Complex.mul_im]

theorem nativeGenerator_expand (A : AdjointModel) :
    ∑ i : Fin 3,
      (![ (nativeHilbertEquiv A).ofLp.1, (nativeHilbertEquiv A).ofLp.2.re,
          (nativeHilbertEquiv A).ofLp.2.im ] i) • nativeGenerator i = A := by
  apply nativeHilbertEquiv.injective
  simp only [map_sum, map_smul, nativeGenerator, LinearEquiv.apply_symm_apply]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · simp [hilbertGenerator, SU2HilbertTrace.diagonal, SU2HilbertTrace.root,
      Fin.sum_univ_succ]
  · apply Complex.ext <;>
      simp [hilbertGenerator, SU2HilbertTrace.diagonal, SU2HilbertTrace.root,
        Fin.sum_univ_succ]

def nativeOrthonormalBasis : OrthonormalBasis (Fin 3) ℝ AdjointModel :=
  OrthonormalBasis.mk nativeGenerator_orthonormal (by
    intro A _
    rw [← nativeGenerator_expand A]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))))

theorem nativeOrthonormalBasis_apply (i : Fin 3) : nativeOrthonormalBasis i = nativeGenerator i := by
  simp [nativeOrthonormalBasis]

/-- The contraction of a bilinear map against an orthonormal basis is basis
independent. This fixes the Casimir recovery map under actual isometries. -/
theorem orthonormal_contraction_invariant
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℝ V) (c : OrthonormalBasis κ ℝ V)
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    (∑ i, Q (b i) (b i)) = ∑ j, Q (c j) (c j) := by
  have h := (InnerProductSpace.canonicalCovariantTensor_eq_sum V b).symm.trans
    (InnerProductSpace.canonicalCovariantTensor_eq_sum V c)
  have he := congrArg (TensorProduct.lift Q) h
  simpa only [map_sum, TensorProduct.lift.tmul] using he

/-- Recovery is natural for any actual bracket-preserving isometry. -/
theorem curvatureRecovery_natural
    (rho : AdjointModel ≃ₗᵢ[ℝ] AdjointModel)
    (hbracket : ∀ a b, rho (actualCommutator SU2Model a b) =
      actualCommutator SU2Model (rho a) (rho b))
    (R R' : AdjointModel →L[ℝ] AdjointModel)
    (hR : ∀ a, R' (rho a) = rho (R a)) :
    curvatureRecovery R' = rho (curvatureRecovery R) := by
  let Q : AdjointModel →ₗ[ℝ] AdjointModel →ₗ[ℝ] AdjointModel :=
    { toFun := fun a => (commutatorContinuous SU2Model a).toLinearMap.comp R'.toLinearMap
      map_add' := by
        intro a b
        apply LinearMap.ext
        intro c
        exact congrArg (fun L : AdjointModel →L[ℝ] AdjointModel => L (R' c))
          ((commutatorContinuous SU2Model).map_add a b)
      map_smul' := by
        intro r a
        apply LinearMap.ext
        intro c
        exact congrArg (fun L : AdjointModel →L[ℝ] AdjointModel => L (R' c))
          ((commutatorContinuous SU2Model).map_smul r a) }
  have he := orthonormal_contraction_invariant nativeOrthonormalBasis
    (nativeOrthonormalBasis.map rho) Q
  simp only [OrthonormalBasis.map_apply, nativeOrthonormalBasis_apply] at he
  rw [curvatureRecovery_apply, curvatureRecovery_apply, map_smul, map_sum]
  congr 1
  calc
    (∑ i : Fin 3, actualCommutator SU2Model (nativeGenerator i) (R' (nativeGenerator i))) =
      ∑ i : Fin 3, actualCommutator SU2Model (rho (nativeGenerator i))
        (R' (rho (nativeGenerator i))) := he
    _ = ∑ i : Fin 3, rho (actualCommutator SU2Model (nativeGenerator i) (R (nativeGenerator i))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hR, ← hbracket]

#print axioms curvatureRecovery_natural
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG32Recovery
