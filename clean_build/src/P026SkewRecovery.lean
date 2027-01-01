import P026RecoveryBasis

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
open NativeAdjointCurvatureRecovery NativeAdjointModelIdentification
open NativeWeakCurvatureConstruction NativeSharpCommutatorBound
open KnotHolonomy.Dots.Development.SingularAnalysis

theorem nativeHilbert_generator (i : Fin 3) :
    nativeHilbertEquiv (nativeGenerator i) = hilbertGenerator i :=
  nativeHilbertEquiv.apply_symm_apply _

/-- Explicit rank-three skew-matrix inverse, in the original real-plus-complex
coordinates with the original commutator factor. -/
theorem hilbert_skew_recovery (q : Fin 3 → SU2HilbertTrace.HilbertSU2)
    (hs : ∀ i j : Fin 3, inner ℝ (q i) (hilbertGenerator j) +
      inner ℝ (hilbertGenerator i) (q j) = 0) (i : Fin 3) :
    SU2HilbertTrace.bracketCoordinates
      ((1 / 8 : ℝ) • ∑ j : Fin 3,
        SU2HilbertTrace.bracketCoordinates (hilbertGenerator j) (q j))
      (hilbertGenerator i) = q i := by
  have h00 := hs 0 0
  have h01 := hs 0 1
  have h02 := hs 0 2
  have h11 := hs 1 1
  have h12 := hs 1 2
  have h22 := hs 2 2
  simp [hilbertGenerator, SU2HilbertTrace.diagonal, SU2HilbertTrace.root,
    WithLp.prod_inner_apply, real_inner_eq_re_inner] at h00 h01 h02 h11 h12 h22
  fin_cases i <;>
    apply WithLp.ofLp_injective 2 <;>
    apply Prod.ext
  all_goals first
    | apply Complex.ext
    | skip
  all_goals simp [hilbertGenerator, SU2HilbertTrace.bracketCoordinates,
    SU2HilbertTrace.diagonal, SU2HilbertTrace.root, Fin.sum_univ_succ,
    Complex.mul_re, Complex.mul_im]
  all_goals linarith

/-- The fixed Casimir map is also a right inverse on all original metric-skew
endomorphisms. Therefore the recovered Cartan curvature is the actual adjoint
curvature, without a later solution or independent curvature witness. -/
theorem adjoint_curvatureRecovery_of_skew (R : AdjointModel →L[ℝ] AdjointModel)
    (hR : ∀ a b, inner ℝ (R a) b + inner ℝ a (R b) = 0) :
    commutatorContinuous SU2Model (curvatureRecovery R) = R := by
  have hi (i : Fin 3) :
      commutatorContinuous SU2Model (curvatureRecovery R) (nativeGenerator i) =
        R (nativeGenerator i) := by
    apply nativeHilbertEquiv.injective
    change nativeHilbertEquiv (actualCommutator SU2Model (curvatureRecovery R) (nativeGenerator i)) = _
    rw [nativeHilbert_commutator, SU2HilbertTrace.adjoint_eq_bracketCoordinates,
      nativeHilbert_generator, curvatureRecovery_apply, map_smul, map_sum]
    simp only [nativeHilbert_commutator, SU2HilbertTrace.adjoint_eq_bracketCoordinates,
      nativeHilbert_generator]
    apply hilbert_skew_recovery
    intro j k
    have h := hR (nativeGenerator j) (nativeGenerator k)
    rw [← nativeHilbertEquiv_inner, ← nativeHilbertEquiv_inner] at h
    simpa only [nativeHilbert_generator] using h
  apply ContinuousLinearMap.ext
  intro A
  rw [← nativeGenerator_expand A]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [hi]

#print axioms adjoint_curvatureRecovery_of_skew
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG32Recovery
