import KnotHolonomy.ContractRevision20261020.NativeSharpCommutatorBound

/-! Exact recovery of a native su(2) curvature value from its native adjoint
action. This is the constant algebraic inverse used to recover the SAME
reference curvature from actual smooth adjoint cover-connection coefficients.
No independent curvature witness or faithfulness assumption is supplied. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeAdjointCurvatureRecovery
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeWeakCurvatureConstruction NativeAdjointModelIdentification NativeSharpCommutatorBound
open KnotHolonomy.Dots.Development.SingularAnalysis

def hilbertGenerator : Fin 3 → SU2HilbertTrace.HilbertSU2 :=
  ![SU2HilbertTrace.diagonal 1, SU2HilbertTrace.root 1, SU2HilbertTrace.root Complex.I]

theorem hilbertGenerator_norm (i : Fin 3) : ‖hilbertGenerator i‖ = 1 := by
  fin_cases i <;> simp [hilbertGenerator]

/-- The literal real-plus-complex bracket coordinates yield the exact
Casimir factor eight for the original matrix commutator normalization. -/
theorem hilbertCasimir (p : SU2HilbertTrace.HilbertSU2) :
    (∑ i : Fin 3, SU2HilbertTrace.bracketCoordinates (hilbertGenerator i)
      (SU2HilbertTrace.bracketCoordinates p (hilbertGenerator i))) = (8 : ℝ) • p := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · simp [hilbertGenerator, SU2HilbertTrace.bracketCoordinates,
      SU2HilbertTrace.diagonal, SU2HilbertTrace.root, Fin.sum_univ_succ,
      Complex.mul_re, Complex.mul_im] <;> ring
  · apply Complex.ext <;>
      simp [hilbertGenerator, SU2HilbertTrace.bracketCoordinates,
        SU2HilbertTrace.diagonal, SU2HilbertTrace.root, Fin.sum_univ_succ,
        Complex.mul_re, Complex.mul_im] <;> ring

/-- The three literal endomorphism generators in the ORIGINAL adjoint model. -/
def nativeGenerator (i : Fin 3) : AdjointModel := nativeHilbertEquiv.symm (hilbertGenerator i)

theorem nativeGenerator_norm (i : Fin 3) : ‖nativeGenerator i‖ = 1 := by
  rw [← nativeHilbertEquiv_norm, nativeGenerator, LinearEquiv.apply_symm_apply]
  exact hilbertGenerator_norm i

theorem nativeCasimir (A : AdjointModel) :
    (∑ i : Fin 3, actualCommutator SU2Model (nativeGenerator i)
      (actualCommutator SU2Model A (nativeGenerator i))) = (8 : ℝ) • A := by
  apply nativeHilbertEquiv.injective
  rw [map_sum, map_smul]
  simp only [nativeHilbert_commutator, SU2HilbertTrace.adjoint_eq_bracketCoordinates,
    nativeGenerator, LinearEquiv.apply_symm_apply]
  exact hilbertCasimir (nativeHilbertEquiv A)

local instance nativeEndNormedGroup : NormedAddCommGroup (AdjointModel →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance nativeEndNormedSpace : NormedSpace ℝ (AdjointModel →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedSpace

/-- A fixed continuous linear recovery map on actual model endomorphisms. -/
def curvatureRecovery : (AdjointModel →L[ℝ] AdjointModel) →L[ℝ] AdjointModel :=
  (1 / 8 : ℝ) • ∑ i : Fin 3,
    (commutatorContinuous SU2Model (nativeGenerator i)).comp
      (ContinuousLinearMap.apply ℝ AdjointModel (nativeGenerator i))

theorem curvatureRecovery_apply (R : AdjointModel →L[ℝ] AdjointModel) :
    curvatureRecovery R = (1 / 8 : ℝ) • ∑ i : Fin 3,
      actualCommutator SU2Model (nativeGenerator i) (R (nativeGenerator i)) := by
  simp only [curvatureRecovery, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  rfl

theorem curvatureRecovery_adjoint (A : AdjointModel) :
    curvatureRecovery (commutatorContinuous SU2Model A) = A := by
  rw [curvatureRecovery_apply]
  change (1 / 8 : ℝ) • (∑ i : Fin 3, actualCommutator SU2Model (nativeGenerator i)
    (actualCommutator SU2Model A (nativeGenerator i))) = A
  rw [nativeCasimir, smul_smul]
  norm_num

/-- The adjoint action of the original traceless skew endomorphism model
is faithful; no faithfulness axiom is added. -/
theorem nativeAdjointAction_injective : Function.Injective (commutatorContinuous SU2Model) := by
  intro A B h
  calc
    A = curvatureRecovery (commutatorContinuous SU2Model A) := (curvatureRecovery_adjoint A).symm
    _ = curvatureRecovery (commutatorContinuous SU2Model B) := congrArg curvatureRecovery h
    _ = B := curvatureRecovery_adjoint B

theorem curvatureRecovery_norm_bound (R : AdjointModel →L[ℝ] AdjointModel) :
    ‖curvatureRecovery R‖ ≤ (3 / 4 : ℝ) * ‖R‖ := by
  have hterm (i : Fin 3) :
      ‖actualCommutator SU2Model (nativeGenerator i) (R (nativeGenerator i))‖ ≤ 2 * ‖R‖ := by
    have h1 := norm_actualCommutator_model_le_two (nativeGenerator i) (R (nativeGenerator i))
    have h2 := R.le_opNorm (nativeGenerator i)
    rw [nativeGenerator_norm, mul_one] at h2
    rw [nativeGenerator_norm, mul_one] at h1
    linarith
  rw [curvatureRecovery_apply, norm_smul]
  norm_num only [Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (1 / 8 : ℝ))]
  calc
    (1 / 8 : ℝ) * ‖∑ i : Fin 3,
      actualCommutator SU2Model (nativeGenerator i) (R (nativeGenerator i))‖ ≤
      (1 / 8 : ℝ) * ∑ i : Fin 3,
        ‖actualCommutator SU2Model (nativeGenerator i) (R (nativeGenerator i))‖ := by
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
    _ ≤ (1 / 8 : ℝ) * ∑ _i : Fin 3, 2 * ‖R‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hterm i)) (by norm_num)
    _ = _ := by norm_num [Fin.sum_univ_succ] <;> ring

#print axioms nativeCasimir
#print axioms curvatureRecovery_adjoint
#print axioms nativeAdjointAction_injective

end KnotHolonomy.ContractRevision20261020.NativeAdjointCurvatureRecovery
