import KnotHolonomy.ContractRevision20261020.PositiveWeightMetricBases

/-! Exact metric identities for the original inverse-square-root tangent
frame and original square-root fiber coefficients. All Gram matrices and
pointwise tensors are the existing definitions; no metric identity is assumed. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev

theorem actualSqrtGram_dotProduct {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (hA : A.PosSemidef) (x y : Fin r → ℝ) :
    (CFC.sqrt A *ᵥ x) ⬝ᵥ (CFC.sqrt A *ᵥ y) = x ⬝ᵥ (A *ᵥ y) := by
  have hs : (CFC.sqrt A)ᵀ = CFC.sqrt A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.isSymm
  have hr : x ᵥ* CFC.sqrt A = CFC.sqrt A *ᵥ x := by
    simpa only [hs] using Matrix.vecMul_transpose (CFC.sqrt A) x
  rw [← hr, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    CFC.sqrt_mul_sqrt_self A hA.nonneg]

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

theorem actualMetricGram_inverseSqrt_congruence
    (g : SmoothMetric (n := n) M) (q : M) :
    ((CFC.sqrt (metricGram g q))⁻¹)ᵀ * metricGram g q *
      (CFC.sqrt (metricGram g q))⁻¹ = 1 := by
  let S := CFC.sqrt (metricGram g q)
  have hs : Sᵀ = S :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (metricGram g q))).isHermitian.isSymm
  have hu : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det S).mp (actualMetricGram_sqrt_isUnit g q)
  have hsq : S * S = metricGram g q :=
    CFC.sqrt_mul_sqrt_self _ (actualMetricGram_posDef g q).posSemidef.nonneg
  change (S⁻¹)ᵀ * metricGram g q * S⁻¹ = 1
  calc
    _ = S⁻¹ * (S * S) * S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hs, hsq]
    _ = (S⁻¹ * S) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul S hu, Matrix.mul_nonsing_inv S hu, Matrix.one_mul]

theorem actualMetricBasis_changeMatrix (g : SmoothMetric (n := n) M) (q : M) :
    (actualTangentBasis q).toMatrix (actualMetricBasis g q) =
      (CFC.sqrt (metricGram g q))⁻¹ := by
  ext i j
  change (actualTangentBasis q).repr (actualMetricBasis g q j) i = _
  rw [actualMetricBasis_apply]
  simp only [metricFrame, ← actualTangentBasis_apply, map_sum, map_smul,
    Module.Basis.repr_self]
  simp [Finsupp.single_apply]

/-- The exact public original frame identity, for every original smooth metric. -/
theorem actualMetricFrameIdentityGoal (g : SmoothMetric (n := n) M) :
    CovariantWeakSobolev.MetricFrameIdentityGoal g := by
  intro q i j
  have hm : (actualMetricBilinear g q).toMatrix (actualTangentBasis q) =
      metricGram g q := by
    ext a b
    simp only [LinearMap.BilinForm.toMatrix_apply, actualTangentBasis_apply]
    rfl
  have h := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix
    (actualTangentBasis q) (actualMetricBasis g q) (actualMetricBilinear g q)
  rw [actualMetricBasis_changeMatrix, hm, actualMetricGram_inverseSqrt_congruence] at h
  have hij := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) h.symm
  rw [LinearMap.BilinForm.toMatrix_apply] at hij
  change g.tensor q (actualMetricBasis g q i) (actualMetricBasis g q j) = _ at hij
  simpa only [actualMetricBasis_apply, Matrix.one_apply] using hij

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

theorem actualFiberBasis_repr (q : M) (v : V q) :
    (actualFiberBasis F b q).repr v = b.repr (fiberCoordinates F (V := V) q v) := rfl

theorem actualFiberGram_dotProduct (q : M) (v w : V q) :
    (fun i => b.repr (fiberCoordinates F (V := V) q v) i) ⬝ᵥ
      (fiberGram F (V := V) b q *ᵥ fun i => b.repr (fiberCoordinates F (V := V) q w) i) =
        inner ℝ v w := by
  have hm : (actualFiberBilinear (V := V) q).toMatrix (actualFiberBasis F b q) =
      fiberGram F (V := V) b q := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, actualFiberBasis_apply]
    rfl
  have h := (actualFiberBilinear (V := V) q).apply_eq_dotProduct_toMatrix_mulVec
    (actualFiberBasis F b q) v w
  rw [hm, actualFiberBasis_repr, actualFiberBasis_repr] at h
  exact h.symm

theorem actualMetricFiberCoefficient_inner (q : M) (v w : V q) :
    (∑ i : Fin r, metricFiberCoefficient F b q v i * metricFiberCoefficient F b q w i) =
      inner ℝ v w := by
  change (CFC.sqrt (fiberGram F (V := V) b q) *ᵥ
      (fun i => b.repr (fiberCoordinates F (V := V) q v) i)) ⬝ᵥ
    (CFC.sqrt (fiberGram F (V := V) b q) *ᵥ
      (fun i => b.repr (fiberCoordinates F (V := V) q w) i)) = _
  rw [actualSqrtGram_dotProduct _ (actualFiberGram_posDef F (V := V) b q).posSemidef,
    actualFiberGram_dotProduct]

/-- The exact public original fiber norm identity, without an added hypothesis. -/
theorem actualFiberMetricIdentityGoal :
    CovariantWeakSobolev.FiberMetricIdentityGoal F (V := V) b := by
  intro q v
  simpa only [pow_two] using actualMetricFiberCoefficient_inner F b q v v

theorem actualMetricFiberCoefficient_norm_sq (q : M) (v : V q) :
    (∑ i : Fin r, (metricFiberCoefficient F b q v i)^2) = ‖v‖^2 := by
  rw [actualFiberMetricIdentityGoal F b q v, real_inner_self_eq_norm_sq]

end KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
