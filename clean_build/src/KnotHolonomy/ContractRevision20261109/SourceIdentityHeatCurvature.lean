import KnotHolonomy.ContractRevision20261109.SourceNativeAdjointTrace
import KnotHolonomy.ContractRevision20261029.NativeCurvatureTraceFourForm
import KnotHolonomy.ContractRevision20261109.SourceActualASDCore

/-!
The literal tensor-product curvature-square matrix, its graded trace, and the
original physical Chern--Weil density. The ordered six pairs retain all signs.
This finite pointwise calculation does not assert that the matrix is already
the heat u2 coefficient, nor construct a heat kernel or an analytic index.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261109.SourceIdentityHeatCurvature

open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020
open NativeAdjointModelIdentification NativeSharpCommutatorBound NativeCurvatureTraceBounds
open NativeAdjointChartIsometry NativeCovariantCalculus NativeMetricCoordinates
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ContractRevision20261029.NativeCurvatureTraceFourForm
open KnotHolonomy.ContractRevision20261029.NativeRelativeTransgressionPullback
open KnotHolonomy.ContractRevision20261029.NativeRelativeTransgressionContinuity
open KnotHolonomy.ContractRevision20261029.TraceOneTwoExteriorAlgebra
open SourceCliffordTrace SourceAdjointTrace SourceNativeAdjointTrace

section Tensor
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Literal matrix on the product of the two finite coordinate spaces. -/
def matrixTensor (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    Matrix (m × n) (m × n) ℂ := fun i j => A i.1 j.1 * B i.2 j.2

theorem matrixTensor_mul (A C : Matrix m m ℂ) (B D : Matrix n n ℂ) :
    matrixTensor A B * matrixTensor C D = matrixTensor (A*C) (B*D) := by
  ext i j
  simp only [Matrix.mul_apply, matrixTensor, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

theorem trace_matrixTensor (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    Matrix.trace (matrixTensor A B) = Matrix.trace A * Matrix.trace B := by
  simp only [Matrix.trace, Matrix.diag_apply, matrixTensor,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm
end Tensor

/-- Complexification of the already identified actual native commutator. -/
def adjointComplex (A : AdjointModel) : Matrix (Fin 3) (Fin 3) ℂ :=
  (adjointMatrix (nativeHilbertEquiv A)).map Complex.ofReal

theorem trace_adjointComplex_product (A B : AdjointModel) :
    Matrix.trace (adjointComplex A * adjointComplex B) =
      4 * (realTraceProduct SU2Model A B : ℂ) := by
  let p := nativeHilbertEquiv A
  let q := nativeHilbertEquiv B
  have hmap : Matrix.trace (adjointComplex A * adjointComplex B) =
      ((Matrix.trace (adjointMatrix p * adjointMatrix q) : ℝ) : ℂ) := by
    simp only [adjointComplex, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.map_apply, p, q]
    push_cast
    rfl
  rw [hmap, trace_adjoint_matrix_product]
  have h := actual_trace_adjoint_product (toActual p) (toActual q)
  rw [intrinsic_trace_actual_adjoint_product] at h
  have hn := native_trace_commutator_product_complex A B
  rw [native_trace_commutator_product] at hn
  have hm : Matrix.trace ((toActual p : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) *
      (toActual q : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) =
        Matrix.trace (modelMatrix A * modelMatrix B) := by
    simp only [toActual_coe, p, q, toMatrix_nativeHilbertEquiv]
  rw [hm] at h
  calc
    _ = 4 * Matrix.trace (modelMatrix A * modelMatrix B) := h
    _ = (4 * realTraceProduct SU2Model A B : ℝ) := hn.symm
    _ = _ := by push_cast; rfl

abbrev FullMatrix := Matrix (Fin 4 × (Fin 2 × Fin 3)) (Fin 4 × (Fin 2 × Fin 3)) ℂ

def fullGamma : FullMatrix := matrixTensor gamma (matrixTensor (1 : PlusMatrix) (1 : RootMatrix))

/-- Actual finite matrix multiplication, not a definition of its desired trace. -/
def curvatureSquareMatrix (c : Fin 6 → AdjointModel) : FullMatrix :=
  ∑ p, matrixTensor (bivector p) (matrixTensor (1 : PlusMatrix) (adjointComplex (c p)))

theorem trace_curvatureSquare_expand (c : Fin 6 → AdjointModel) :
    Matrix.trace (fullGamma * curvatureSquareMatrix c * curvatureSquareMatrix c) =
      ∑ p, ∑ q, (Matrix.trace (gamma*bivector p*bivector q) *
        Matrix.trace (1 : PlusMatrix)) * Matrix.trace (adjointComplex (c p)*adjointComplex (c q)) := by
  simp only [fullGamma, curvatureSquareMatrix, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.trace_sum, matrixTensor_mul, one_mul, trace_matrixTensor]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  ring

theorem trace_curvatureSquare_eq_wedge (c : Fin 6 → AdjointModel) :
    Matrix.trace (fullGamma * curvatureSquareMatrix c * curvatureSquareMatrix c) =
      32 * ∑ p, ∑ q, wedgePair p q * (realTraceProduct SU2Model (c p) (c q) : ℂ) := by
  rw [trace_curvatureSquare_expand]
  simp only [trace_gamma_bivector_with_plus_rank, trace_adjointComplex_product,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  ring

/-- Lexicographic pairs 01,02,03,12,13,23, the order of the Clifford basis. -/
def lexPairs {W : Type*} (F : Fin 4 → Fin 4 → W) : Fin 6 → W :=
  ![F 0 1, F 0 2, F 0 3, F 1 2, F 1 3, F 2 3]

theorem wedgePair_lex_eq_original (F : Fin 4 → Fin 4 → AdjointModel) :
    (∑ p, ∑ q, wedgePair p q *
      (realTraceProduct SU2Model (lexPairs F p) (lexPairs F q) : ℂ)) =
      (twoTwoCoefficient (actualTracePairing SU2Model) F F : ℂ) := by
  simp [wedgePair, lexPairs, Fin.sum_univ_succ, twoTwoCoefficient,
    actualTracePairing_apply]
  ring

theorem trace_curvatureSquare_eq_original (F : Fin 4 → Fin 4 → AdjointModel) :
    Matrix.trace (fullGamma * curvatureSquareMatrix (lexPairs F) *
      curvatureSquareMatrix (lexPairs F)) =
      32 * (twoTwoCoefficient (actualTracePairing SU2Model) F F : ℂ) := by
  rw [trace_curvatureSquare_eq_wedge, wedgePair_lex_eq_original]

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

/-- The original bundle itself supplies the fiber isometry at the same point. -/
def actualFiberChart (q : ASDGeometry.Complement S.completion) :
    Fiber S.bundle q ≃ₗᵢ[ℝ] AdjointModel :=
  chartIsometry S.bundle S.adjoint q q (mem_baseSet_trivializationAt AdjointModel (Fiber S.bundle) q)

def actualCurvaturePairs (F : ASDClosedGraph.TwoForm S.bundle)
    (q : ASDGeometry.Complement S.completion)
    (e : Fin 4 → TangentSpace (𝓡 4) q) : Fin 6 → AdjointModel :=
  lexPairs (fun i j => actualFiberChart S q (F q ![e i,e j]))

theorem trace_actualCurvatureSquare_eq_physicalFourForm (F : ASDClosedGraph.TwoForm S.bundle)
    (q : ASDGeometry.Complement S.completion) (e : Fin 4 → TangentSpace (𝓡 4) q) :
    Matrix.trace (fullGamma * curvatureSquareMatrix (actualCurvaturePairs S F q e) *
      curvatureSquareMatrix (actualCurvaturePairs S F q e)) =
      32 * (physicalCurvatureTraceFourForm S.bundle F q e : ℂ) := by
  rw [actualCurvaturePairs, trace_curvatureSquare_eq_original]
  unfold physicalCurvatureTraceFourForm
  rw [traceTwoTwoFourForm_apply]
  simp only [twoTwoCoefficient, actualTracePairing_apply, realTraceProduct_isometry]

theorem identity_curvature_density_same_physical (F : ASDClosedGraph.TwoForm S.bundle)
    (q : ASDGeometry.Complement S.completion)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q))
    (he : ∀ i j, S.metricData.metric.tensor q (e i) (e j) = if i = j then 1 else 0)
    (hpos : 0 < ASDGeometry.orientationForm S.completion q e) :
    Matrix.trace (fullGamma * curvatureSquareMatrix (actualCurvaturePairs S F q e) *
        curvatureSquareMatrix (actualCurvaturePairs S F q e)) /
        (32 * (Real.pi : ℂ)^2) =
      8 * (ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F q : ℂ) := by
  have hg : (actualMetricBilinear S.metricData.metric q).toMatrix e =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.one_apply]
    exact he i j
  have hk := curvatureKappaDensity_any_basis S.bundle S.metricData.metric F q e
  rw [hg, Matrix.det_one, Real.sqrt_one] at hk
  simp only [nativeScalarOrientationSign, ite_eq_left hpos, one_mul, div_one,
    physicalCurvatureC2FourForm, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hk
  rw [trace_actualCurvatureSquare_eq_physicalFourForm, hk]
  push_cast
  field_simp [Real.pi_ne_zero]

/-- The positive orthonormal frame is constructed from the original metric. -/
theorem exists_identity_curvature_density_same_physical (F : ASDClosedGraph.TwoForm S.bundle)
    (q : ASDGeometry.Complement S.completion) :
    ∃ e : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q),
      (∀ i j, S.metricData.metric.tensor q (e i) (e j) = if i = j then 1 else 0) ∧
      0 < ASDGeometry.orientationForm S.completion q e ∧
      Matrix.trace (fullGamma * curvatureSquareMatrix (actualCurvaturePairs S F q e) *
        curvatureSquareMatrix (actualCurvaturePairs S F q e)) /
          (32 * (Real.pi : ℂ)^2) =
        8 * (ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F q : ℂ) := by
  obtain ⟨e,he,hpos⟩ := SourceActualASDCore.exists_positive_orthonormal_basis S q
  exact ⟨e,he,hpos,identity_curvature_density_same_physical S F q e he hpos⟩

#print axioms trace_adjointComplex_product
#print axioms trace_curvatureSquare_expand
#print axioms trace_curvatureSquare_eq_original
#print axioms trace_actualCurvatureSquare_eq_physicalFourForm
#print axioms identity_curvature_density_same_physical
#print axioms exists_identity_curvature_density_same_physical

end KnotHolonomy.ContractRevision20261109.SourceIdentityHeatCurvature
end
