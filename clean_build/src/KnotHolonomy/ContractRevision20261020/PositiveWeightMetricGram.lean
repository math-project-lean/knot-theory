import KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
The matrices below are the actual Gram matrices used by the original native
Sobolev coefficient maps. Positive definiteness and invertibility follow from
the given metric and bundle inner products; they are not added hypotheses.
-/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

def actualTangentBasis (q : M) : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) q) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map (tangentCoordinates q).symm.toLinearEquiv

theorem actualTangentBasis_apply (q : M) (i : Fin n) :
    actualTangentBasis q i = tangentFrame q i := rfl

def actualMetricBilinear (g : SmoothMetric (n := n) M) (q : M) :
    LinearMap.BilinForm ℝ (TangentSpace (𝓡 n) q) :=
  LinearMap.mk₂ ℝ (fun v w => g.tensor q v w)
    (by intro x y z; simp only [map_add, ContinuousLinearMap.add_apply])
    (by intro c x y; simp only [map_smul, ContinuousLinearMap.smul_apply])
    (by intro x y z; exact map_add _ _ _)
    (by intro c x y; exact map_smul _ _ _)

theorem actualMetricBilinear_symmetric (g : SmoothMetric (n := n) M) (q : M) :
    (actualMetricBilinear g q).IsSymm := by
  apply LinearMap.BilinForm.isSymm_def.mpr
  intro v w
  exact g.symmetric q v w

theorem actualMetricGram_posDef (g : SmoothMetric (n := n) M) (q : M) :
    (metricGram g q).PosDef := by
  have h : (actualMetricBilinear g q).toQuadraticMap.PosDef := by
    intro v hv
    exact g.positive q v hv
  have h' := ((actualMetricBilinear g q).posDef_toQuadraticMap_iff_matrix
    (actualTangentBasis q) (actualMetricBilinear_symmetric g q)).mp h
  have hm : (actualMetricBilinear g q).toMatrix (actualTangentBasis q) = metricGram g q := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, actualTangentBasis_apply]
    rfl
  rw [hm] at h'
  exact h'

theorem actualMetricGram_sqrt_isUnit (g : SmoothMetric (n := n) M) (q : M) :
    IsUnit (CFC.sqrt (metricGram g q)) :=
  (CFC.isUnit_sqrt_iff _ (actualMetricGram_posDef g q).posSemidef.nonneg).mpr
    (actualMetricGram_posDef g q).isUnit

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

def actualFiberBasis (q : M) : Module.Basis (Fin r) ℝ (V q) :=
  b.map (fiberCoordinates F (V := V) q).symm.toLinearEquiv

theorem actualFiberBasis_apply (q : M) (i : Fin r) :
    actualFiberBasis F (V := V) b q i = (fiberCoordinates F (V := V) q).symm (b i) := rfl

def actualFiberBilinear (q : M) : LinearMap.BilinForm ℝ (V q) :=
  LinearMap.mk₂ ℝ (fun v w : V q => inner ℝ v w)
    (by intro x y z; exact inner_add_left _ _ _)
    (by intro c x y; exact real_inner_smul_left _ _ _)
    (by intro x y z; exact inner_add_right _ _ _)
    (by intro c x y; exact inner_smul_right _ _ _)

theorem actualFiberGram_posDef (q : M) :
    (fiberGram F (V := V) b q).PosDef := by
  have hs : (actualFiberBilinear (V := V) q).IsSymm := by
    apply LinearMap.BilinForm.isSymm_def.mpr
    intro v w
    exact (real_inner_comm v w).symm
  have hp : (actualFiberBilinear (V := V) q).toQuadraticMap.PosDef := by
    intro v hv
    exact real_inner_self_pos.mpr hv
  have h := ((actualFiberBilinear (V := V) q).posDef_toQuadraticMap_iff_matrix
    (actualFiberBasis F (V := V) b q) hs).mp hp
  have hm : (actualFiberBilinear (V := V) q).toMatrix (actualFiberBasis F (V := V) b q) =
      fiberGram F (V := V) b q := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, actualFiberBasis_apply]
    rfl
  rw [hm] at h
  exact h

theorem actualFiberGram_sqrt_isUnit (q : M) :
    IsUnit (CFC.sqrt (fiberGram F (V := V) b q)) :=
  (CFC.isUnit_sqrt_iff _ (actualFiberGram_posDef F (V := V) b q).posSemidef.nonneg).mpr
    (actualFiberGram_posDef F (V := V) b q).isUnit

theorem actualMetricFiberCoefficient_injective (q : M) :
    Function.Injective (fun v : V q => metricFiberCoefficient F b q v) := by
  intro v w h
  apply (fiberCoordinates F (V := V) q).injective
  apply b.repr.injective
  have hc : (fun j => b.repr (fiberCoordinates F (V := V) q v) j) =
      (fun j => b.repr (fiberCoordinates F (V := V) q w) j) := by
    apply Matrix.mulVec_injective_of_isUnit (actualFiberGram_sqrt_isUnit F (V := V) b q)
    exact h
  ext j
  exact congrFun hc j

end KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
