import KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
import KnotHolonomy.ContractRevision20261020.PositiveWeightTensorCoefficientAlgebra
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
Explicit inverse of the E21 metric tensor coefficient map in the SAME actual
fibers. A finite coefficient array is expanded in the genuine normalized
joint-chart tangent basis, and its fiber coordinates are inverted using the
actual positive definite fiber Gram matrix. No physical tensor is replaced by
an abstract surrogate, and no old/new Lp equivalence is used.

This reconstruction is algebraic for arbitrary arrays. Measurability of the
new coefficients of smooth physical tensors is a separate theorem. These
pointwise inverse statements do not assert a weak derivative or Fredholmness.
-/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261021.TensorReconstruction
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

/-- The actual normalized tangent basis used by the new coefficient map. -/
def metricBasis (q : M) : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) q) :=
  normalizedTangentBasis g q (tangentBasis F (V := V) q)

theorem metricBasis_apply (q : M) (i : Fin n) :
    metricBasis F g (V := V) q i = metricFrame F g (V := V) q i :=
  normalizedTangentBasis_apply g q (tangentBasis F (V := V) q) i

theorem tensor_eq_of_metricFrame_eq (q : M) {p : ℕ}
    (a c : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) (V q))
    (h : ∀ index : Fin p → Fin n,
      a (fun j => metricFrame F g (V := V) q (index j)) =
        c (fun j => metricFrame F g (V := V) q (index j))) : a = c := by
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin p => metricBasis F g (V := V) q)
  intro index
  simpa only [metricBasis_apply, ContinuousMultilinearMap.coe_coe] using h index

theorem fiberGram_sqrt_isUnit (q : M) :
    IsUnit (CFC.sqrt (basisFiberGram (fiberBasis (n := n) F (V := V) b q))) :=
  (CFC.isUnit_sqrt_iff _ (basisFiberGram_posDef
    (fiberBasis (n := n) F (V := V) b q)).posSemidef.nonneg).mpr
      (basisFiberGram_posDef (fiberBasis (n := n) F (V := V) b q)).isUnit

/-- The exact new metric-fiber coefficient map as an actual linear equivalence. -/
def metricFiberEquiv (q : M) : V q ≃ₗ[ℝ] (Fin r → ℝ) :=
  (fiberBasis (n := n) F (V := V) b q).equivFun.trans
    (Matrix.toLinearEquiv' (CFC.sqrt (basisFiberGram (fiberBasis (n := n) F (V := V) b q)))
      (fiberGram_sqrt_isUnit (n := n) F (V := V) b q).invertible)

theorem metricFiberEquiv_apply (q : M) (v : V q) (i : Fin r) :
    metricFiberEquiv (n := n) F b q v i =
      metricFiberCoefficient (n := n) F b q v i := by
  rfl

theorem metricFiberCoefficient_injective (q : M) :
    Function.Injective (fun v : V q => metricFiberCoefficient (n := n) F b q v) := by
  intro v w h
  apply (metricFiberEquiv (n := n) F b q).injective
  exact h

theorem metricFiberCoefficient_add (q : M) (v w : V q) (i : Fin r) :
    metricFiberCoefficient (n := n) F b q (v+w) i =
      metricFiberCoefficient (n := n) F b q v i + metricFiberCoefficient (n := n) F b q w i :=
  congrFun ((metricFiberEquiv (n := n) F b q).map_add v w) i

theorem metricFiberCoefficient_sub (q : M) (v w : V q) (i : Fin r) :
    metricFiberCoefficient (n := n) F b q (v-w) i =
      metricFiberCoefficient (n := n) F b q v i - metricFiberCoefficient (n := n) F b q w i :=
  congrFun ((metricFiberEquiv (n := n) F b q).map_sub v w) i

theorem metricFiberCoefficient_smul (q : M) (t : ℝ) (v : V q) (i : Fin r) :
    metricFiberCoefficient (n := n) F b q (t • v) i = t * metricFiberCoefficient (n := n) F b q v i := by
  exact congrFun ((metricFiberEquiv (n := n) F b q).map_smul t v) i

theorem metricFiberCoefficient_zero (q : M) (i : Fin r) :
    metricFiberCoefficient (n := n) F (V := V) b q 0 i = 0 :=
  congrFun (map_zero (metricFiberEquiv (n := n) F (V := V) b q)) i

variable (weight : M → ℝ)

theorem weightedTensor_add {p : ℕ} (a c : Tensor (n := n) (V := V) p) :
    weightedTensor F g b weight (a+c) =
      weightedTensor F g b weight a +
        weightedTensor F g b weight c := by
  funext q
  apply PiLp.ext
  intro index
  change weight q * metricFiberCoefficient (n := n) F b q
      (a q (fun j => metricFrame F g (V := V) q (index.1 j)) +
        c q (fun j => metricFrame F g (V := V) q (index.1 j))) index.2 = _
  rw [metricFiberCoefficient_add, mul_add]
  rfl

theorem weightedTensor_sub {p : ℕ} (a c : Tensor (n := n) (V := V) p) :
    weightedTensor F g b weight (a-c) =
      weightedTensor F g b weight a -
        weightedTensor F g b weight c := by
  funext q
  apply PiLp.ext
  intro index
  change weight q * metricFiberCoefficient (n := n) F b q
      (a q (fun j => metricFrame F g (V := V) q (index.1 j)) -
        c q (fun j => metricFrame F g (V := V) q (index.1 j))) index.2 = _
  rw [metricFiberCoefficient_sub, mul_sub]
  rfl

theorem weightedTensor_smul {p : ℕ} (t : ℝ) (a : Tensor (n := n) (V := V) p) :
    weightedTensor F g b weight (t • a) =
      t • weightedTensor F g b weight a := by
  funext q
  apply PiLp.ext
  intro index
  change weight q * metricFiberCoefficient (n := n) F b q
      (t • a q (fun j => metricFrame F g (V := V) q (index.1 j))) index.2 =
        t * (weight q * metricFiberCoefficient (n := n) F b q
          (a q (fun j => metricFrame F g (V := V) q (index.1 j))) index.2)
  rw [metricFiberCoefficient_smul]
  ring

theorem weightedTensor_zero (p : ℕ) :
    weightedTensor F g b weight
      (0 : Tensor (n := n) (V := V) p) = 0 := by
  funext q
  apply PiLp.ext
  intro index
  change weight q * metricFiberCoefficient (n := n) F b q 0 index.2 = 0
  rw [metricFiberCoefficient_zero, mul_zero]

/-- Exact scalar comparison of differences. This can transport convergence
at a fixed point. It does not transport old vector measurability, old MemLp,
or old eLpNorm: the pinned eLpNorm definition includes a measurability guard. -/
theorem weightedTensor_sub_norm_eq_original {p : ℕ}
    (a c : Tensor (n := n) (V := V) p) (q : M) :
    ‖weightedTensor F g b weight a q - weightedTensor F g b weight c q‖ =
      ‖KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.weightedTensor
        F g b weight a q -
        KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.weightedTensor
          F g b weight c q‖ := by
  have hn := weightedTensor_norm_eq_original F g b weight (a - c) q
  rw [weightedTensor_sub,
    KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates.actualWeightedTensor_sub] at hn
  exact hn

theorem metricBasis_coord_frame (q : M) (i j : Fin n) :
    (metricBasis F g (V := V) q).coord i (metricFrame F g (V := V) q j) =
      if i = j then 1 else 0 := by
  rw [← metricBasis_apply, Module.Basis.coord_apply, Module.Basis.repr_self]
  simp only [Finsupp.single_apply]
  split_ifs <;> simp_all

theorem metricBasis_coordCLM_frame (q : M) (i j : Fin n) :
    ((metricBasis F g (V := V) q).coord i).toContinuousLinearMap
      (metricFrame F g (V := V) q j) = if i = j then 1 else 0 := by
  change (metricBasis F g (V := V) q).coord i (metricFrame F g (V := V) q j) = _
  exact metricBasis_coord_frame F g (V := V) q i j

/-- Expansion of an arbitrary finite coefficient array in the original fibers. -/
def tensorFromMetricCoefficients (q : M) (p : ℕ)
    (c : ((Fin p → Fin n) × Fin r) → ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) (V q) :=
  ∑ index : Fin p → Fin n,
    (((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin p) ℝ).compContinuousLinearMap
      (fun j => ((metricBasis F g (V := V) q).coord (index j)).toContinuousLinearMap)).smulRight
        ((metricFiberEquiv (n := n) F (V := V) b q).symm (fun i => c (index,i))))

theorem tensorFromMetricCoefficients_frame (q : M) (p : ℕ)
    (c : ((Fin p → Fin n) × Fin r) → ℝ) (k : Fin p → Fin n) :
    tensorFromMetricCoefficients F (V := V) g b q p c
      (fun j => metricFrame F g (V := V) q (k j)) =
      (metricFiberEquiv (n := n) F (V := V) b q).symm (fun i => c (k,i)) := by
  classical
  simp only [tensorFromMetricCoefficients, ContinuousMultilinearMap.sum_apply,
    ContinuousMultilinearMap.smulRight_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply,
    metricBasis_coordCLM_frame]
  rw [Finset.sum_eq_single k]
  · simp
  · intro index _ hindex
    have hne : ∃ j, index j ≠ k j := by
      by_contra h
      apply hindex
      funext j
      exact not_not.mp (not_exists.mp h j)
    obtain ⟨j, hj⟩ := hne
    have hz : (∏ l, if index l = k l then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
    rw [hz, zero_smul]
  · simp

theorem tensorFromMetricCoefficients_coefficients (q : M) (p : ℕ)
    (c : ((Fin p → Fin n) × Fin r) → ℝ) (index : Fin p → Fin n) (i : Fin r) :
    metricFiberCoefficient (n := n) F b q
      (tensorFromMetricCoefficients F (V := V) g b q p c
        (fun j => metricFrame F g (V := V) q (index j))) i = c (index,i) := by
  rw [tensorFromMetricCoefficients_frame, ← metricFiberEquiv_apply]
  exact congrFun ((metricFiberEquiv (n := n) F (V := V) b q).apply_symm_apply
    (fun l => c (index,l))) i

theorem weightedTensor_pointwise_injective {p : ℕ}
    (weight : M → ℝ) (q : M) (hw : weight q ≠ 0)
    (a c : Tensor (n := n) (V := V) p)
    (h : weightedTensor F g b weight a q = weightedTensor F g b weight c q) : a q = c q := by
  apply tensor_eq_of_metricFrame_eq F g q
  intro index
  apply metricFiberCoefficient_injective (n := n) F b q
  funext i
  have hi := congrArg (fun t => t (index,i)) h
  change weight q * metricFiberCoefficient (n := n) F b q
      (a q (fun j => metricFrame F g (V := V) q (index j))) i =
    weight q * metricFiberCoefficient (n := n) F b q
      (c q (fun j => metricFrame F g (V := V) q (index j))) i at hi
  exact mul_left_cancel₀ hw hi

/-- Every new array is realized by an actual original tensor section.
This is not a statement about the old nonmeasurable coordinate carrier. -/
theorem weightedTensor_one_surjective (p : ℕ) :
    Function.Surjective (weightedTensor F g b (fun _ => 1) (p := p) (V := V)) := by
  intro c
  refine ⟨fun q => tensorFromMetricCoefficients F (V := V) g b q p (c q), ?_⟩
  funext q
  ext ⟨index,i⟩
  change 1 * metricFiberCoefficient (n := n) F b q
    (tensorFromMetricCoefficients F (V := V) g b q p (c q)
      (fun j => metricFrame F g (V := V) q (index j))) i = c q (index,i)
  rw [one_mul, tensorFromMetricCoefficients_coefficients]

#print axioms weightedTensor_add
#print axioms weightedTensor_sub
#print axioms weightedTensor_smul
#print axioms weightedTensor_zero
#print axioms weightedTensor_sub_norm_eq_original
#print axioms metricBasis_apply
#print axioms tensor_eq_of_metricFrame_eq
#print axioms fiberGram_sqrt_isUnit
#print axioms metricFiberEquiv_apply
#print axioms metricFiberCoefficient_injective
#print axioms metricFiberCoefficient_add
#print axioms metricFiberCoefficient_sub
#print axioms metricFiberCoefficient_smul
#print axioms metricFiberCoefficient_zero
#print axioms metricBasis_coord_frame
#print axioms metricBasis_coordCLM_frame
#print axioms tensorFromMetricCoefficients_frame
#print axioms tensorFromMetricCoefficients_coefficients
#print axioms weightedTensor_pointwise_injective
#print axioms weightedTensor_one_surjective

end KnotHolonomy.ContractRevision20261021.TensorReconstruction
