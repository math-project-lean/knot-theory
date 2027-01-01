import KnotHolonomy.ContractRevision20261021.TensorReconstruction

/-!
The actual E21 metric coefficients and their exact inverse at a fixed point.
Only fibrewise linear algebra is used. No continuity of the selected Borel
frame in the base point is assumed, and no other Sobolev carrier is substituted.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261109.SourcePointTensorCoefficients
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261021
open CovariantSobolev LocalMetricCoordinates TensorReconstruction

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
  (q : M) (p : ℕ)

def pointCoefficients
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) (V q)) :
    EuclideanSpace ℝ ((Fin p → Fin n) × Fin r) :=
  WithLp.toLp 2 (fun i => metricFiberCoefficient (n := n) F b q
    (T (fun j => metricFrame F g (V := V) q (i.1 j))) i.2)

theorem pointCoefficients_add
    (T P : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) (V q)) :
    pointCoefficients F g b q p (T+P) =
      pointCoefficients F g b q p T + pointCoefficients F g b q p P := by
  apply PiLp.ext
  intro i
  change metricFiberCoefficient (n := n) F b q
    (T (fun j => metricFrame F g (V := V) q (i.1 j)) +
      P (fun j => metricFrame F g (V := V) q (i.1 j))) i.2 = _
  exact metricFiberCoefficient_add (n := n) F b q _ _ i.2

theorem pointCoefficients_smul (a : ℝ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) (V q)) :
    pointCoefficients F g b q p (a • T) = a • pointCoefficients F g b q p T := by
  apply PiLp.ext
  intro i
  change metricFiberCoefficient (n := n) F b q
    (a • T (fun j => metricFrame F g (V := V) q (i.1 j))) i.2 = _
  exact metricFiberCoefficient_smul (n := n) F b q a _ i.2

def pointCoefficientsLinear :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) (V q) →ₗ[ℝ]
      EuclideanSpace ℝ ((Fin p → Fin n) × Fin r) where
  toFun := pointCoefficients F g b q p
  map_add' := pointCoefficients_add F g b q p
  map_smul' := pointCoefficients_smul F g b q p

theorem pointCoefficients_injective :
    Injective (pointCoefficients F (V := V) g b q p) := by
  intro T P he
  apply tensor_eq_of_metricFrame_eq F g q
  intro i
  apply metricFiberCoefficient_injective (n := n) F b q
  funext l
  exact congrArg (fun z => z (i,l)) he

def pointReconstruct (c : EuclideanSpace ℝ ((Fin p → Fin n) × Fin r)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) (V q) :=
  tensorFromMetricCoefficients F g b q p c

theorem pointCoefficients_reconstruct
    (c : EuclideanSpace ℝ ((Fin p → Fin n) × Fin r)) :
    pointCoefficients F g b q p (pointReconstruct F (V := V) g b q p c) = c := by
  apply PiLp.ext
  rintro ⟨i,l⟩
  exact tensorFromMetricCoefficients_coefficients F g b q p c i l

theorem pointReconstruct_coefficients
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) (V q)) :
    pointReconstruct F g b q p (pointCoefficients F g b q p T) = T := by
  apply pointCoefficients_injective F g b q p
  exact pointCoefficients_reconstruct F g b q p _

def pointCoefficientEquiv :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) (V q) ≃ₗ[ℝ]
      EuclideanSpace ℝ ((Fin p → Fin n) × Fin r) :=
  { pointCoefficientsLinear F g b q p with
    invFun := pointReconstruct F g b q p
    left_inv := pointReconstruct_coefficients F g b q p
    right_inv := pointCoefficients_reconstruct F g b q p }

theorem pointReconstruct_add
    (c d : EuclideanSpace ℝ ((Fin p → Fin n) × Fin r)) :
    pointReconstruct F (V := V) g b q p (c+d) =
      pointReconstruct F g b q p c + pointReconstruct F g b q p d :=
  (pointCoefficientEquiv F (V := V) g b q p).symm.map_add c d

theorem pointReconstruct_smul (a : ℝ)
    (c : EuclideanSpace ℝ ((Fin p → Fin n) × Fin r)) :
    pointReconstruct F (V := V) g b q p (a • c) =
      a • pointReconstruct F g b q p c :=
  (pointCoefficientEquiv F (V := V) g b q p).symm.map_smul a c

theorem pointCoefficients_weightedTensor_one (T : Tensor (n := n) (V := V) p) :
    pointCoefficients F g b q p (T q) =
      CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) T q := by
  apply PiLp.ext
  intro i
  change metricFiberCoefficient (n := n) F b q
      (T q (fun j => metricFrame F g (V := V) q (i.1 j))) i.2 =
    1 * metricFiberCoefficient (n := n) F b q
      (T q (fun j => metricFrame F g (V := V) q (i.1 j))) i.2
  rw [one_mul]

end KnotHolonomy.ContractRevision20261109.SourcePointTensorCoefficients
