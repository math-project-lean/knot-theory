import KnotHolonomy.ContractRevision20261020.NativeModelScalarCoordinates

/-! Exact finite scalar expansion of the SAME model covariant partial.
The genuine connection B and actual Christoffel symbols are retained;
their coefficients are smooth on the original full covering domain. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeModelScalarCoordinates
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open NativeModelCovariantPartials NativeModelCovariantPartialBounds

variable {n p r : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

local instance nativeModelScalarPartialEndNormed : NormedAddCommGroup (W →L[ℝ] W) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance nativeModelScalarPartialConnectionNormed :
    NormedAddCommGroup (Model n →L[ℝ] W →L[ℝ] W) := ContinuousLinearMap.toNormedAddCommGroup

theorem nativeBasisCoordinate_linear_apply (b : Module.Basis (Fin r) ℝ W)
    (A : W →L[ℝ] W) (w : W) (out : Fin r) :
    b.repr (A w) out = ∑ input : Fin r, b.repr (A (b input)) out*b.repr w input := by
  let L : W →ₗ[ℝ] ℝ := (b.coord out).comp A.toLinearMap
  change L w = ∑ input : Fin r, L (b input)*b.repr w input
  calc
    _ = L (∑ input : Fin r, b.repr w input • b input) := congrArg L (b.sum_repr w).symm
    _ = ∑ input : Fin r, b.repr w input*L (b input) := by
      rw [map_sum]
      simp only [map_smul,smul_eq_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro input hinput
      exact mul_comm _ _

def nativeModelConnectionScalarCoefficient (b : Module.Basis (Fin r) ℝ W)
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (i : Fin n) (out input : Fin r) (z : Model n) : ℝ :=
  b.repr (B z (EuclideanSpace.basisFun (Fin n) ℝ i) (b input)) out

def nativeModelScalarPartialCoefficient (b : Module.Basis (Fin r) ℝ W)
    (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (df : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model n) W)
    (i : Fin n) (index : Fin p → Fin n) (out : Fin r) (z : Model n) : ℝ :=
  b.repr (actualModelPartialCoefficient g B f df i index z) out

theorem nativeModelConnectionScalarCoefficient_contDiffOn (b : Module.Basis (Fin r) ℝ W)
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (U : Set (Model n)) (hB : ContDiffOn ℝ ∞ B U) (i : Fin n) (out input : Fin r) :
    ContDiffOn ℝ ∞ (nativeModelConnectionScalarCoefficient b B i out input) U := by
  letI : FiniteDimensional ℝ W := b.finiteDimensional_of_finite
  have h1 : ContDiffOn ℝ ∞ (fun z => B z (EuclideanSpace.basisFun (Fin n) ℝ i)) U :=
    hB.clm_apply contDiffOn_const
  have h2 : ContDiffOn ℝ ∞ (fun z => B z (EuclideanSpace.basisFun (Fin n) ℝ i) (b input)) U :=
    h1.clm_apply contDiffOn_const
  exact (b.coord out).toContinuousLinearMap.contDiff.comp_contDiffOn h2

theorem nativeModelScalarPartialCoefficient_eq (b : Module.Basis (Fin r) ℝ W)
    (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (df : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model n) W)
    (i : Fin n) (index : Fin p → Fin n) (out : Fin r) (z : Model n) :
    nativeModelScalarPartialCoefficient b g B f df i index out z =
      nativeModelScalarTensorCoefficient b df (Fin.cons i index) out z -
        (∑ input : Fin r, nativeModelConnectionScalarCoefficient b B i out input z*
          nativeModelScalarTensorCoefficient b f index input z) +
        ∑ slot : Fin p, ∑ l : Fin n, christoffel g (0 : Model n) z l i (index slot)*
          nativeModelScalarTensorCoefficient b f (Function.update index slot l) out z := by
  let L : W →ₗ[ℝ] ℝ := b.coord out
  change L (actualModelTensorCoefficient df (Fin.cons i index) z -
    B z (EuclideanSpace.basisFun (Fin n) ℝ i) (actualModelTensorCoefficient f index z) +
    ∑ slot : Fin p, ∑ l : Fin n,
      christoffel g (0 : Model n) z l i (index slot) •
        actualModelTensorCoefficient f (Function.update index slot l) z) = _
  simp only [map_add,map_sub,map_sum,map_smul,smul_eq_mul]
  have hB := nativeBasisCoordinate_linear_apply b
    (B z (EuclideanSpace.basisFun (Fin n) ℝ i)) (actualModelTensorCoefficient f index z) out
  change L (B z (EuclideanSpace.basisFun (Fin n) ℝ i)
    (actualModelTensorCoefficient f index z)) = _ at hB
  rw [hB]
  rfl

end KnotHolonomy.ContractRevision20261020.NativeModelScalarCoordinates
