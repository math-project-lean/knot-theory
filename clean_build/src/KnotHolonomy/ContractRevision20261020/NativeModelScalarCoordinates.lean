import KnotHolonomy.ContractRevision20261020.NativeModelCovariantPartialLp
import KnotHolonomy.ContractRevision20261020.NativeLinearLpConvergence

/-! Literal finite coordinates of the actual model tensor. The tensor
evaluation and the fiber coordinate are genuine continuous linear maps;
thus they preserve the SAME L2 limit and commute with actual derivatives. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter
open scoped Topology ContDiff ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeModelScalarCoordinates
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeCovariantCalculus NativeModelCovariantPartials

variable {n p r : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

local instance nativeModelScalarTensorNormedGroup :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W) :=
  ContinuousMultilinearMap.normedAddCommGroup

def nativeModelScalarTensorProjection (b : Module.Basis (Fin r) ℝ W)
    (index : Fin p → Fin n) (out : Fin r) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W →L[ℝ] ℝ := by
  letI : FiniteDimensional ℝ W := b.finiteDimensional_of_finite
  exact (b.coord out).toContinuousLinearMap.comp
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin p => Model n) W
      (fun j => EuclideanSpace.basisFun (Fin n) ℝ (index j)))

def nativeModelScalarTensorCoefficient (b : Module.Basis (Fin r) ℝ W)
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (index : Fin p → Fin n) (out : Fin r) (z : Model n) : ℝ :=
  b.repr (actualModelTensorCoefficient f index z) out

theorem nativeModelScalarTensorProjection_apply (b : Module.Basis (Fin r) ℝ W)
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (index : Fin p → Fin n) (out : Fin r) (z : Model n) :
    nativeModelScalarTensorProjection b index out (f z) =
      nativeModelScalarTensorCoefficient b f index out z := rfl

theorem nativeModelScalarTensorCoefficient_contDiffOn (b : Module.Basis (Fin r) ℝ W)
    (U : Set (Model n))
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (hf : ContDiffOn ℝ ∞ f U) (index : Fin p → Fin n) (out : Fin r) :
    ContDiffOn ℝ ∞ (nativeModelScalarTensorCoefficient b f index out) U := by
  exact (nativeModelScalarTensorProjection b index out).contDiff.comp_contDiffOn hf

theorem nativeModelScalarTensorCoefficient_memLp (b : Module.Basis (Fin r) ℝ W)
    (μ : Measure (Model n))
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (hf : MemLp f 2 μ) (index : Fin p → Fin n) (out : Fin r) :
    MemLp (nativeModelScalarTensorCoefficient b f index out) 2 μ :=
  hf.continuousLinearMap_comp (nativeModelScalarTensorProjection b index out)

theorem nativeModelScalarTensorCoefficient_tendsto_L2
    (b : Module.Basis (Fin r) ℝ W) (μ : Measure (Model n))
    (fN : ℕ → Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (hfN : ∀ N, AEStronglyMeasurable (fN N) μ) (hf : AEStronglyMeasurable f μ)
    (hconv : Tendsto (fun N => eLpNorm (fN N-f) 2 μ) atTop (𝓝 0))
    (index : Fin p → Fin n) (out : Fin r) :
    Tendsto (fun N => eLpNorm
      (nativeModelScalarTensorCoefficient b (fN N) index out-
        nativeModelScalarTensorCoefficient b f index out) 2 μ) atTop (𝓝 0) :=
  nativeContinuousLinearMap_Lp_tendsto μ 2
    (nativeModelScalarTensorProjection b index out) atTop fN f hfN hf hconv

theorem nativeBasisCoordinate_fderiv (b : Module.Basis (Fin r) ℝ W)
    (f : Model n → W) (z : Model n) (hf : DifferentiableAt ℝ f z)
    (out : Fin r) (v : Model n) :
    fderiv ℝ (fun x => b.repr (f x) out) z v = b.repr (fderiv ℝ f z v) out := by
  letI : FiniteDimensional ℝ W := b.finiteDimensional_of_finite
  let L : W →L[ℝ] ℝ := (b.coord out).toContinuousLinearMap
  have h := (L.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  exact congrArg (fun D => D v) h

/-- The actual derivative of the scalar tensor coordinate is the same
fiber coordinate of the actual vector coefficient derivative. -/
theorem nativeModelScalarTensorCoefficient_fderiv (b : Module.Basis (Fin r) ℝ W)
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (z : Model n) (hf : DifferentiableAt ℝ f z)
    (i : Fin n) (index : Fin p → Fin n) (out : Fin r) :
    fderiv ℝ (nativeModelScalarTensorCoefficient b f index out) z
        (EuclideanSpace.basisFun (Fin n) ℝ i) =
      b.repr (fderiv ℝ (actualModelTensorCoefficient f index) z
        (EuclideanSpace.basisFun (Fin n) ℝ i)) out := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin p => Model n) W
    (fun j => EuclideanSpace.basisFun (Fin n) ℝ (index j))
  exact nativeBasisCoordinate_fderiv b (actualModelTensorCoefficient f index) z
    (L.differentiableAt.comp z hf) out (EuclideanSpace.basisFun (Fin n) ℝ i)

end KnotHolonomy.ContractRevision20261020.NativeModelScalarCoordinates
