import KnotHolonomy.ContractRevision20261020.NativeModelScalarPartialFormula
import KnotHolonomy.ContractRevision20261020.NativeLocalFourierDerivativeGain

/-! Genuine Fourier regularity of a model tensor follows from the actual
weak partials of the SAME adjacent covariant tensors. Only the original
smooth B and metric coefficients multiply those tensors. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeModelScalarCoordinates
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open NativeCovariantCalculus NativeModelCovariantPartialBounds

variable {n p r : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

local instance nativeModelWeakFourierEndNormed : NormedAddCommGroup (W →L[ℝ] W) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance nativeModelWeakFourierConnectionNormed :
    NormedAddCommGroup (Model n →L[ℝ] W →L[ℝ] W) := ContinuousLinearMap.toNormedAddCommGroup

theorem nativeModelScalarPartial_localFourierSobolev
    (b : Module.Basis (Fin r) ℝ W) (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (U : Set (Model n)) (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U)
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (df : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model n) W)
    (s : ℝ)
    (hf : ∀ (index : Fin p → Fin n) (out : Fin r),
      nativeLocalFourierSobolev U (nativeModelScalarTensorCoefficient b f index out) s)
    (hdf : ∀ (index : Fin (p+1) → Fin n) (out : Fin r),
      nativeLocalFourierSobolev U (nativeModelScalarTensorCoefficient b df index out) s)
    (i : Fin n) (index : Fin p → Fin n) (out : Fin r) :
    nativeLocalFourierSobolev U (nativeModelScalarPartialCoefficient b g B f df i index out) s := by
  have hconn (input : Fin r) : nativeLocalFourierSobolev U
      (fun z => nativeModelConnectionScalarCoefficient b B i out input z*
        nativeModelScalarTensorCoefficient b f index input z) s :=
    nativeLocalFourierSobolev_mul_contDiffOn hU (hf index input)
      (nativeModelConnectionScalarCoefficient_contDiffOn b B U hB i out input)
  have hchrist (slot : Fin p) (l : Fin n) : nativeLocalFourierSobolev U
      (fun z => christoffel g (0 : Model n) z l i (index slot)*
        nativeModelScalarTensorCoefficient b f (Function.update index slot l) out z) s :=
    nativeLocalFourierSobolev_mul_contDiffOn hU (hf (Function.update index slot l) out)
      (actualModelChristoffel_contDiff g l i (index slot)).contDiffOn
  have hsumconn := nativeLocalFourierSobolev_finsetSum Finset.univ U s
    (fun input z => nativeModelConnectionScalarCoefficient b B i out input z*
      nativeModelScalarTensorCoefficient b f index input z) hconn
  have hsumchrist := nativeLocalFourierSobolev_finsetSum Finset.univ U s
    (fun slot z => ∑ l : Fin n, christoffel g (0 : Model n) z l i (index slot)*
      nativeModelScalarTensorCoefficient b f (Function.update index slot l) out z)
    (fun slot => nativeLocalFourierSobolev_finsetSum Finset.univ U s
      (fun l z => christoffel g (0 : Model n) z l i (index slot)*
        nativeModelScalarTensorCoefficient b f (Function.update index slot l) out z) (hchrist slot))
  have hexact : nativeModelScalarPartialCoefficient b g B f df i index out =
      (nativeModelScalarTensorCoefficient b df (Fin.cons i index) out-
        (fun z => ∑ input : Fin r, nativeModelConnectionScalarCoefficient b B i out input z*
          nativeModelScalarTensorCoefficient b f index input z)) +
        (fun z => ∑ slot : Fin p, ∑ l : Fin n, christoffel g (0 : Model n) z l i (index slot)*
          nativeModelScalarTensorCoefficient b f (Function.update index slot l) out z) := by
    funext z
    exact nativeModelScalarPartialCoefficient_eq b g B f df i index out z
  rw [hexact]
  exact nativeLocalFourierSobolev_add
    (nativeLocalFourierSobolev_sub (hdf (Fin.cons i index) out) hsumconn) hsumchrist

theorem nativeModelWeakTensor_localFourier_gain
    (b : Module.Basis (Fin r) ℝ W) (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (U : Set (Model n)) (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U)
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (df : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model n) W)
    (s : ℝ)
    (hf : ∀ (index : Fin p → Fin n) (out : Fin r),
      nativeLocalFourierSobolev U (nativeModelScalarTensorCoefficient b f index out) s)
    (hdf : ∀ (index : Fin (p+1) → Fin n) (out : Fin r),
      nativeLocalFourierSobolev U (nativeModelScalarTensorCoefficient b df index out) s)
    (hweak : ∀ (i : Fin n) (index : Fin p → Fin n) (out : Fin r) (test : Model n → ℝ),
      ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ U →
      (∫ z, nativeModelScalarPartialCoefficient b g B f df i index out z*test z) =
        -(∫ z, nativeModelScalarTensorCoefficient b f index out z*
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i))) :
    ∀ (index : Fin p → Fin n) (out : Fin r),
      nativeLocalFourierSobolev U (nativeModelScalarTensorCoefficient b f index out) (s+1) := by
  intro index out
  exact nativeLocalFourierSobolev_gain_of_weakPartials U
    (nativeModelScalarTensorCoefficient b f index out)
    (fun i => nativeModelScalarPartialCoefficient b g B f df i index out) s (hf index out)
    (fun i => nativeModelScalarPartial_localFourierSobolev b g B U hU hB f df s hf hdf i index out)
    (fun i => hweak i index out)

end KnotHolonomy.ContractRevision20261020.NativeModelScalarCoordinates
