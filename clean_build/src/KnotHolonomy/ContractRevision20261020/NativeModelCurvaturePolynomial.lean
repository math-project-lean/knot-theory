import KnotHolonomy.ContractRevision20261020.NativeModelScalarCoordinates
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorCommutator
import KnotHolonomy.ContractRevision20261020.NativeChartCommutatorCoefficients
import KnotHolonomy.ContractRevision20261020.NativeLocalFourierSobolev

/-! The literal model curvature polynomial on the full normal cover.
It uses ONE actual zero tensor, ONE actual first tensor and ONE reference
tensor. Its scalar coordinates are finite polynomials in precisely those
objects. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeModelCurvaturePolynomial
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeCovariantCalculus NativeModelScalarCoordinates NativeModelCovariantPartials
open NativeWeakCurvatureConstruction NativeSmoothBianchi

def nativeModelTensorCommutator {n p r : ℕ}
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) AdjointModel)
    (h : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin r => Model n) AdjointModel)
    (z : Model n) : ContinuousMultilinearMap ℝ (fun _ : Fin (p+r) => Model n) AdjointModel :=
  actualBilinearTensorProduct (commutatorContinuous SU2Model) (f z) (h z)

theorem nativeModelTensorCommutator_scalarCoefficient {n p r t : ℕ}
    (b : Module.Basis (Fin t) ℝ AdjointModel)
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) AdjointModel)
    (h : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin r => Model n) AdjointModel)
    (index : Fin (p+r) → Fin n) (out : Fin t) (z : Model n) :
    nativeModelScalarTensorCoefficient b (nativeModelTensorCommutator f h) index out z =
      ∑ left : Fin t, ∑ right : Fin t, nativeCommutatorConstant b out left right*
        nativeModelScalarTensorCoefficient b f (fun i => index (Fin.castAdd r i)) left z*
        nativeModelScalarTensorCoefficient b h (fun i => index (Fin.natAdd p i)) right z :=
  nativeModelCommutator_coefficient b
    (actualModelTensorCoefficient f (fun i => index (Fin.castAdd r i)) z)
    (actualModelTensorCoefficient h (fun i => index (Fin.natAdd p i)) z) out

theorem nativeModelTensorCommutator_localFourier {n p r t : ℕ}
    (b : Module.Basis (Fin t) ℝ AdjointModel) (U : Set (Model n)) (hU : IsOpen U)
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) AdjointModel)
    (h : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin r => Model n) AdjointModel)
    (s : ℝ)
    (hproducts : ∀ (index : Fin p → Fin n) (out : Fin t)
        (index' : Fin r → Fin n) (out' : Fin t),
      nativeLocalFourierSobolev U (fun z => nativeModelScalarTensorCoefficient b f index out z*
        nativeModelScalarTensorCoefficient b h index' out' z) s)
    (index : Fin (p+r) → Fin n) (out : Fin t) :
    nativeLocalFourierSobolev U
      (nativeModelScalarTensorCoefficient b (nativeModelTensorCommutator f h) index out) s := by
  have hsum : nativeLocalFourierSobolev U (fun z => ∑ left : Fin t, ∑ right : Fin t,
      nativeCommutatorConstant b out left right*
        (nativeModelScalarTensorCoefficient b f (fun i => index (Fin.castAdd r i)) left z*
          nativeModelScalarTensorCoefficient b h (fun i => index (Fin.natAdd p i)) right z)) s := by
    apply nativeLocalFourierSobolev_finsetSum Finset.univ U s
    intro left
    apply nativeLocalFourierSobolev_finsetSum Finset.univ U s
    intro right
    have hc : ContDiffOn ℝ ∞ (fun _ : Model n => nativeCommutatorConstant b out left right) U :=
      contDiffOn_const
    exact nativeLocalFourierSobolev_mul_contDiffOn hU
      (hproducts (fun i => index (Fin.castAdd r i)) left (fun i => index (Fin.natAdd p i)) right) hc
  have heq : (fun z => ∑ left : Fin t, ∑ right : Fin t,
      nativeCommutatorConstant b out left right*
        (nativeModelScalarTensorCoefficient b f (fun i => index (Fin.castAdd r i)) left z*
          nativeModelScalarTensorCoefficient b h (fun i => index (Fin.natAdd p i)) right z)) =
      nativeModelScalarTensorCoefficient b (nativeModelTensorCommutator f h) index out := by
    funext z
    rw [nativeModelTensorCommutator_scalarCoefficient]
    simp only [mul_assoc]
  exact heq ▸ hsum

def nativeModelWeakCurvature
    (a : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (da Fref : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z : Model 4) : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel :=
  Fref z+(da z-ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1) (da z))+
    nativeModelTensorCommutator a a z

theorem nativeModelWeakCurvature_apply
    (a : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (da Fref : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z : Model 4) (v : Fin 2 → Model 4) :
    nativeModelWeakCurvature a da Fref z v =
      Fref z v+(da z v-da z (v ∘ Equiv.swap (0 : Fin 2) 1))+
        actualCommutator SU2Model (a z (fun _ : Fin 1 => v 0)) (a z (fun _ : Fin 1 => v 1)) := by
  have hl : (fun i : Fin 1 => v (Fin.castAdd 1 i)) = (fun _ : Fin 1 => v 0) := by
    funext i
    fin_cases i
    rfl
  have hr : (fun i : Fin 1 => v (Fin.natAdd 1 i)) = (fun _ : Fin 1 => v 1) := by
    funext i
    fin_cases i
    rfl
  change Fref z v+(da z v-da z (v ∘ Equiv.swap (0 : Fin 2) 1))+
    actualCommutator SU2Model (a z (fun i => v (Fin.castAdd 1 i)))
      (a z (fun i => v (Fin.natAdd 1 i))) = _
  rw [hl,hr]

theorem nativeModelWeakCurvature_scalarCoefficient {t : ℕ}
    (b : Module.Basis (Fin t) ℝ AdjointModel)
    (a : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (da Fref : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (index : Fin 2 → Fin 4) (out : Fin t) (z : Model 4) :
    nativeModelScalarTensorCoefficient b (nativeModelWeakCurvature a da Fref) index out z =
      nativeModelScalarTensorCoefficient b Fref index out z+
        (nativeModelScalarTensorCoefficient b da index out z-
          nativeModelScalarTensorCoefficient b da (index ∘ Equiv.swap (0 : Fin 2) 1) out z)+
        nativeModelScalarTensorCoefficient b (nativeModelTensorCommutator a a) index out z := by
  let L : AdjointModel →ₗ[ℝ] ℝ := b.coord out
  change L (Fref z (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j))+
    (da z (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j))-
      da z (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index (Equiv.swap (0 : Fin 2) 1 j))))+
    nativeModelTensorCommutator a a z (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j))) = _
  simp only [map_add,map_sub]
  rfl

end KnotHolonomy.ContractRevision20261020.NativeModelCurvaturePolynomial
