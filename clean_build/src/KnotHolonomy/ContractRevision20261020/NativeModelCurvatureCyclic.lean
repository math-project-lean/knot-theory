import KnotHolonomy.ContractRevision20261020.NativeModelCurvaturePolynomial
import KnotHolonomy.ContractRevision20261020.NativeCurvatureCubicCancellation
import KnotHolonomy.ContractRevision20261020.NativeModelScalarPartialFormula
import KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature

/-! Literal cyclic Bianchi coefficients of the same model curvature.
Actual Jacobi removes its cubic terms before any estimate or limit is
taken. The remaining expressions contain only this same reference,
zero tensor, first tensor and reference-cover coefficient B. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeModelCurvaturePolynomial
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeCovariantCalculus NativeWeakCurvatureConstruction NativeModelScalarCoordinates
open NativeCoverCoefficientCurvature

theorem nativeModelTensorCommutator_triple
    (a : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (B : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z X Y Z : Model 4) :
    nativeModelTensorCommutator a B z ![X,Y,Z] =
      actualCommutator SU2Model (a z ![X]) (B z ![Y,Z]) := by
  have hl : (fun i : Fin 1 => (![X,Y,Z] : Fin 3 → Model 4) (Fin.castAdd 2 i)) = ![X] := by
    funext i
    fin_cases i <;> rfl
  have hr : (fun i : Fin 2 => (![X,Y,Z] : Fin 3 → Model 4) (Fin.natAdd 1 i)) = ![Y,Z] := by
    funext i
    fin_cases i <;> rfl
  change actualCommutator SU2Model
    (a z (fun i => (![X,Y,Z] : Fin 3 → Model 4) (Fin.castAdd 2 i)))
    (B z (fun i => (![X,Y,Z] : Fin 3 → Model 4) (Fin.natAdd 1 i))) = _
  rw [hl,hr]

theorem nativeModelWeakCurvature_pair
    (a : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (da Fref : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z X Y : Model 4) :
    nativeModelWeakCurvature a da Fref z ![X,Y] =
      Fref z ![X,Y]+(da z ![X,Y]-da z ![Y,X])+
        actualCommutator SU2Model (a z ![X]) (a z ![Y]) := by
  have hs : (![X,Y] ∘ Equiv.swap (0 : Fin 2) 1) = ![Y,X] := by
    funext i
    fin_cases i <;> rfl
  have hx : (fun _ : Fin 1 => (![X,Y] : Fin 2 → Model 4) 0) = ![X] := by
    funext i
    fin_cases i <;> rfl
  have hy : (fun _ : Fin 1 => (![X,Y] : Fin 2 → Model 4) 1) = ![Y] := by
    funext i
    fin_cases i <;> rfl
  simpa only [hs,hx,hy] using nativeModelWeakCurvature_apply a da Fref z ![X,Y]

/-- The same native bracket, with all cubic terms cancelled in its
actual adjoint fiber. This identity is pointwise, including the axis. -/
theorem nativeModelWeakCurvature_cyclic_commutator
    (a : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (da Fref : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z X Y Z : Model 4) :
    actualCommutator SU2Model (a z ![X]) (nativeModelWeakCurvature a da Fref z ![Y,Z])-
      actualCommutator SU2Model (a z ![Y]) (nativeModelWeakCurvature a da Fref z ![X,Z])+
      actualCommutator SU2Model (a z ![Z]) (nativeModelWeakCurvature a da Fref z ![X,Y]) =
    (actualCommutator SU2Model (a z ![X]) (Fref z ![Y,Z])-
      actualCommutator SU2Model (a z ![Y]) (Fref z ![X,Z])+
      actualCommutator SU2Model (a z ![Z]) (Fref z ![X,Y]))+
    (actualCommutator SU2Model (a z ![X]) (da z ![Y,Z]-da z ![Z,Y])-
      actualCommutator SU2Model (a z ![Y]) (da z ![X,Z]-da z ![Z,X])+
      actualCommutator SU2Model (a z ![Z]) (da z ![X,Y]-da z ![Y,X])) := by
  rw [nativeModelWeakCurvature_pair,nativeModelWeakCurvature_pair,nativeModelWeakCurvature_pair]
  have hsplit (A B C : AdjointModel) : actualCommutator SU2Model A (B+C) =
      actualCommutator SU2Model A B+actualCommutator SU2Model A C :=
    (commutatorLinear SU2Model A).map_add B C
  simp only [hsplit]
  have hj := actualCommutator_jacobi_cyclic SU2Model (a z ![X]) (a z ![Y]) (a z ![Z])
  calc
    _ = ((actualCommutator SU2Model (a z ![X]) (Fref z ![Y,Z])-
      actualCommutator SU2Model (a z ![Y]) (Fref z ![X,Z])+
      actualCommutator SU2Model (a z ![Z]) (Fref z ![X,Y]))+
    (actualCommutator SU2Model (a z ![X]) (da z ![Y,Z]-da z ![Z,Y])-
      actualCommutator SU2Model (a z ![Y]) (da z ![X,Z]-da z ![Z,X])+
      actualCommutator SU2Model (a z ![Z]) (da z ![X,Y]-da z ![Y,X])))+
    (actualCommutator SU2Model (a z ![X]) (actualCommutator SU2Model (a z ![Y]) (a z ![Z]))-
      actualCommutator SU2Model (a z ![Y]) (actualCommutator SU2Model (a z ![X]) (a z ![Z]))+
      actualCommutator SU2Model (a z ![Z]) (actualCommutator SU2Model (a z ![X]) (a z ![Y]))) := by abel
    _ = _ := by rw [hj,add_zero]

def nativeModelCurvatureLowerCoefficient {t : ℕ} (b : Module.Basis (Fin t) ℝ AdjointModel)
    (B : CoverCoefficients)
    (a : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (i j k : Fin 4) (out : Fin t) (z : Model 4) : ℝ :=
  b.repr (B z (EuclideanSpace.basisFun (Fin 4) ℝ i)
      (F z ![EuclideanSpace.basisFun (Fin 4) ℝ j,EuclideanSpace.basisFun (Fin 4) ℝ k])+
    actualCommutator SU2Model (a z ![EuclideanSpace.basisFun (Fin 4) ℝ i])
      (F z ![EuclideanSpace.basisFun (Fin 4) ℝ j,EuclideanSpace.basisFun (Fin 4) ℝ k])) out

def nativeModelCurvatureBianchiSource {t : ℕ} (b : Module.Basis (Fin t) ℝ AdjointModel)
    (B : CoverCoefficients)
    (a : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (i j k : Fin 4) (out : Fin t) (z : Model 4) : ℝ :=
  -(nativeModelCurvatureLowerCoefficient b B a F i j k out z-
    nativeModelCurvatureLowerCoefficient b B a F j i k out z+
    nativeModelCurvatureLowerCoefficient b B a F k i j out z)

theorem nativeModelTensorCommutator_scalar_triple {t : ℕ}
    (b : Module.Basis (Fin t) ℝ AdjointModel)
    (a : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (i j k : Fin 4) (out : Fin t) (z : Model 4) :
    nativeModelScalarTensorCoefficient b (nativeModelTensorCommutator a F) ![i,j,k] out z =
      b.repr (actualCommutator SU2Model (a z ![EuclideanSpace.basisFun (Fin 4) ℝ i])
        (F z ![EuclideanSpace.basisFun (Fin 4) ℝ j,EuclideanSpace.basisFun (Fin 4) ℝ k])) out := by
  have hv : (fun l => EuclideanSpace.basisFun (Fin 4) ℝ ((![i,j,k] : Fin 3 → Fin 4) l)) =
      ![EuclideanSpace.basisFun (Fin 4) ℝ i,EuclideanSpace.basisFun (Fin 4) ℝ j,
        EuclideanSpace.basisFun (Fin 4) ℝ k] := by
    funext l
    fin_cases l <;> rfl
  unfold nativeModelScalarTensorCoefficient NativeModelCovariantPartials.actualModelTensorCoefficient
  rw [hv,nativeModelTensorCommutator_triple]

theorem nativeModelCurvatureLowerCoefficient_eq {t : ℕ}
    (b : Module.Basis (Fin t) ℝ AdjointModel) (B : CoverCoefficients)
    (a : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (i j k : Fin 4) (out : Fin t) (z : Model 4) :
    nativeModelCurvatureLowerCoefficient b B a F i j k out z =
      (∑ input : Fin t, nativeModelConnectionScalarCoefficient b B i out input z*
        nativeModelScalarTensorCoefficient b F ![j,k] input z)+
      nativeModelScalarTensorCoefficient b (nativeModelTensorCommutator a F) ![i,j,k] out z := by
  have hv : (fun l => EuclideanSpace.basisFun (Fin 4) ℝ ((![j,k] : Fin 2 → Fin 4) l)) =
      ![EuclideanSpace.basisFun (Fin 4) ℝ j,EuclideanSpace.basisFun (Fin 4) ℝ k] := by
    funext l
    fin_cases l <;> rfl
  rw [nativeModelTensorCommutator_scalar_triple]
  let L : AdjointModel →ₗ[ℝ] ℝ := b.coord out
  change L (B z (EuclideanSpace.basisFun (Fin 4) ℝ i)
      (F z ![EuclideanSpace.basisFun (Fin 4) ℝ j,EuclideanSpace.basisFun (Fin 4) ℝ k])+
    actualCommutator SU2Model (a z ![EuclideanSpace.basisFun (Fin 4) ℝ i])
      (F z ![EuclideanSpace.basisFun (Fin 4) ℝ j,EuclideanSpace.basisFun (Fin 4) ℝ k])) = _
  rw [map_add]
  congr 1
  have h := nativeBasisCoordinate_linear_apply b (B z (EuclideanSpace.basisFun (Fin 4) ℝ i))
    (F z ![EuclideanSpace.basisFun (Fin 4) ℝ j,EuclideanSpace.basisFun (Fin 4) ℝ k]) out
  simpa only [L,Module.Basis.coord_apply,nativeModelConnectionScalarCoefficient,nativeModelScalarTensorCoefficient,
    NativeModelCovariantPartials.actualModelTensorCoefficient,hv] using h

theorem nativeModelWeakCurvature_cyclicBracket_coefficient {t : ℕ}
    (b : Module.Basis (Fin t) ℝ AdjointModel)
    (a : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (da Fref : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (i j k : Fin 4) (out : Fin t) (z : Model 4) :
    let cF := fun idx => nativeModelScalarTensorCoefficient b
      (nativeModelTensorCommutator a (nativeModelWeakCurvature a da Fref)) idx out z
    let cR := fun idx => nativeModelScalarTensorCoefficient b (nativeModelTensorCommutator a Fref) idx out z
    let cD := fun idx => nativeModelScalarTensorCoefficient b (nativeModelTensorCommutator a da) idx out z
    cF ![i,j,k]-cF ![j,i,k]+cF ![k,i,j] =
      (cR ![i,j,k]-cR ![j,i,k]+cR ![k,i,j])+
      ((cD ![i,j,k]-cD ![i,k,j])-(cD ![j,i,k]-cD ![j,k,i])+
        (cD ![k,i,j]-cD ![k,j,i])) := by
  dsimp only
  simp only [nativeModelTensorCommutator_scalar_triple]
  let L : AdjointModel →ₗ[ℝ] ℝ := b.coord out
  have hsub (A B C : AdjointModel) : actualCommutator SU2Model A (B-C) =
      actualCommutator SU2Model A B-actualCommutator SU2Model A C :=
    (commutatorLinear SU2Model A).map_sub B C
  have h := congrArg L (nativeModelWeakCurvature_cyclic_commutator a da Fref z
    (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j)
    (EuclideanSpace.basisFun (Fin 4) ℝ k))
  simp only [hsub,map_add,map_sub] at h
  simpa only [L,Module.Basis.coord_apply] using h

end KnotHolonomy.ContractRevision20261020.NativeModelCurvaturePolynomial
