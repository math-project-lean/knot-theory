import KnotHolonomy.ContractRevision20261020.NativeModelCurvatureCyclic

/-! Alternation of the SAME recovered model curvature polynomial.
This is literal finite tensor algebra, including every full-cover axis
value, rather than an a.e. or separately chosen alternating substitute. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeModelCurvaturePolynomial
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeWeakCurvatureConstruction NativeCoverCoefficientCurvature NativeModelScalarCoordinates
open NativeModelCovariantPartials

private theorem nativeCLM_map_neg_explicit
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) (v : V) : L (-v) = -L v := by
  exact map_neg L v

private theorem nativeCLM_map_zero_explicit
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) : L 0 = 0 := by
  exact map_zero L

theorem nativeModelScalarTensorCoefficient_pair {r : ℕ}
    (b : Module.Basis (Fin r) ℝ AdjointModel)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (i j : Fin 4) (out : Fin r) (z : Model 4) :
    nativeModelScalarTensorCoefficient b f ![i,j] out z =
      b.repr (f z ![EuclideanSpace.basisFun (Fin 4) ℝ i,EuclideanSpace.basisFun (Fin 4) ℝ j]) out := by
  have hv : (fun l => EuclideanSpace.basisFun (Fin 4) ℝ ((![i,j] : Fin 2 → Fin 4) l)) =
      ![EuclideanSpace.basisFun (Fin 4) ℝ i,EuclideanSpace.basisFun (Fin 4) ℝ j] := by
    funext l
    fin_cases l <;> rfl
  change b.repr (f z (fun l => EuclideanSpace.basisFun (Fin 4) ℝ ((![i,j] : Fin 2 → Fin 4) l))) out = _
  rw [hv]

theorem nativeModelActualCommutator_swap (A B : AdjointModel) :
    actualCommutator SU2Model A B = -actualCommutator SU2Model B A := by
  apply Subtype.ext
  change (AdjointFiber.toEnd SU2Model A).comp (AdjointFiber.toEnd SU2Model B)-
    (AdjointFiber.toEnd SU2Model B).comp (AdjointFiber.toEnd SU2Model A) =
    -((AdjointFiber.toEnd SU2Model B).comp (AdjointFiber.toEnd SU2Model A)-
      (AdjointFiber.toEnd SU2Model A).comp (AdjointFiber.toEnd SU2Model B))
  exact (neg_sub _ _).symm

theorem nativeRecoveredCoverTensor_swap (B : CoverCoefficients) (z X Y : Model 4) :
    recoveredCoverTensor B z ![X,Y] = -recoveredCoverTensor B z ![Y,X] := by
  have hOp : coverOperatorCurvature B z X Y = -coverOperatorCurvature B z Y X := by
    rw [coverOperatorCurvature_apply,coverOperatorCurvature_apply]
    abel
  change NativeAdjointCurvatureRecovery.curvatureRecovery (coverOperatorCurvature B z X Y) =
    -NativeAdjointCurvatureRecovery.curvatureRecovery (coverOperatorCurvature B z Y X)
  rw [hOp]
  exact nativeCLM_map_neg_explicit NativeAdjointCurvatureRecovery.curvatureRecovery _

theorem nativeRecoveredCoverTensor_self (B : CoverCoefficients) (z X : Model 4) :
    recoveredCoverTensor B z ![X,X] = 0 := by
  change NativeAdjointCurvatureRecovery.curvatureRecovery (coverOperatorCurvature B z X X) = 0
  rw [coverOperatorCurvature_self]
  exact nativeCLM_map_zero_explicit NativeAdjointCurvatureRecovery.curvatureRecovery

theorem nativeModelWeakCurvature_recovered_swap
    (a : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (da : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (B : CoverCoefficients) (z X Y : Model 4) :
    nativeModelWeakCurvature a da (recoveredCoverTensor B) z ![X,Y] =
      -nativeModelWeakCurvature a da (recoveredCoverTensor B) z ![Y,X] := by
  rw [nativeModelWeakCurvature_pair,nativeModelWeakCurvature_pair,
    nativeRecoveredCoverTensor_swap B z X Y,nativeModelActualCommutator_swap (a z ![X]) (a z ![Y])]
  abel

theorem nativeModelWeakCurvature_recovered_self
    (a : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (da : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (B : CoverCoefficients) (z X : Model 4) :
    nativeModelWeakCurvature a da (recoveredCoverTensor B) z ![X,X] = 0 := by
  rw [nativeModelWeakCurvature_pair,nativeRecoveredCoverTensor_self,sub_self,
    actualCommutator_self,add_zero,add_zero]

end KnotHolonomy.ContractRevision20261020.NativeModelCurvaturePolynomial
