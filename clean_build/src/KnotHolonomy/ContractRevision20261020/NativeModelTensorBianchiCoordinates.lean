import KnotHolonomy.ContractRevision20261020.NativeModelCurvatureCyclic

/-! Exact scalar coordinates of the same model tensor Bianchi identity.
The Christoffel terms of the actual metric cancel by their proved
symmetry and the same two-form's alternation. The result contains the
literal scalar derivative and the same B plus adjoint commutator. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeModelTensorBianchiCoordinates
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors CovariantSobolev
open NativeCovariantCalculus NativeModelCovariantTensor NativeModelCovariantPartials
open NativeModelScalarCoordinates NativeModelCurvaturePolynomial NativeCoverCoefficientCurvature
open NativeWeakCurvatureConstruction

private theorem nativeFinPair_update_zero {V : Type*} (X Y Z : V) :
    Function.update ![X,Y] 0 Z = ![Z,Y] := by
  funext i
  fin_cases i <;> simp

private theorem nativeFinPair_update_one {V : Type*} (X Y Z : V) :
    Function.update ![X,Y] 1 Z = ![X,Z] := by
  funext i
  fin_cases i <;> simp

private theorem nativeModelTensorPairCoefficient
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z : Model 4) (i j : Fin 4) :
    actualModelTensorCoefficient f ![i,j] z =
      f z ![EuclideanSpace.basisFun (Fin 4) ℝ i,EuclideanSpace.basisFun (Fin 4) ℝ j] := by
  apply congrArg (f z)
  funext l
  fin_cases l <;> rfl

private theorem nativeModelTensorTripleCoefficient
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => Model 4) AdjointModel)
    (z : Model 4) (i j k : Fin 4) :
    actualModelTensorCoefficient f ![i,j,k] z =
      f z ![EuclideanSpace.basisFun (Fin 4) ℝ i,EuclideanSpace.basisFun (Fin 4) ℝ j,
        EuclideanSpace.basisFun (Fin 4) ℝ k] := by
  apply congrArg (f z)
  funext l
  fin_cases l <;> rfl

/-- The two actual LC slot corrections in the literal partial formula. -/
theorem nativeModelTwoTensor_partial
    (g : SmoothMetric (n := 4) (Model 4)) (B : CoverCoefficients)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z : Model 4) (hf : DifferentiableAt ℝ f z) (i j k : Fin 4) :
    fderiv ℝ (actualModelTensorCoefficient f ![j,k]) z (EuclideanSpace.basisFun (Fin 4) ℝ i) =
      actualModelTensorCoefficient (actualModelCovariantTensor g B f) ![i,j,k] z-
        B z (EuclideanSpace.basisFun (Fin 4) ℝ i) (actualModelTensorCoefficient f ![j,k] z)+
      ((∑ l : Fin 4, christoffel g (0 : Model 4) z l i j • actualModelTensorCoefficient f ![l,k] z)+
       (∑ l : Fin 4, christoffel g (0 : Model 4) z l i k • actualModelTensorCoefficient f ![j,l] z)) := by
  have h := actualModelTensorCoefficient_partial_eq g B f z hf i ![j,k]
  have hcons : Fin.cons i ![j,k] = ![i,j,k] := by
    funext l
    fin_cases l <;> rfl
  simpa only [actualModelPartialCoefficient,Fin.sum_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one,nativeFinPair_update_zero,nativeFinPair_update_one,hcons] using h

/-- The exact cyclic LC correction sum is zero for the actual metric
and one antisymmetric coefficient array. -/
theorem nativeModelTwoTensor_christoffel_cyclic
    (g : SmoothMetric (n := 4) (Model 4)) (z : Model 4)
    (c : Fin 4 → Fin 4 → AdjointModel) (hc : ∀ i j, c i j = -c j i) (i j k : Fin 4) :
    ((∑ l : Fin 4, christoffel g (0 : Model 4) z l i j • c l k)+
      (∑ l : Fin 4, christoffel g (0 : Model 4) z l i k • c j l))-
    ((∑ l : Fin 4, christoffel g (0 : Model 4) z l j i • c l k)+
      (∑ l : Fin 4, christoffel g (0 : Model 4) z l j k • c i l))+
    ((∑ l : Fin 4, christoffel g (0 : Model 4) z l k i • c l j)+
      (∑ l : Fin 4, christoffel g (0 : Model 4) z l k j • c i l)) = 0 := by
  have h1 : (∑ l : Fin 4, christoffel g (0 : Model 4) z l j i • c l k) =
      ∑ l : Fin 4, christoffel g (0 : Model 4) z l i j • c l k := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [christoffel_symmetric g (0 : Model 4) z l j i]
  have h2 : (∑ l : Fin 4, christoffel g (0 : Model 4) z l k j • c i l) =
      ∑ l : Fin 4, christoffel g (0 : Model 4) z l j k • c i l := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [christoffel_symmetric g (0 : Model 4) z l k j]
  have h3 : (∑ l : Fin 4, christoffel g (0 : Model 4) z l k i • c l j) =
      -(∑ l : Fin 4, christoffel g (0 : Model 4) z l i k • c j l) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    rw [christoffel_symmetric g (0 : Model 4) z l k i,hc l j,smul_neg]
  rw [h1,h2,h3]
  abel

/-- Scalar Bianchi is derived from the SAME covariant tensor equation;
there is no new first-derivative or coordinate-equation assumption. -/
theorem nativeModelCurvature_bianchi_scalar {r : ℕ} (b : Module.Basis (Fin r) ℝ AdjointModel)
    (g : SmoothMetric (n := 4) (Model 4)) (B : CoverCoefficients)
    (a : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z : Model 4) (hf : DifferentiableAt ℝ f z)
    (hswap : ∀ X Y : Model 4, f z ![X,Y] = -f z ![Y,X])
    (hcov : ∀ X Y Z : Model 4,
      (actualModelCovariantTensor g B f z ![X,Y,Z]+actualCommutator SU2Model (a z ![X]) (f z ![Y,Z]))-
        (actualModelCovariantTensor g B f z ![Y,X,Z]+actualCommutator SU2Model (a z ![Y]) (f z ![X,Z]))+
        (actualModelCovariantTensor g B f z ![Z,X,Y]+actualCommutator SU2Model (a z ![Z]) (f z ![X,Y])) = 0)
    (i j k : Fin 4) (out : Fin r) :
    fderiv ℝ (nativeModelScalarTensorCoefficient b f ![j,k] out) z (EuclideanSpace.basisFun (Fin 4) ℝ i)-
      fderiv ℝ (nativeModelScalarTensorCoefficient b f ![i,k] out) z (EuclideanSpace.basisFun (Fin 4) ℝ j)+
      fderiv ℝ (nativeModelScalarTensorCoefficient b f ![i,j] out) z (EuclideanSpace.basisFun (Fin 4) ℝ k)+
      (nativeModelCurvatureLowerCoefficient b B a f i j k out z-
        nativeModelCurvatureLowerCoefficient b B a f j i k out z+
        nativeModelCurvatureLowerCoefficient b B a f k i j out z) = 0 := by
  let e : Fin 4 → Model 4 := EuclideanSpace.basisFun (Fin 4) ℝ
  let c : Fin 4 → Fin 4 → AdjointModel := fun v w => actualModelTensorCoefficient f ![v,w] z
  let D : Fin 4 → Fin 4 → Fin 4 → AdjointModel := fun t v w =>
    fderiv ℝ (actualModelTensorCoefficient f ![v,w]) z (e t)
  let lower : Fin 4 → Fin 4 → Fin 4 → AdjointModel := fun t v w =>
    B z (e t) (c v w)+actualCommutator SU2Model (a z ![e t]) (c v w)
  have hc (v w : Fin 4) : c v w = -c w v := by
    change actualModelTensorCoefficient f ![v,w] z = -actualModelTensorCoefficient f ![w,v] z
    rw [nativeModelTensorPairCoefficient,nativeModelTensorPairCoefficient]
    exact hswap (e v) (e w)
  have hΓ := nativeModelTwoTensor_christoffel_cyclic g z c hc i j k
  have hB := hcov (e i) (e j) (e k)
  have hvector : (D i j k-D j i k+D k i j)+(lower i j k-lower j i k+lower k i j) = 0 := by
    dsimp only [D,lower,c]
    rw [nativeModelTwoTensor_partial g B f z hf i j k,
      nativeModelTwoTensor_partial g B f z hf j i k,
      nativeModelTwoTensor_partial g B f z hf k i j]
    have hΓ' := hΓ
    dsimp only [c] at hΓ'
    have hB' :
      (actualModelTensorCoefficient (actualModelCovariantTensor g B f) ![i,j,k] z+
        actualCommutator SU2Model (a z ![e i]) (actualModelTensorCoefficient f ![j,k] z))-
      (actualModelTensorCoefficient (actualModelCovariantTensor g B f) ![j,i,k] z+
        actualCommutator SU2Model (a z ![e j]) (actualModelTensorCoefficient f ![i,k] z))+
      (actualModelTensorCoefficient (actualModelCovariantTensor g B f) ![k,i,j] z+
        actualCommutator SU2Model (a z ![e k]) (actualModelTensorCoefficient f ![i,j] z)) = 0 := by
      rw [nativeModelTensorTripleCoefficient,nativeModelTensorTripleCoefficient,
        nativeModelTensorTripleCoefficient,nativeModelTensorPairCoefficient,
        nativeModelTensorPairCoefficient,nativeModelTensorPairCoefficient]
      dsimp only [e] at hB ⊢
      exact hB
    calc
      _ = ((actualModelTensorCoefficient (actualModelCovariantTensor g B f) ![i,j,k] z+
        actualCommutator SU2Model (a z ![e i]) (actualModelTensorCoefficient f ![j,k] z))-
      (actualModelTensorCoefficient (actualModelCovariantTensor g B f) ![j,i,k] z+
        actualCommutator SU2Model (a z ![e j]) (actualModelTensorCoefficient f ![i,k] z))+
      (actualModelTensorCoefficient (actualModelCovariantTensor g B f) ![k,i,j] z+
        actualCommutator SU2Model (a z ![e k]) (actualModelTensorCoefficient f ![i,j] z)))+
      (((∑ l : Fin 4, christoffel g (0 : Model 4) z l i j • actualModelTensorCoefficient f ![l,k] z)+
        (∑ l : Fin 4, christoffel g (0 : Model 4) z l i k • actualModelTensorCoefficient f ![j,l] z))-
      ((∑ l : Fin 4, christoffel g (0 : Model 4) z l j i • actualModelTensorCoefficient f ![l,k] z)+
        (∑ l : Fin 4, christoffel g (0 : Model 4) z l j k • actualModelTensorCoefficient f ![i,l] z))+
      ((∑ l : Fin 4, christoffel g (0 : Model 4) z l k i • actualModelTensorCoefficient f ![l,j] z)+
        (∑ l : Fin 4, christoffel g (0 : Model 4) z l k j • actualModelTensorCoefficient f ![i,l] z))) := by abel
      _ = 0 := by rw [hB',hΓ',add_zero]
  let L : AdjointModel →ₗ[ℝ] ℝ := b.coord out
  have hd (t v w : Fin 4) :
      fderiv ℝ (nativeModelScalarTensorCoefficient b f ![v,w] out) z (e t) = L (D t v w) :=
    nativeModelScalarTensorCoefficient_fderiv b f z hf t ![v,w] out
  have hl (t v w : Fin 4) :
      nativeModelCurvatureLowerCoefficient b B a f t v w out z = L (lower t v w) := by
    change L (B z (e t) (f z ![e v,e w])+actualCommutator SU2Model (a z ![e t]) (f z ![e v,e w])) = _
    dsimp only [lower,c]
    rw [nativeModelTensorPairCoefficient]
  rw [hd,hd,hd,hl,hl,hl]
  have h := congrArg L hvector
  simpa only [map_add,map_sub,map_zero] using h

end KnotHolonomy.ContractRevision20261020.NativeModelTensorBianchiCoordinates
