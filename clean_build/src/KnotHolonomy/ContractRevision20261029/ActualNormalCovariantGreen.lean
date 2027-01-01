import KnotHolonomy.ContractRevision20261029.ActualNormalRankTwoGreen

/-! The rank-two Green flux uses precisely the actual normal reference
covariant tensor. Original geometric compatibility supplies the skew law;
only the smooth comparison fields are differentiated. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualNormalCovariantGreen
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeModelCovariantTensor NativeNormalCoverLeviCivita
open NativeCoverCoefficientCurvature NativeNormalCoverCovariantTensor
open KnotHolonomy.ContractRevision20261029.ActualNormalOneFormJetExpansion
open KnotHolonomy.ContractRevision20261029.ActualNormalRankTwoGreen

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup

local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

def oneCoefficient
    (u : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) W)
    (b : Fin 4) (z : Model 4) : W := u z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b)

def twoCoefficient
    (v : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) W)
    (c d : Fin 4) (z : Model 4) : W :=
  v z ![EuclideanSpace.basisFun (Fin 4) ℝ c,EuclideanSpace.basisFun (Fin 4) ℝ d]

theorem tensor_evaluation_fderiv {p : ℕ}
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) W)
    (z : Model 4) (hT : DifferentiableAt ℝ T z) (e : Fin p → Model 4) (w : Model 4) :
    fderiv ℝ (fun y => T y e) z w = fderiv ℝ T z w e := by
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin p => Model 4) W e
  have h := (ev.hasFDerivAt.comp z hT.hasFDerivAt).fderiv
  exact congrArg (fun L => L w) h

theorem oneCoefficient_covariantDerivative
    (g : SmoothMetric (n := 4) (Model 4))
    (B : Model 4 → Model 4 →L[ℝ] W →L[ℝ] W)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) W)
    (z : Model 4) (hT : DifferentiableAt ℝ T z) (a b : Fin 4) :
    modelOneDerivative g B (oneCoefficient T) a b z =
      actualModelCovariantCoefficient g B T z ![a,b] := by
  have hc : fderiv ℝ (oneCoefficient T b) z (EuclideanSpace.basisFun (Fin 4) ℝ a) =
      fderiv ℝ T z (EuclideanSpace.basisFun (Fin 4) ℝ a)
        (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b) :=
    tensor_evaluation_fderiv T z hT _ _
  rw [actualModelCovariantCoefficient_oneForm]
  simp only [modelOneDerivative,hc,oneCoefficient,actualOneFormCoordinateRemainder]
  abel

theorem actualModelCovariantCoefficient_twoForm
    (g : SmoothMetric (n := 4) (Model 4))
    (B : Model 4 → Model 4 →L[ℝ] W →L[ℝ] W)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) W)
    (z : Model 4) (a c d : Fin 4) :
    actualModelCovariantCoefficient g B T z ![a,c,d] =
      fderiv ℝ T z (EuclideanSpace.basisFun (Fin 4) ℝ a)
        ![EuclideanSpace.basisFun (Fin 4) ℝ c,EuclideanSpace.basisFun (Fin 4) ℝ d] +
      B z (EuclideanSpace.basisFun (Fin 4) ℝ a) (twoCoefficient T c d z) -
        (∑ e : Fin 4, christoffel g (0 : Model 4) z e a c • twoCoefficient T e d z) -
          ∑ e : Fin 4, christoffel g (0 : Model 4) z e a d • twoCoefficient T c e z := by
  have htail : (fun j : Fin 2 => ![a,c,d] j.succ) = ![c,d] := by
    funext j
    fin_cases j <;> rfl
  have heval : (fun j : Fin 2 => EuclideanSpace.basisFun (Fin 4) ℝ (![c,d] j)) =
      ![EuclideanSpace.basisFun (Fin 4) ℝ c,EuclideanSpace.basisFun (Fin 4) ℝ d] := by
    funext j
    fin_cases j <;> rfl
  have ht (j : Fin 2) : ![a,c,d] j.succ = ![c,d] j := congrFun htail j
  have hup0 (e : Fin 4) : Function.update ![c,d] 0 e = ![e,d] := by
    funext j
    fin_cases j <;> simp
  have hup1 (e : Fin 4) : Function.update ![c,d] 1 e = ![c,e] := by
    funext j
    fin_cases j <;> simp
  have hev (e f : Fin 4) : (fun j : Fin 2 => EuclideanSpace.basisFun (Fin 4) ℝ (![e,f] j)) =
      ![EuclideanSpace.basisFun (Fin 4) ℝ e,EuclideanSpace.basisFun (Fin 4) ℝ f] := by
    funext j
    fin_cases j <;> rfl
  simp only [actualModelCovariantCoefficient,Matrix.cons_val_zero,htail,
    ht,heval,Fin.sum_univ_two,Matrix.cons_val_one,Matrix.cons_val_two,hup0,hup1,hev,twoCoefficient]
  abel

theorem twoCoefficient_covariantDerivative
    (g : SmoothMetric (n := 4) (Model 4))
    (B : Model 4 → Model 4 →L[ℝ] W →L[ℝ] W)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) W)
    (z : Model 4) (hT : DifferentiableAt ℝ T z) (a c d : Fin 4) :
    modelTwoDerivative g B (twoCoefficient T) a c d z =
      actualModelCovariantCoefficient g B T z ![a,c,d] := by
  have hc : fderiv ℝ (twoCoefficient T c d) z (EuclideanSpace.basisFun (Fin 4) ℝ a) =
      fderiv ℝ T z (EuclideanSpace.basisFun (Fin 4) ℝ a)
        ![EuclideanSpace.basisFun (Fin 4) ℝ c,EuclideanSpace.basisFun (Fin 4) ℝ d] :=
    tensor_evaluation_fderiv T z hT _ _
  rw [actualModelCovariantCoefficient_twoForm]
  simp only [modelTwoDerivative,hc,twoCoefficient]

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions) (s : Completion.Surface disk)

/-- Actual geometric caller. The original CoverConnectionCondition
discharges metric compatibility internally on the whole original cover. -/
theorem actualNormalCovariantGreen_pointwise
    (U : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z : Model 4) (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hU : DifferentiableAt ℝ U z) (hT : DifferentiableAt ℝ T z) :
    let g := actualAtlasCoverSmoothMetric S hS s
    (∑ i : Fin 4, fderiv ℝ (modelRaisedFlux g
      (modelRankTwoContraction g (oneCoefficient U) (twoCoefficient T)) i) z
      (EuclideanSpace.basisFun (Fin 4) ℝ i)) =
    modelVolumeDensity g z * ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
      (modelInverseMetric g z a c * modelInverseMetric g z b d) *
        (inner ℝ (actualReferenceCoverCovariantTensor S hS s U z
          ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b])
          (twoCoefficient T c d z) +
        inner ℝ (oneCoefficient U b z) (actualReferenceCoverCovariantTensor S hS s T z
          ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ c,
            EuclideanSpace.basisFun (Fin 4) ℝ d])) := by
  let g := actualAtlasCoverSmoothMetric S hS s
  let B := referenceCoverCoefficients S hS s
  have hu (b : Fin 4) : DifferentiableAt ℝ (oneCoefficient U b) z := by
    change DifferentiableAt ℝ (fun y => U y (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b)) z
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Model 4) AdjointModel
      (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b)).hasFDerivAt.comp z hU.hasFDerivAt).differentiableAt
  have ht (c d : Fin 4) : DifferentiableAt ℝ (twoCoefficient T c d) z := by
    change DifferentiableAt ℝ (fun y => T y
      ![EuclideanSpace.basisFun (Fin 4) ℝ c,EuclideanSpace.basisFun (Fin 4) ℝ d]) z
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Model 4) AdjointModel
      ![EuclideanSpace.basisFun (Fin 4) ℝ c,EuclideanSpace.basisFun (Fin 4) ℝ d]).hasFDerivAt.comp z
        hT.hasFDerivAt).differentiableAt
  have hb (x y : AdjointModel) (w : Model 4) :
      inner ℝ (B z w x) y + inner ℝ x (B z w y) = 0 :=
    (referenceCoverCoefficients_condition S hS s).2.1 z hz w x y
  have h := modelRankTwoGreen_pointwise g B (oneCoefficient U) (twoCoefficient T) z hu ht hb
  simp_rw [oneCoefficient_covariantDerivative g B U z hU,
    twoCoefficient_covariantDerivative g B T z hT] at h
  have h1 (a b : Fin 4) : actualReferenceCoverCovariantTensor S hS s U z
      ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b] =
      actualModelCovariantCoefficient g B U z ![a,b] := by
    convert actualModelCovariantTensor_basis g B U z ![a,b] using 1
    congr 1
    funext j
    fin_cases j <;> rfl
  have h2 (a c d : Fin 4) : actualReferenceCoverCovariantTensor S hS s T z
      ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ c,
        EuclideanSpace.basisFun (Fin 4) ℝ d] =
      actualModelCovariantCoefficient g B T z ![a,c,d] := by
    convert actualModelCovariantTensor_basis g B T z ![a,c,d] using 1
    congr 1
    funext j
    fin_cases j <;> rfl
  simpa only [h1,h2] using h

#print axioms oneCoefficient_covariantDerivative
#print axioms twoCoefficient_covariantDerivative
#print axioms actualNormalCovariantGreen_pointwise
end KnotHolonomy.ContractRevision20261029.ActualNormalCovariantGreen
end
