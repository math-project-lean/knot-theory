import KnotHolonomy.ContractRevision20261029.ActualAxisCoverCoefficient
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverCovariantTensor

/-!
The first diagonal of the SAME original covering covariant derivative is
an actual scalar exterior derivative on tangential axis vectors. The native
Levi-Civita correction cancels by its actual torsion symmetry and the
reference coefficient cancels by the proved metric-skew/axis identity.
Differentiability is stated explicitly: no continuous weak lift is promoted
to a smooth line connection here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle BigOperators InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open Completion ASDSectors ASDGeometry ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients
open KnotHolonomy.ContractRevision20261020.NativeModelCovariantTensor
open KnotHolonomy.ContractRevision20261020.NativeModelCovariantAlgebra
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverCovariantTensor
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverLeviCivita
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open KnotHolonomy.ContractRevision20261020.NativeCurvatureTraceBounds
open KnotHolonomy.ContractRevision20261029.ActualAxisCoverCoefficient

namespace KnotHolonomy.ContractRevision20261029.ActualAxisScalarDifferential

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

private def transposeTwo (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model n) W) :=
  T.domDomCongr (Equiv.swap (0 : Fin 2) 1)

private theorem transposeTwo_pair
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model n) W) (u v : Model n) :
    transposeTwo T ![u,v] = T ![v,u] := by
  change T (fun i => ![u,v] ((Equiv.swap (0 : Fin 2) 1) i)) = _
  congr 1
  ext i
  fin_cases i <;> simp

private def connectionTwo
    (B : Model n →L[ℝ] W →L[ℝ] W)
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model n) W) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model n) W :=
  (((continuousMultilinearCurryFin1 ℝ (Model n) W).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (B.bilinearComp (ContinuousLinearMap.id ℝ (Model n))
      (continuousMultilinearCurryFin1 ℝ (Model n) W f))).uncurryLeft

private theorem connectionTwo_pair
    (B : Model n →L[ℝ] W →L[ℝ] W)
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model n) W) (u v : Model n) :
    connectionTwo B f ![u,v] = B u (f (fun _ => v)) := by
  change B u (f (Fin.snoc 0 v)) = _
  congr 2

private theorem derivativeTwo_pair
    (D : Model n →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model n) W)
    (u v : Model n) : D.uncurryLeft ![u,v] = D u (fun _ => v) := by
  change D u (Fin.tail ![u,v]) = D u (fun _ => v)
  apply congrArg (D u)
  funext i
  fin_cases i
  rfl

private theorem modelCovariant_pair_basis (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model n) W)
    (z : Model n) (i j : Fin n) :
    actualModelCovariantTensor g B f z
        ![EuclideanSpace.basisFun (Fin n) ℝ i, EuclideanSpace.basisFun (Fin n) ℝ j] =
      fderiv ℝ f z (EuclideanSpace.basisFun (Fin n) ℝ i)
        (fun _ => EuclideanSpace.basisFun (Fin n) ℝ j) +
      B z (EuclideanSpace.basisFun (Fin n) ℝ i)
        (f z (fun _ => EuclideanSpace.basisFun (Fin n) ℝ j)) -
      f z (fun _ => nativeChartChristoffelVector g (0 : Model n) z
        (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)) := by
  have h := actualModelCovariantTensor_basis_geometric g B f z ![i,j]
  have hpair : (fun k : Fin 2 => EuclideanSpace.basisFun (Fin n) ℝ (![i,j] k)) =
      ![EuclideanSpace.basisFun (Fin n) ℝ i, EuclideanSpace.basisFun (Fin n) ℝ j] := by
    ext k; fin_cases k <;> rfl
  rw [hpair] at h
  have hupdate (a : Fin 1 → Model n) (v : Model n) :
      Function.update a 0 v = (fun _ => v) := by
    funext k
    have hk : k = (0 : Fin 1) := Subsingleton.elim _ _
    rw [hk]
    exact Function.update_self 0 v a
  simpa [Fin.sum_univ_one, hupdate] using h

private theorem modelChristoffel_symmetric (g : SmoothMetric (n := n) (Model n))
    (z u v : Model n) :
    nativeChartChristoffelVector g (0 : Model n) z u v =
      nativeChartChristoffelVector g (0 : Model n) z v u := by
  apply PiLp.ext
  intro i
  exact nativeChristoffel_contraction_symmetric g (0 : Model n) z u v i

/-- Antisymmetrizing the ACTUAL model covariant tensor cancels precisely
its genuine Levi-Civita terms, on all vectors and for the same metric. -/
theorem actualModelCovariantTensor_antisym (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model n) W)
    (z u v : Model n) :
    actualModelCovariantTensor g B f z ![u,v] -
        actualModelCovariantTensor g B f z ![v,u] =
      (fderiv ℝ f z u (fun _ => v) + B z u (f z (fun _ => v))) -
        (fderiv ℝ f z v (fun _ => u) + B z v (f z (fun _ => u))) := by
  let D := (fderiv ℝ f z).uncurryLeft + connectionTwo (B z) (f z)
  have hm : actualModelCovariantTensor g B f z - transposeTwo (actualModelCovariantTensor g B f z) =
      D - transposeTwo D := by
    apply actualModelTensor_ext_basis
    intro index
    have hi : (fun k : Fin 2 => EuclideanSpace.basisFun (Fin n) ℝ (index k)) =
        ![EuclideanSpace.basisFun (Fin n) ℝ (index 0),
          EuclideanSpace.basisFun (Fin n) ℝ (index 1)] := by
      ext k; fin_cases k <;> rfl
    rw [hi]
    change actualModelCovariantTensor g B f z
        ![EuclideanSpace.basisFun (Fin n) ℝ (index 0),
          EuclideanSpace.basisFun (Fin n) ℝ (index 1)] -
      transposeTwo (actualModelCovariantTensor g B f z)
        ![EuclideanSpace.basisFun (Fin n) ℝ (index 0),
          EuclideanSpace.basisFun (Fin n) ℝ (index 1)] =
      D ![EuclideanSpace.basisFun (Fin n) ℝ (index 0),
          EuclideanSpace.basisFun (Fin n) ℝ (index 1)] -
      transposeTwo D ![EuclideanSpace.basisFun (Fin n) ℝ (index 0),
          EuclideanSpace.basisFun (Fin n) ℝ (index 1)]
    rw [transposeTwo_pair (actualModelCovariantTensor g B f z), transposeTwo_pair D]
    rw [modelCovariant_pair_basis g B f z (index 0) (index 1),
      modelCovariant_pair_basis g B f z (index 1) (index 0),
      modelChristoffel_symmetric g z (EuclideanSpace.basisFun (Fin n) ℝ (index 0))
        (EuclideanSpace.basisFun (Fin n) ℝ (index 1))]
    simp only [D, ContinuousMultilinearMap.add_apply, derivativeTwo_pair, connectionTwo_pair]
    abel
  have hv := congrArg (fun T => T ![u,v]) hm
  change actualModelCovariantTensor g B f z ![u,v] -
    transposeTwo (actualModelCovariantTensor g B f z) ![u,v] =
    D ![u,v] - transposeTwo D ![u,v] at hv
  rw [transposeTwo_pair (actualModelCovariantTensor g B f z), transposeTwo_pair D] at hv
  simpa only [D, ContinuousMultilinearMap.add_apply, derivativeTwo_pair,
    connectionTwo_pair] using hv

/-- Literal first-diagonal imaginary part, as an actual continuous linear map. -/
def firstImaginary : AdjointModel →L[ℝ] ℝ := innerSL ℝ originalCartan

theorem firstImaginary_apply (T : AdjointModel) :
    firstImaginary T = (modelMatrix T 0 0).im := by
  change inner ℝ originalCartan T = _
  rw [real_inner_comm, originalCartan_inner_first]

def scalarCovectorMap :
    (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model n) AdjointModel) →L[ℝ]
      (Model n →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.compL ℝ (Model n) AdjointModel ℝ) firstImaginary).comp
    (continuousMultilinearCurryFin1 ℝ (Model n) AdjointModel).toContinuousLinearEquiv.toContinuousLinearMap

/-- The SAME actual scalar one-form, with no integration or choice of primitive. -/
def scalarCoverOneForm
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model n) AdjointModel) :
    Model n → Model n →L[ℝ] ℝ := fun z => scalarCovectorMap (f z)

theorem scalarCoverOneForm_apply
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model n) AdjointModel)
    (z v : Model n) :
    scalarCoverOneForm f z v = (modelMatrix (f z (fun _ => v)) 0 0).im := by
  change firstImaginary (f z (Fin.snoc 0 v)) = _
  rw [firstImaginary_apply]
  congr 3

/-- The derivative here is the actual Frechet derivative of that literal
scalar coefficient. A differentiability hypothesis is retained explicitly. -/
theorem scalarCoverOneForm_fderiv
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model n) AdjointModel)
    (z : Model n) (hf : DifferentiableAt ℝ f z) (u v : Model n) :
    fderiv ℝ (scalarCoverOneForm f) z u v =
      firstImaginary (fderiv ℝ f z u (fun _ => v)) := by
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model n) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup'
  letI : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model n) AdjointModel) :=
    ContinuousMultilinearMap.normedSpace'
  letI : NormedAddCommGroup (Model n →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Model n →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  have hcomp : HasFDerivAt (scalarCoverOneForm f)
      ((scalarCovectorMap (n := n)).comp (fderiv ℝ f z)) z := by
    apply HasFDerivAt.comp (𝕜 := ℝ) (E := Model n)
      (F := ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model n) AdjointModel)
      (G := Model n →L[ℝ] ℝ) (f := f) (f' := fderiv ℝ f z) z
      (g := fun a => scalarCovectorMap (n := n) a)
      (g' := scalarCovectorMap (n := n))
    · exact (scalarCovectorMap (n := n)).hasFDerivAt
    · exact hf.hasFDerivAt
  have hderiv : fderiv ℝ (scalarCoverOneForm f) z =
      (scalarCovectorMap (n := n)).comp (fderiv ℝ f z) := hcomp.fderiv
  rw [hderiv]
  change firstImaginary (fderiv ℝ f z u (Fin.snoc 0 v)) = _
  congr 2

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- For the SAME original lift, the first-diagonal antisymmetric native
cover derivative equals an actual scalar exterior derivative at the axis. -/
theorem originalReferenceCover_axis_scalar_differential
    (h0 : 0 < omega) (hhalf : omega < 1/2) (s : Surface d)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (z : Model 4) (hz : z ∈ uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hf : DifferentiableAt ℝ f z) (u v : Model 4)
    (hu : (S.atlas.charts s).isotropy 1 (f z (fun _ => u)) = f z (fun _ => u))
    (hv : (S.atlas.charts s).isotropy 1 (f z (fun _ => v)) = f z (fun _ => v)) :
    firstImaginary (actualReferenceCoverCovariantTensor S hS s f z ![u,v] -
      actualReferenceCoverCovariantTensor S hS s f z ![v,u]) =
      fderiv ℝ (scalarCoverOneForm f) z u v - fderiv ℝ (scalarCoverOneForm f) z v u := by
  have hBu := referenceCoverCoefficient_first_fixed_zero S hS h0 hhalf s z hz v _ hu
  have hBv := referenceCoverCoefficient_first_fixed_zero S hS h0 hhalf s z hz u _ hv
  have hBu0 : firstImaginary
      (referenceCoverCoefficients S hS s z v (f z (fun _ => u))) = 0 := by
    rw [firstImaginary_apply, hBu, Complex.zero_im]
  have hBv0 : firstImaginary
      (referenceCoverCoefficients S hS s z u (f z (fun _ => v))) = 0 := by
    rw [firstImaginary_apply, hBv, Complex.zero_im]
  change firstImaginary (actualModelCovariantTensor _ _ f z ![u,v] -
    actualModelCovariantTensor _ _ f z ![v,u]) = _
  rw [actualModelCovariantTensor_antisym]
  simp only [map_sub, map_add, hBu0, hBv0, add_zero,
    scalarCoverOneForm_fderiv f z hf u v, scalarCoverOneForm_fderiv f z hf v u]

#print axioms actualModelCovariantTensor_antisym
#print axioms scalarCoverOneForm_fderiv
#print axioms originalReferenceCover_axis_scalar_differential
end KnotHolonomy.ContractRevision20261029.ActualAxisScalarDifferential
end
