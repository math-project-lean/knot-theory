import KnotHolonomy.ContractRevision20261020.NativeModelCurvaturePolynomial
import Mathlib.Tactic.Abel

/-! The ordinary weak partials of the same adjacent tensor pair have
the curvature curl. This algebra does not apply a pointwise derivative
to a weak tensor. The genuine symmetric Christoffel terms cancel. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ModelWeakCurlAlgebra

open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeModelCovariantPartials
open KnotHolonomy.ContractRevision20261020.NativeModelCurvaturePolynomial
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction

theorem actualModelPartialCoefficient_antisym
    {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (a : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model n) W)
    (da : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model n) W)
    (z : Model n) (i j : Fin n) :
    actualModelPartialCoefficient g B a da i (fun _ => j) z -
      actualModelPartialCoefficient g B a da j (fun _ => i) z =
      da z ![EuclideanSpace.basisFun (Fin n) ℝ i, EuclideanSpace.basisFun (Fin n) ℝ j] -
        da z ![EuclideanSpace.basisFun (Fin n) ℝ j, EuclideanSpace.basisFun (Fin n) ℝ i] -
        B z (EuclideanSpace.basisFun (Fin n) ℝ i)
          (a z (fun _ => EuclideanSpace.basisFun (Fin n) ℝ j)) +
        B z (EuclideanSpace.basisFun (Fin n) ℝ j)
          (a z (fun _ => EuclideanSpace.basisFun (Fin n) ℝ i)) := by
  have hcons (i j : Fin n) :
      (fun k : Fin 2 => EuclideanSpace.basisFun (Fin n) ℝ
        ((Fin.cons i (fun _ : Fin 1 => j) : Fin 2 → Fin n) k)) =
        ![EuclideanSpace.basisFun (Fin n) ℝ i, EuclideanSpace.basisFun (Fin n) ℝ j] := by
    ext k
    fin_cases k <;> rfl
  have hupdate (j l : Fin n) :
      Function.update (fun _ : Fin 1 => j) 0 l = (fun _ : Fin 1 => l) := by
    ext k
    have hk : k = (0 : Fin 1) := Subsingleton.elim _ _
    subst k
    simp
  simp only [actualModelPartialCoefficient, actualModelTensorCoefficient,
    Fin.sum_univ_one, hcons, hupdate]
  simp_rw [christoffel_symmetric g (0 : Model n) z _ j i]
  abel

/-- The same tensor polynomial supplies the ordinary weak curl after
subtracting its actual reference, bracket, and reference-connection terms.
No differentiability of `a` is assumed or inferred. -/
theorem nativeModelWeakCurvature_partialCurl
    (g : SmoothMetric (n := 4) (Model 4))
    (B : Model 4 → Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel)
    (a : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (da Fref : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z : Model 4) (i j : Fin 4) :
    actualModelPartialCoefficient g B a da i (fun _ => j) z -
      actualModelPartialCoefficient g B a da j (fun _ => i) z =
      nativeModelWeakCurvature a da Fref z
          ![EuclideanSpace.basisFun (Fin 4) ℝ i, EuclideanSpace.basisFun (Fin 4) ℝ j] -
        Fref z ![EuclideanSpace.basisFun (Fin 4) ℝ i, EuclideanSpace.basisFun (Fin 4) ℝ j] -
        actualCommutator SU2Model
          (a z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ i))
          (a z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ j)) -
        B z (EuclideanSpace.basisFun (Fin 4) ℝ i)
          (a z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ j)) +
        B z (EuclideanSpace.basisFun (Fin 4) ℝ j)
          (a z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  rw [actualModelPartialCoefficient_antisym, nativeModelWeakCurvature_apply]
  have hswap (u v : Model 4) :
      (![u,v] ∘ Equiv.swap (0 : Fin 2) 1) = ![v,u] := by
    ext k
    fin_cases k <;> simp
  simp only [hswap, Matrix.cons_val_zero, Matrix.cons_val_one]
  abel

#print axioms actualModelPartialCoefficient_antisym
#print axioms nativeModelWeakCurvature_partialCurl

end KnotHolonomy.ContractRevision20261029.ModelWeakCurlAlgebra
end
