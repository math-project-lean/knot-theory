import TensorColour
import TensorSlots
import DiracData036

noncomputable section

set_option autoImplicit false
set_option Elab.async false

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets

section TensorRead

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def tensorRead (e : E ≃ₗᵢ[ℝ] RGB) : NativeOrdered 4 1 E →L[ℝ] Plane →L[ℝ] RGB :=
  (ContinuousLinearMap.compL ℝ Plane E RGB e.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (continuousMultilinearCurryFin1 ℝ Plane E).toContinuousLinearEquiv.toContinuousLinearMap

theorem tensorRead_apply (e : E ≃ₗᵢ[ℝ] RGB) (T : NativeOrdered 4 1 E) (v : Plane) :
    tensorRead e T v = e (T (fun _ => v)) := by
  change e (continuousMultilinearCurryFin1 ℝ Plane E T v) = _
  rw [continuousMultilinearCurryFin1_apply]
  apply congrArg (fun s : Fin 1 → Plane => e (T s))
  funext j
  fin_cases j
  rfl

theorem tensorRead_derivative (e : E ≃ₗᵢ[ℝ] RGB) (T : Plane → NativeOrdered 4 1 E)
    (z : Plane) (h : DifferentiableAt ℝ T z) (j : Fin 4) (v : Plane) :
    tensorRead e (takeSlot (orderedDerivativeTensor T z) j) v =
      fderiv ℝ (fun y => tensorRead e (T y)) z (unit j) v := by
  have hd : fderiv ℝ (fun y => tensorRead e (T y)) z =
      (tensorRead e).comp (fderiv ℝ T z) :=
    ((tensorRead e).hasFDerivAt.comp z h.hasFDerivAt).fderiv
  have hHead : (Fin.cons (unit j) (fun _ : Fin 1 => v) : Fin 2 → Plane) 0 = unit j := rfl
  rw [tensorRead_apply, takeSlot_apply, orderedDerivativeTensor_apply, hHead, Fin.tail_cons, hd]
  exact (tensorRead_apply e (fderiv ℝ T z (unit j)) v).symm

end TensorRead

theorem tangentConnectionTensor_one {M : Type*} [TopologicalSpace M] {A : NativeAtlasData M}
    [T2Space M] {V : A.Chart → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] (C : LocalConnectionCoefficients A V)
    (i : A.Chart) (z : A.Model) (T : NativeOrdered A.dimension 1 (V i)) (u v : A.Model) :
    tangentConnectionTensor C i z T ![u, v] = T (fun _ => C.christoffel i z u v) := by
  rw [tangentConnectionTensor_slotSum, Fin.sum_univ_one]
  change T (Function.update (Fin.tail (![u, v] : Fin 2 → A.Model)) 0
      (C.christoffel i z u v)) = T (fun _ => C.christoffel i z u v)
  apply congrArg (fun s : Fin 1 → A.Model => T s)
  funext k
  fin_cases k
  exact Function.update_self _ _ _

#print axioms tensorRead
#print axioms tensorRead_apply
#print axioms tensorRead_derivative
#print axioms tangentConnectionTensor_one

end Knot036.Chart
