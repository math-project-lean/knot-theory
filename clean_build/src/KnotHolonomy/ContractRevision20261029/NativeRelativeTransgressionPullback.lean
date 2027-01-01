import KnotHolonomy.ContractRevision20261029.NativeRelativeTransgressionContinuity

/-!
Naturality of the same native relative three-form under the actual real
adjoint isometry and tangent pullback. The only algebraic compatibility
used for its cubic term is preservation of the original commutator.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Function
open scoped Topology InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.NativeRelativeTransgressionPullback
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeCurvatureTraceBounds
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionThreeForm
open KnotHolonomy.ContractRevision20261029.NativeRelativeTransgressionContinuity

universe u v w x
variable (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]
  (W : Type v) [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [CompleteSpace W]
  {T : Type w} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {U : Type x} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]

theorem realTraceProduct_isometry
    (I : AdjointFiber V ≃ₗᵢ[ℝ] AdjointFiber W) (A B : AdjointFiber V) :
    realTraceProduct W (I A) (I B) = realTraceProduct V A B := by
  simp only [realTraceProduct_eq, I.inner_map_map]

theorem traceOneTwoWedge_pullback
    (I : AdjointFiber V ≃ₗᵢ[ℝ] AdjointFiber W) (L : U →L[ℝ] T)
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => T) (AdjointFiber V))
    (a' : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => U) (AdjointFiber W))
    (F : T [⋀^Fin 2]→L[ℝ] AdjointFiber V)
    (F' : U [⋀^Fin 2]→L[ℝ] AdjointFiber W)
    (ha : ∀ X, a' ![X] = I (a ![L X]))
    (hF : ∀ X Y, F' ![X,Y] = I (F ![L X,L Y])) (w : Fin 3 → U) :
    traceOneTwoWedge W a' F' w = traceOneTwoWedge V a F (fun i => L (w i)) := by
  simp only [traceOneTwoWedge_apply, ha, hF, realTraceProduct_isometry]

/-- The full normalized relative three-form transports under exactly the
same tangent map and adjoint isometry, including its cubic term. -/
theorem curvatureRelativeThreeForm_pullback
    (I : AdjointFiber V ≃ₗᵢ[ℝ] AdjointFiber W) (L : U →L[ℝ] T)
    (hcomm : ∀ A B, I (actualCommutator V A B) = actualCommutator W (I A) (I B))
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => T) (AdjointFiber V))
    (a' : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => U) (AdjointFiber W))
    (F Fref : T [⋀^Fin 2]→L[ℝ] AdjointFiber V)
    (F' Fref' : U [⋀^Fin 2]→L[ℝ] AdjointFiber W)
    (ha : ∀ X, a' ![X] = I (a ![L X]))
    (hF : ∀ X Y, F' ![X,Y] = I (F ![L X,L Y]))
    (hR : ∀ X Y, Fref' ![X,Y] = I (Fref ![L X,L Y])) (w : Fin 3 → U) :
    curvatureRelativeThreeForm W a' F' Fref' w =
      curvatureRelativeThreeForm V a F Fref (fun i => L (w i)) := by
  have hsum (X Y : U) : (F' + Fref') ![X,Y] = I ((F + Fref) ![L X,L Y]) := by
    simp only [ContinuousAlternatingMap.add_apply, hF, hR, map_add]
  have hQ (X Y : U) : connectionCommutator W a' ![X,Y] =
      I (connectionCommutator V a ![L X,L Y]) := by
    simp only [connectionCommutator_apply, ha, hcomm]
  simp only [curvatureRelativeThreeForm, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [traceOneTwoWedge_pullback V W I L a a' (F + Fref) (F' + Fref') ha hsum,
    traceOneTwoWedge_pullback V W I L a a' (connectionCommutator V a)
      (connectionCommutator W a') ha hQ]

#print axioms realTraceProduct_isometry
#print axioms curvatureRelativeThreeForm_pullback
end KnotHolonomy.ContractRevision20261029.NativeRelativeTransgressionPullback
end
