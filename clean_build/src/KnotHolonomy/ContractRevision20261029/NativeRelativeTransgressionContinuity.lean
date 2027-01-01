import KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionPathNormalization
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-!
Continuity of the SAME native trace three-form in a fixed actual tangent
and adjoint fiber.  In its curvature expression it uses only a, F and Fref,
not a separately continuous first-jet representative.  These finite-fiber
lemmas are intended for the original continuous full-cover representatives.
Their original-chart identification and the global weak Stokes conclusion
are not assumed or asserted here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Function
open scoped Topology BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.NativeRelativeTransgressionContinuity
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeCurvatureTraceBounds
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionThreeForm
open KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionPathNormalization

universe u v
variable (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [CompleteSpace V]
    {T : Type v} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

local instance oneTensor_finiteDimensional : FiniteDimensional ℝ
    (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => T) (AdjointFiber V)) :=
  FiniteDimensional.of_injective
    (ContinuousMultilinearMap.toMultilinearMapLinear :
      (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => T) (AdjointFiber V)) →ₗ[ℝ]
        MultilinearMap ℝ (fun _ : Fin 1 => T) (AdjointFiber V))
    ContinuousMultilinearMap.toMultilinearMap_injective

private def twoFormForget :
    (T [⋀^Fin 2]→L[ℝ] AdjointFiber V) →ₗ[ℝ]
      MultilinearMap ℝ (fun _ : Fin 2 => T) (AdjointFiber V) where
  toFun B := B.toContinuousMultilinearMap.toMultilinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

local instance twoForm_finiteDimensional :
    FiniteDimensional ℝ (T [⋀^Fin 2]→L[ℝ] AdjointFiber V) :=
  FiniteDimensional.of_injective (twoFormForget V (T := T)) (by
    intro B C h
    apply ContinuousAlternatingMap.ext
    intro w
    exact congrArg (fun f : MultilinearMap ℝ (fun _ : Fin 2 => T) (AdjointFiber V) => f w) h)

theorem traceOneTwoWedge_add_left
    (a b : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => T) (AdjointFiber V))
    (B : T [⋀^Fin 2]→L[ℝ] AdjointFiber V) :
    traceOneTwoWedge V (a + b) B = traceOneTwoWedge V a B + traceOneTwoWedge V b B := by
  ext w
  simp only [traceOneTwoWedge_apply, ContinuousMultilinearMap.add_apply,
    ContinuousAlternatingMap.add_apply, realTraceProduct_eq, inner_add_left]
  ring

theorem traceOneTwoWedge_smul_left
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => T) (AdjointFiber V))
    (B : T [⋀^Fin 2]→L[ℝ] AdjointFiber V) (t : ℝ) :
    traceOneTwoWedge V (t • a) B = t • traceOneTwoWedge V a B := by
  ext w
  simp only [traceOneTwoWedge_apply, ContinuousMultilinearMap.smul_apply,
    ContinuousAlternatingMap.smul_apply, realTraceProduct_eq, real_inner_smul_left, smul_eq_mul]
  ring

private def traceOneTwoLinearRight
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => T) (AdjointFiber V)) :
    (T [⋀^Fin 2]→L[ℝ] AdjointFiber V) →ₗ[ℝ] (T [⋀^Fin 3]→L[ℝ] ℝ) where
  toFun := traceOneTwoWedge V a
  map_add' := traceOneTwoWedge_add V a
  map_smul' t B := traceOneTwoWedge_smul V a B t

/-- A bundled continuous bilinear operator for exactly the original trace
wedge. Finite-dimensionality is used for continuity, not to alter values. -/
def traceOneTwoBilinear :
    (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => T) (AdjointFiber V)) →L[ℝ]
      (T [⋀^Fin 2]→L[ℝ] AdjointFiber V) →L[ℝ] (T [⋀^Fin 3]→L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => (traceOneTwoLinearRight V a).toContinuousLinearMap
      map_add' := by
        intro a b
        apply ContinuousLinearMap.ext
        intro B
        exact traceOneTwoWedge_add_left V a b B
      map_smul' := by
        intro t a
        apply ContinuousLinearMap.ext
        intro B
        exact traceOneTwoWedge_smul_left V a B t }

theorem traceOneTwoBilinear_apply
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => T) (AdjointFiber V))
    (B : T [⋀^Fin 2]→L[ℝ] AdjointFiber V) :
    traceOneTwoBilinear V a B = traceOneTwoWedge V a B := rfl

theorem traceOneTwoWedge_continuous :
    Continuous (fun p :
      (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => T) (AdjointFiber V)) ×
        (T [⋀^Fin 2]→L[ℝ] AdjointFiber V) => traceOneTwoWedge V p.1 p.2) := by
  have h : Continuous (fun p :
      (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => T) (AdjointFiber V)) ×
        (T [⋀^Fin 2]→L[ℝ] AdjointFiber V) => traceOneTwoBilinear V p.1 p.2) := by
    exact ContinuousLinearMap.continuous₂ (𝕜 := ℝ)
      (E := ContinuousMultilinearMap ℝ (fun _ : Fin 1 => T) (AdjointFiber V))
      (F := T [⋀^Fin 2]→L[ℝ] AdjointFiber V)
      (G := T [⋀^Fin 3]→L[ℝ] ℝ) (traceOneTwoBilinear V)
  simpa only [traceOneTwoBilinear_apply] using h

theorem connectionLinear_continuous :
    Continuous (connectionLinear V (T := T)) := by
  have heq : connectionLinear V (T := T) =
      (continuousMultilinearCurryFin1 ℝ T (AdjointFiber V) :
        (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => T) (AdjointFiber V)) →
          T →L[ℝ] AdjointFiber V) := by
    funext a
    apply ContinuousLinearMap.ext
    intro X
    rw [connectionLinear_apply, continuousMultilinearCurryFin1_apply]
    congr 1
    ext i
    fin_cases i
    rfl
  rw [heq]
  exact (continuousMultilinearCurryFin1 ℝ T (AdjointFiber V)).continuous

/-- The exact native commutator two-form depends continuously on the
original one-tensor in the fixed original fiber. -/
theorem connectionCommutator_continuous :
    Continuous (connectionCommutator V (T := T)) := by
  have hmap : Continuous
      (ContinuousAlternatingMap.compContinuousLinearMapCLM :
        (T →L[ℝ] AdjointFiber V) →
          (AdjointFiber V [⋀^Fin 2]→L[ℝ] AdjointFiber V) →L[ℝ]
            (T [⋀^Fin 2]→L[ℝ] AdjointFiber V)) :=
    ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM
  have h : Continuous (fun b : T →L[ℝ] AdjointFiber V =>
      (commutatorAlternating V).compContinuousLinearMap b) := by
    simpa only [Function.comp_def,
      ContinuousAlternatingMap.compContinuousLinearMapCLM_apply] using
      (continuous_eval_const (commutatorAlternating V)).comp hmap
  exact h.comp (connectionLinear_continuous V)

/-- The same relative three-form in its total-curvature expression. -/
def curvatureRelativeThreeForm
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => T) (AdjointFiber V))
    (F Fref : T [⋀^Fin 2]→L[ℝ] AdjointFiber V) : T [⋀^Fin 3]→L[ℝ] ℝ :=
  traceOneTwoWedge V a (F + Fref) -
    (1 / 3 : ℝ) • traceOneTwoWedge V a (connectionCommutator V a)

/-- Actual C0 of a, F, Fref in a fixed full-cover trivialization suffices
for C0 of the genuine relative three-form; no C0 hypothesis on Da occurs. -/
theorem curvatureRelativeThreeForm_continuous
    {X : Type*} [TopologicalSpace X]
    (a : X → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => T) (AdjointFiber V))
    (F Fref : X → T [⋀^Fin 2]→L[ℝ] AdjointFiber V)
    (ha : Continuous a) (hF : Continuous F) (hFref : Continuous Fref) :
    Continuous (fun x => curvatureRelativeThreeForm V (a x) (F x) (Fref x)) := by
  exact ((traceOneTwoWedge_continuous V).comp (ha.prodMk (hF.add hFref))).sub
    (((traceOneTwoWedge_continuous V).comp
      (ha.prodMk ((connectionCommutator_continuous V).comp ha))).const_smul (1 / 3 : ℝ))

#print axioms traceOneTwoWedge_continuous
#print axioms connectionCommutator_continuous
#print axioms curvatureRelativeThreeForm_continuous
end KnotHolonomy.ContractRevision20261029.NativeRelativeTransgressionContinuity
end
