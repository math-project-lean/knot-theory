import KnotHolonomy.FullContracts20261013.ASDClosedGraph
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! Construct the actual alternating weak curvature from the same physical
connection difference, weak first derivative, and native reference curvature.
The commutator remains in the original traceless skew-adjoint endomorphism fiber. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.FullContracts20261013 ASDAdjoint

universe u v
variable (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]

theorem adjointFiber_skew (A : AdjointFiber V) :
    (AdjointFiber.toEnd V A).adjoint = -(AdjointFiber.toEnd V A) := by
  exact (skewAdjoint.mem_iff).mp A.property.1

/-- The actual endomorphism commutator, with both defining fiber conditions proved. -/
def actualCommutator (A B : AdjointFiber V) : AdjointFiber V :=
  ⟨(AdjointFiber.toEnd V A).comp (AdjointFiber.toEnd V B) -
      (AdjointFiber.toEnd V B).comp (AdjointFiber.toEnd V A), by
    constructor
    · apply (skewAdjoint.mem_iff).mpr
      change ((AdjointFiber.toEnd V A).comp (AdjointFiber.toEnd V B) -
        (AdjointFiber.toEnd V B).comp (AdjointFiber.toEnd V A)).adjoint = _
      rw [map_sub, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        adjointFiber_skew, adjointFiber_skew]
      ext x
      simp
    · change LinearMap.trace ℂ V
        ((AdjointFiber.toEnd V A).toLinearMap.comp (AdjointFiber.toEnd V B).toLinearMap -
          (AdjointFiber.toEnd V B).toLinearMap.comp (AdjointFiber.toEnd V A).toLinearMap) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr (LinearMap.trace_comp_comm'
        (AdjointFiber.toEnd V A).toLinearMap
        (AdjointFiber.toEnd V B).toLinearMap).symm⟩

theorem actualCommutator_apply (A B : AdjointFiber V) (x : V) :
    AdjointFiber.toEnd V (actualCommutator V A B) x =
      AdjointFiber.toEnd V A (AdjointFiber.toEnd V B x) -
        AdjointFiber.toEnd V B (AdjointFiber.toEnd V A x) := rfl

theorem actualCommutator_self (A : AdjointFiber V) : actualCommutator V A A = 0 := by
  apply Subtype.ext
  exact sub_self _

def commutatorLinear (A : AdjointFiber V) : AdjointFiber V →ₗ[ℝ] AdjointFiber V where
  toFun := actualCommutator V A
  map_add' B C := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    simp [actualCommutator, AdjointFiber.toEnd, ContinuousLinearMap.comp_apply, map_add]
    abel
  map_smul' r B := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    simp [actualCommutator, AdjointFiber.toEnd, ContinuousLinearMap.comp_apply,
      LinearMapClass.map_smul_of_tower, smul_sub]

def commutatorBilinear : AdjointFiber V →ₗ[ℝ] AdjointFiber V →ₗ[ℝ] AdjointFiber V where
  toFun := commutatorLinear V
  map_add' A B := by
    apply LinearMap.ext
    intro C
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    simp [commutatorLinear, actualCommutator, AdjointFiber.toEnd,
      ContinuousLinearMap.comp_apply, map_add]
    abel
  map_smul' r A := by
    apply LinearMap.ext
    intro B
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    simp [commutatorLinear, actualCommutator, AdjointFiber.toEnd,
      ContinuousLinearMap.comp_apply, LinearMapClass.map_smul_of_tower, smul_sub]

/-- Continuity follows in the original finite-dimensional Frobenius topology. -/
def commutatorContinuous : AdjointFiber V →L[ℝ] AdjointFiber V →L[ℝ] AdjointFiber V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => (commutatorBilinear V A).toContinuousLinearMap
      map_add' A B := by
        apply ContinuousLinearMap.ext
        intro C
        exact LinearMap.congr_fun (map_add (commutatorBilinear V) A B) C
      map_smul' r A := by
        apply ContinuousLinearMap.ext
        intro B
        exact LinearMap.congr_fun (map_smul (commutatorBilinear V) r A) B }

def commutatorMultilinear :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => AdjointFiber V) (AdjointFiber V) :=
  (((continuousMultilinearCurryFin1 ℝ (AdjointFiber V) (AdjointFiber V)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (commutatorContinuous V)).uncurryLeft

theorem commutatorMultilinear_apply (w : Fin 2 → AdjointFiber V) :
    commutatorMultilinear V w = actualCommutator V (w 0) (w 1) := rfl

theorem fin_two_equal_coordinates {T : Type*} (w : Fin 2 → T) (i j : Fin 2)
    (h : w i = w j) (hne : i ≠ j) : w 0 = w 1 := by
  fin_cases i <;> fin_cases j <;> simp_all

def commutatorAlternating : AdjointFiber V [⋀^Fin 2]→L[ℝ] AdjointFiber V where
  toContinuousMultilinearMap := commutatorMultilinear V
  map_eq_zero_of_eq' w i j h hne := by
    change commutatorMultilinear V w = 0
    rw [commutatorMultilinear_apply, fin_two_equal_coordinates w i j h hne]
    exact actualCommutator_self V _

variable {T : Type v} [AddCommGroup T] [Module ℝ T] [TopologicalSpace T]

/-- The antisymmetric weak-derivative part with no factor of one-half. -/
def antisymmetricDerivative
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => T) (AdjointFiber V)) :
    T [⋀^Fin 2]→L[ℝ] AdjointFiber V where
  toContinuousMultilinearMap := B - B.domDomCongr (Equiv.swap 0 1)
  map_eq_zero_of_eq' w i j h hne := by
    have h01 := fin_two_equal_coordinates w i j h hne
    have hswap : w ∘ Equiv.swap (0 : Fin 2) 1 = w := by
      funext k
      fin_cases k <;> simp [h01]
    change B w - B (w ∘ Equiv.swap (0 : Fin 2) 1) = 0
    rw [hswap, sub_self]

theorem antisymmetricDerivative_apply
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => T) (AdjointFiber V)) (X Y : T) :
    antisymmetricDerivative V B ![X, Y] = B ![X, Y] - B ![Y, X] := by
  change B ![X, Y] - B (![X, Y] ∘ Equiv.swap (0 : Fin 2) 1) = _
  congr 2
  funext i
  fin_cases i <;> simp

def connectionLinear
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => T) (AdjointFiber V)) :
    T →L[ℝ] AdjointFiber V := a.toContinuousLinearMap (fun _ => 0) 0

theorem connectionLinear_apply
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => T) (AdjointFiber V)) (X : T) :
    connectionLinear V a X = a ![X] := by
  change a (Function.update (fun _ : Fin 1 => (0 : T)) 0 X) = a ![X]
  congr 1
  funext i
  fin_cases i
  simp

def connectionCommutator
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => T) (AdjointFiber V)) :
    T [⋀^Fin 2]→L[ℝ] AdjointFiber V :=
  (commutatorAlternating V).compContinuousLinearMap (connectionLinear V a)

theorem connectionCommutator_apply
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => T) (AdjointFiber V)) (X Y : T) :
    connectionCommutator V a ![X, Y] = actualCommutator V (a ![X]) (a ![Y]) := by
  change commutatorMultilinear V (fun i => connectionLinear V a (![X, Y] i)) = _
  rw [commutatorMultilinear_apply, connectionLinear_apply, connectionLinear_apply]
  rfl

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)

/-- A single actual curvature tensor, fixed by the original a, da and Fref. -/
def actualWeakCurvature (a : ASDAdjoint.CovariantTensor E 1)
    (da : ASDAdjoint.CovariantTensor E 2) (Fref : ASDClosedGraph.TwoForm E) :
    ASDClosedGraph.TwoForm E := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact fun q => Fref q +
    antisymmetricDerivative (E.Fiber q) (T := TangentSpace (𝓡 4) q) (da q) +
    connectionCommutator (E.Fiber q) (T := TangentSpace (𝓡 4) q) (a q)

theorem actualWeakCurvature_identity (μ : ASDGeometry.VolumeMeasure G)
    (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E) :
    ASDClosedGraph.WeakCurvatureIdentity E μ a da Fref (actualWeakCurvature E a da Fref) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply Filter.Eventually.of_forall
  intro q X Y s
  simp only [actualWeakCurvature, ContinuousAlternatingMap.add_apply,
    antisymmetricDerivative_apply, connectionCommutator_apply]
  change AdjointFiber.toEnd (E.Fiber q) (Fref q ![X, Y]) s +
    AdjointFiber.toEnd (E.Fiber q) (da q ![X, Y] - da q ![Y, X]) s +
    AdjointFiber.toEnd (E.Fiber q)
      (actualCommutator (E.Fiber q) (a q ![X]) (a q ![Y])) s = _
  rw [actualCommutator_apply]
  abel

#print axioms actualCommutator
#print axioms actualWeakCurvature_identity

end KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
