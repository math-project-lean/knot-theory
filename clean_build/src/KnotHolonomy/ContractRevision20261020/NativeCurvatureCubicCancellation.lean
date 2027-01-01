import KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction

/-! Exact Jacobi cancellation in the Bianchi expression of the SAME
constructed original curvature. Its cubic connection terms vanish as
actual endomorphisms, leaving only reference-curvature and first-jet
products for the higher-regularity forcing term. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u v
variable (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]

/-- Jacobi for the literal traceless skew-adjoint endomorphism commutator. -/
theorem actualCommutator_jacobi_cyclic (A B C : AdjointFiber V) :
    actualCommutator V A (actualCommutator V B C) -
      actualCommutator V B (actualCommutator V A C) +
        actualCommutator V C (actualCommutator V A B) = 0 := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  change AdjointFiber.toEnd V (actualCommutator V A (actualCommutator V B C)) x -
    AdjointFiber.toEnd V (actualCommutator V B (actualCommutator V A C)) x +
      AdjointFiber.toEnd V (actualCommutator V C (actualCommutator V A B)) x = 0
  simp only [actualCommutator_apply, map_sub]
  abel

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

/-- The entire cyclic nonlinear Bianchi expression of the fixed actual
Fref+Alt(da)+[a,a] equals its genuine reference and first-jet terms. No
regularity or alternate curvature witness is assumed. -/
theorem actualWeakCurvature_cyclic_commutator
    (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ X Y Z : TangentSpace (𝓡 4) q,
      actualCommutator (E.Fiber q) (a q ![X])
          (actualWeakCurvature E a da Fref q ![Y,Z]) -
        actualCommutator (E.Fiber q) (a q ![Y])
          (actualWeakCurvature E a da Fref q ![X,Z]) +
        actualCommutator (E.Fiber q) (a q ![Z])
          (actualWeakCurvature E a da Fref q ![X,Y]) =
      (actualCommutator (E.Fiber q) (a q ![X]) (Fref q ![Y,Z]) -
        actualCommutator (E.Fiber q) (a q ![Y]) (Fref q ![X,Z]) +
        actualCommutator (E.Fiber q) (a q ![Z]) (Fref q ![X,Y])) +
      (actualCommutator (E.Fiber q) (a q ![X]) (da q ![Y,Z]-da q ![Z,Y]) -
        actualCommutator (E.Fiber q) (a q ![Y]) (da q ![X,Z]-da q ![Z,X]) +
        actualCommutator (E.Fiber q) (a q ![Z]) (da q ![X,Y]-da q ![Y,X])) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro X Y Z
  have hdecomp (U W : TangentSpace (𝓡 4) q) :
      actualWeakCurvature E a da Fref q ![U,W] =
        (Fref q ![U,W] + (da q ![U,W]-da q ![W,U])) +
          actualCommutator (E.Fiber q) (a q ![U]) (a q ![W]) := by
    simp only [actualWeakCurvature, ContinuousAlternatingMap.add_apply,
      antisymmetricDerivative_apply, connectionCommutator_apply]
  rw [hdecomp Y Z, hdecomp X Z, hdecomp X Y]
  have hsplit (A B C : AdjointFiber (E.Fiber q)) :
      actualCommutator (E.Fiber q) A (B+C) =
        actualCommutator (E.Fiber q) A B + actualCommutator (E.Fiber q) A C :=
    (commutatorLinear (E.Fiber q) A).map_add B C
  simp only [hsplit]
  have hj := actualCommutator_jacobi_cyclic (E.Fiber q) (a q ![X]) (a q ![Y]) (a q ![Z])
  calc
    _ =
      ((actualCommutator (E.Fiber q) (a q ![X]) (Fref q ![Y,Z]) -
        actualCommutator (E.Fiber q) (a q ![Y]) (Fref q ![X,Z]) +
        actualCommutator (E.Fiber q) (a q ![Z]) (Fref q ![X,Y])) +
      (actualCommutator (E.Fiber q) (a q ![X]) (da q ![Y,Z]-da q ![Z,Y]) -
        actualCommutator (E.Fiber q) (a q ![Y]) (da q ![X,Z]-da q ![Z,X]) +
        actualCommutator (E.Fiber q) (a q ![Z]) (da q ![X,Y]-da q ![Y,X]))) +
      (actualCommutator (E.Fiber q) (a q ![X])
          (actualCommutator (E.Fiber q) (a q ![Y]) (a q ![Z])) -
        actualCommutator (E.Fiber q) (a q ![Y])
          (actualCommutator (E.Fiber q) (a q ![X]) (a q ![Z])) +
        actualCommutator (E.Fiber q) (a q ![Z])
          (actualCommutator (E.Fiber q) (a q ![X]) (a q ![Y]))) := by abel
    _ = _ := by rw [hj, add_zero]

end KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
