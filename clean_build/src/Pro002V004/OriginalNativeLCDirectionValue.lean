import KnotHolonomy.ProofExecution20261113.LeviCivitaKoszul

noncomputable section
open Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192

namespace Pro002V004.OriginalNativeLCDirectionValue

/-- In the literal original Levi-Civita formula the differentiating field
is used only through its value at the point. This lets a proved spanning
family supply the same actual direction without a field-germ premise. -/
theorem original_native_LC_depends_only_on_the_direction_value
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    (g : SmoothMetric M)
    (Y X Z : CovariantSobolev.VectorField (n := n) (M := M))
    (q : M) (h : X q = Z q) :
    CovariantSobolev.leviCivitaFormula g Y X q =
      CovariantSobolev.leviCivitaFormula g Y Z q := by
  have hInv : (extChartAt (𝓡 n) q).symm ((extChartAt (𝓡 n) q) q) = q :=
    (extChartAt (𝓡 n) q).left_inv (mem_extChartAt_source q)
  have same_at (p : M) (hp : p = q) : X p = Z p := by
    subst p
    exact h
  have hValue := same_at _ hInv
  simp only [CovariantSobolev.leviCivitaFormula, CovariantSobolev.chartVector, hValue]

end Pro002V004.OriginalNativeLCDirectionValue
