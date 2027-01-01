import KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeChristoffel
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! Direct readback of the original CovariantSobolev.leviCivitaFormula in
the exact preferred chart used by that definition. This adds no new connection
and requires no field extensions or Christoffel values as hypotheses. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryLeviCivitaOriginal
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

def preferredTangentCoordinates (q : M) : TangentSpace (𝓡 n) q →L[ℝ] Model n := by
  change Model n →L[ℝ] Model n
  exact ContinuousLinearMap.id ℝ (Model n)

theorem chartFrame_self (q : M) (i : Fin n) :
    preferredTangentCoordinates q (chartFrame q (extChartAt (𝓡 n) q q) i) =
      EuclideanSpace.basisFun (Fin n) ℝ i := by
  have h : mfderiv 𝓘(ℝ,Model n) (𝓡 n) (extChartAt (𝓡 n) q).symm
      (extChartAt (𝓡 n) q q) = ContinuousLinearMap.id ℝ (Model n) := by
    simpa only [modelWithCornersSelf_coe,range_id,mfderivWithin_univ] using!
      (mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := q))
  unfold chartFrame
  rw [h]
  rfl

theorem chartVector_self (q : M) (X : VectorField (n := n) (M := M)) :
    chartVector q X (extChartAt (𝓡 n) q q) = preferredTangentCoordinates q (X q) := by
  unfold chartVector
  rw [(extChartAt (𝓡 n) q).left_inv (mem_extChartAt_source q)]
  dsimp only
  erw [mfderiv_extChartAt_self]
  rfl

def originalChristoffelVector (g : SmoothMetric (n := n) M) (a : M)
    (z v w : Model n) : Model n :=
  ∑ out : Fin n,
    (∑ i : Fin n, ∑ j : Fin n, christoffel g a z out i j * v i * w j) •
      EuclideanSpace.basisFun (Fin n) ℝ out

omit [IsManifold (𝓡 n) ∞ M] in
theorem originalChristoffelVector_apply (g : SmoothMetric (n := n) M) (a : M)
    (z v w : Model n) (out : Fin n) :
    originalChristoffelVector g a z v w out =
      ∑ i : Fin n, ∑ j : Fin n, christoffel g a z out i j * v i * w j := by
  simp [originalChristoffelVector,Finset.sum_apply,Pi.single_apply]

theorem leviCivitaFormula_component (g : SmoothMetric (n := n) M)
    (Y X : VectorField (n := n) (M := M)) (q : M) (out : Fin n) :
    preferredTangentCoordinates q (leviCivitaFormula g Y X q) out =
      (fderiv ℝ (chartVector q Y) (extChartAt (𝓡 n) q q)
        (preferredTangentCoordinates q (X q))) out +
      ∑ i : Fin n, ∑ j : Fin n,
        christoffel g q (extChartAt (𝓡 n) q q) out i j *
          preferredTangentCoordinates q (X q) i * preferredTangentCoordinates q (Y q) j := by
  simp only [leviCivitaFormula,map_sum,map_smul,chartVector_self,chartFrame_self]
  simp [Finset.sum_apply,Pi.single_apply]

/-- Exact original positive-convention expression. The vectors X q and Y q
are in the original tangent fiber, represented in the same preferred chart. -/
theorem leviCivitaFormula_readback (g : SmoothMetric (n := n) M)
    (Y X : VectorField (n := n) (M := M)) (q : M) :
    preferredTangentCoordinates q (leviCivitaFormula g Y X q) =
      fderiv ℝ (chartVector q Y) (extChartAt (𝓡 n) q q) (preferredTangentCoordinates q (X q)) +
      originalChristoffelVector g q (extChartAt (𝓡 n) q q)
        (preferredTangentCoordinates q (X q)) (preferredTangentCoordinates q (Y q)) := by
  ext i
  simp only [leviCivitaFormula_component,PiLp.add_apply,originalChristoffelVector_apply]

#print axioms chartFrame_self
#print axioms leviCivitaFormula_readback

end KnotHolonomy.ContractRevision20261125.P003.BoundaryLeviCivitaOriginal
