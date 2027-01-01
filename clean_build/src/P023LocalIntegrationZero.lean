import P023LocalIntegrationSimplex
import SC22SimplexDegreeZero

/-! Original SC22 analytic proof transported to a half-space manifold.
This localizes the input form; the coefficient integral and signed faces are unchanged. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
open Set Function Filter Manifold Convexity CategoryTheory MeasureTheory
open scoped ContDiff Manifold Simplicial Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023LocalIntegration
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SC22R1 SC22 SC20Actual

section OriginalProof0

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold

variable (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂4) ∞ M]

/-- The genuine constant complex zero-form on the original filled cap. -/
def constantZeroForm (c : ℂ) : SC01.NativeSmooth (M := M) (𝓡∂4) 0 := by

  refine ⟨fun p => ContinuousAlternatingMap.constOfIsEmpty ℝ
    (TangentSpace (𝓡∂4) p) (Fin 0) c, ?_⟩
  intro p
  have hcoord : SC01.nativeCoordinate (𝓡∂4) 0
      (fun p : M => ContinuousAlternatingMap.constOfIsEmpty ℝ
        (TangentSpace (𝓡∂4) p) (Fin 0) c) p =
      fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E4 (Fin 0) c := by
    funext z
    ext v
    rfl
  rw [hcoord]
  exact contDiffOn_const

@[simp] theorem constantZeroForm_apply (c : ℂ) (p : M)
    (v : Fin 0 → E4) :
    (constantZeroForm M c).val p v = c := rfl

theorem nativeCoordinate_constantZeroForm (c : ℂ) (p : M) :

    SC01.nativeCoordinate (𝓡∂4) 0 (constantZeroForm M c).val p =
      fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E4 (Fin 0) c := by

  funext z
  ext v
  rfl

/-- Every local chart extension of every original simplex reads the same
constant zero-form, with no chart or frame regularity hypothesis added. -/
theorem actualAffineReadback_constantZeroForm (m : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (M))).obj (Opposite.op ⦋m⦌))
    (c : ℂ) :
    ActualAffineReadback M m 0 s (constantZeroForm M c)
      (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (IF01.Coordinates m) (Fin 0) c) := by

  intro p U hU f hf hsrc hread z hz hzU
  ext v
  rfl

#print axioms constantZeroForm
#print axioms actualAffineReadback_constantZeroForm

end OriginalProof0


section OriginalProof1
variable (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂4) ∞ M]

theorem simplexIntegral_degreeZero
    (s : (TopCat.toSSet.obj (TopCat.of (M))).obj (Opposite.op ⦋0⦌))
    (hs : SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋0⦌) s)
    (omega : SC01.NativeSmooth (M := M) (𝓡∂4) 0) :
    simplexIntegral M 0 s hs omega =
      omega.val ((TopCat.toSSetObjEquiv (TopCat.of (M)) (Opposite.op ⦋0⦌) s)
        (affineSimplexPoint 0 0 (by rw [affine_simplex_zero]; trivial)))
          (fun i => Fin.elim0 i) := by

  have hz : (0 : IF01.Coordinates 0) ∈ IF01.coordinateSimplex 0 := by
    rw [affine_simplex_zero]
    trivial
  obtain ⟨p,U,hU,hzU,f,hf,hsrc,hread⟩ :=
    actual_local_affine_extension M 0 s hs 0 hz
  have hf' : ContDiffOn ℝ ∞ f U := fun y hy => (hf y hy).contDiffWithinAt
  unfold simplexIntegral
  rw [coefficientIntegral_degreeZero,
    simplexCoefficient_readback M 0 0 s hs omega p U hU f hf' hsrc hread 0 hz hzU]
  simp only [SC01.nativeCoordinate, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  trans omega.val ((extChartAt (𝓡∂4) p).symm (f 0)) (fun i => Fin.elim0 i)
  · congr 1
    funext i
    exact Fin.elim0 i
  · apply congrArg (fun q : M => omega.val q (fun i => Fin.elim0 i))
    rw [hread 0 hz hzU]
    exact (extChartAt (𝓡∂4) p).left_inv (hsrc 0 hz hzU)


end OriginalProof1

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023LocalIntegration
